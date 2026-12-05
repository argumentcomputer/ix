//! A batch system whose circuits are the Lean exporter's (`wide_export`,
//! `docs/aiur-template-lean-plan.md` §8, "`wide_export` options"), read
//! literally from its layout and fixed matrices: single chips
//! (`IChip.lower`), trace groups (`Grouped.lowerGroup`), the compiler-layout
//! map tables (`map_layout: "shared"`) and the `romCircuit` ROM tables, in
//! that order. The key, prover and verifier come from these circuits only.
//!
//! Witness generation stays in [`Backend`], which this module uses as a
//! prover-side row generator: its stage-one traces are permuted into the
//! exported order, and each ROM circuit's rows `[count, active, address,
//! words…]` become `romCircuit` rows `[mult, words…]` at row `address`, at
//! the table's exact fixed height. A `romCircuit`'s fixed `addr` column covers
//! `[0, rows)`, so these proofs carry no `MEMSEG` boundary messages.
//!
//! [`WideBackend::cross_check`] compares the exported circuits with the
//! [`Backend`]'s own lowering at pseudo-random points.
use super::{
  batch, build_system, check_system_shape,
  tables::pair_lookups,
  witness::{LookupPlan, trace_lookups},
  *,
};
use crate::trace::FunctionCircuit;
use multi_stark::{
  batch::BatchPreamble,
  config::ProofConfig,
  expr::{RowOffset, Source as Column},
  graph::{ConstraintGraph, Node},
  lookup::LookupValues,
  p3_adapter::{domain_blake3::Blake3Domain, zk::ZK_RANDOMIZER_WIDTH},
  system::compute_vk_digest_with_domain,
  types::GoldilocksBlake3V6ZkConfig,
};
use serde_json::{Value, json};
use std::path::Path;

pub const LAYOUT_FORMAT: &str = "ix-wide-layout-1";
pub const INPUT_FORMAT: &str = "ix-wide-input-1";
const FIXED_MAGIC: &[u8; 8] = b"IXTLFX01";

/// What an exported table proves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
  Unit {
    chip: String,
  },
  Group {
    group: String,
  },
  /// The callables of the maps sharing the table, one count column each.
  Map {
    callables: Vec<u64>,
  },
  Rom {
    words: usize,
  },
}

pub struct Table {
  pub kind: Kind,
  pub rows: usize,
  /// The exported circuit; a map or ROM table carries its fixed matrix.
  pub circuit: CircuitInputs<Val>,
}

/// An exported Goldilocks layout (`ix-wide-layout-1`), not yet validated.
pub struct Export {
  pub tables: Vec<Table>,
  pub request: Vec<Val>,
  pub bound: u64,
}

fn natural(v: &Value) -> Result<usize, String> {
  v.as_u64()
    .and_then(|n| usize::try_from(n).ok())
    .ok_or_else(|| format!("expected a natural number, found {v}"))
}

fn scalar(v: &Value) -> Result<Val, String> {
  let n = match v {
    Value::String(s) => s.parse::<u64>().map_err(|e| format!("{s}: {e}"))?,
    _ => v.as_u64().ok_or_else(|| format!("expected a field element: {v}"))?,
  };
  if n >= Val::ORDER_U64 {
    return Err(format!("{n} is not below the Goldilocks modulus"));
  }
  Ok(Val::from_u64(n))
}

/// One `IXTLFX01` block at the start of `bytes` (`rows`, `width` as u64, then
/// every entry as a length byte and that many little-endian bytes), and the
/// bytes it used.
fn read_block(bytes: &[u8]) -> Result<(usize, usize, Vec<Val>, usize), String> {
  if bytes.len() < 24 || &bytes[..8] != FIXED_MAGIC {
    return Err("not a fixed matrix block".into());
  }
  let word = |i: usize| {
    usize::try_from(u64::from_le_bytes(
      bytes[i..i + 8].try_into().expect("eight bytes"),
    ))
    .map_err(|e| format!("fixed matrix dimension overflow: {e}"))
  };
  let (rows, width) = (word(8)?, word(16)?);
  let cells = rows.checked_mul(width).ok_or("fixed matrix size overflow")?;
  // Every entry takes at least its length byte.
  if cells > bytes.len() - 24 {
    return Err("truncated fixed matrix block".into());
  }
  let mut values = Vec::with_capacity(cells);
  let mut p = 24;
  for _ in 0..cells {
    let len = usize::from(*bytes.get(p).ok_or("truncated fixed matrix block")?);
    if len > 8 || p + 1 + len > bytes.len() {
      return Err("bad fixed matrix entry".into());
    }
    let mut x = 0u64;
    for (i, &b) in bytes[p + 1..p + 1 + len].iter().enumerate() {
      x |= u64::from(b) << (8 * i);
    }
    if x >= Val::ORDER_U64 {
      return Err("fixed entry is not below the modulus".into());
    }
    values.push(Val::from_u64(x));
    p += 1 + len;
  }
  Ok((rows, width, values, p))
}

/// A circuit as the exporter writes it (the graph format of
/// `Export.parseGraph`): nodes in topological order; variable `v < width` is
/// main column `v` and `width ≤ v` fixed column `v − width`; every `zeros`
/// node is a constraint and every lookup is `push(node m, [node a…])`.
fn circuit_inputs(
  v: &Value,
  fixed: Option<RowMajorMatrix<Val>>,
) -> Result<CircuitInputs<Val>, String> {
  let width = natural(&v["width"])?;
  let fixed_width = v.get("fixed_width").map_or(Ok(0), natural)?;
  if fixed.as_ref().map_or(0, |m| m.width) != fixed_width {
    return Err("a circuit's fixed width differs from its fixed matrix".into());
  }
  let column = |x: usize| {
    u32::try_from(x).map_err(|e| format!("column {x} overflows u32: {e}"))
  };
  let raw = v["nodes"].as_array().ok_or("graph without nodes")?;
  let mut nodes: Vec<Expr<Val>> = Vec::with_capacity(raw.len());
  for (i, n) in raw.iter().enumerate() {
    let n = n.as_array().ok_or("bad graph node")?;
    let op = n.first().and_then(Value::as_str).ok_or("bad graph node")?;
    let child = |k: usize| -> Result<Expr<Val>, String> {
      let c = n.get(k).map_or(Err("missing operand".to_owned()), natural)?;
      if c >= i {
        return Err("graph nodes are not in topological order".into());
      }
      Ok(nodes[c].clone())
    };
    let expr = match op {
      "const" => {
        Expr::constant(scalar(n.get(1).ok_or("constant without value")?)?)
      },
      "var" => {
        let x =
          n.get(1).map_or(Err("variable without index".to_owned()), natural)?;
        if x < width {
          Expr::main(column(x)?)
        } else if x < width + fixed_width {
          Expr::preprocessed(column(x - width)?)
        } else {
          return Err(format!(
            "variable {x} outside {width} main and {fixed_width} fixed columns"
          ));
        }
      },
      "add" => child(1)? + child(2)?,
      "sub" => child(1)? - child(2)?,
      "mul" => child(1)? * child(2)?,
      "neg" => -child(1)?,
      _ => return Err(format!("unknown graph node {op}")),
    };
    nodes.push(expr);
  }
  let node = |x: &Value| -> Result<Expr<Val>, String> {
    nodes
      .get(natural(x)?)
      .cloned()
      .ok_or_else(|| "graph root out of range".into())
  };
  let constraints = v["zeros"]
    .as_array()
    .ok_or("graph without zeros")?
    .iter()
    .map(node)
    .collect::<Result<_, _>>()?;
  let lookups = v["lookups"]
    .as_array()
    .ok_or("graph without lookups")?
    .iter()
    .map(|l| {
      let m = node(l.get(0).ok_or("lookup without multiplicity")?)?;
      let args =
        l.get(1).and_then(Value::as_array).ok_or("lookup without arguments")?;
      Ok(Lookup::push(m, args.iter().map(node).collect::<Result<_, String>>()?))
    })
    .collect::<Result<_, String>>()?;
  Ok(CircuitInputs {
    main_width: width,
    preprocessed: fixed,
    constraints,
    lookups,
    ..Default::default()
  })
}

impl Export {
  /// Parse the exporter's layout and its fixed file (one `IXTLFX01` block per
  /// map and ROM table, in table order). Only Goldilocks layouts with
  /// compiler-layout map tables are accepted.
  pub fn parse(layout: &[u8], fixed: &[u8]) -> Result<Self, String> {
    let out: Value = serde_json::from_slice(layout)
      .map_err(|e| format!("wide layout: {e}"))?;
    if out["format"] != LAYOUT_FORMAT {
      return Err("not a wide stage layout".into());
    }
    if out["modulus"].as_str() != Some(Val::ORDER_U64.to_string().as_str()) {
      return Err("the wide layout is not over Goldilocks".into());
    }
    let mut rest = fixed;
    let mut tables = vec![];
    for t in out["tables"].as_array().ok_or("wide layout without tables")? {
      let text = |key: &str| {
        t[key]
          .as_str()
          .map(str::to_owned)
          .ok_or_else(|| format!("table without {key}"))
      };
      let rows = natural(&t["rows"])?;
      let kind = match t["kind"].as_str() {
        Some("unit") => Kind::Unit { chip: text("chip")? },
        Some("group") => Kind::Group { group: text("group")? },
        Some("map_shared") => Kind::Map {
          callables: t["maps"]
            .as_array()
            .ok_or("shared map table without maps")?
            .iter()
            .map(|m| natural(&m["callable"]).map(|c| c as u64))
            .collect::<Result<_, _>>()?,
        },
        Some("rom") => Kind::Rom { words: natural(&t["words"])? },
        other => return Err(format!("unsupported wide table kind {other:?}")),
      };
      let fixed = if matches!(kind, Kind::Unit { .. } | Kind::Group { .. }) {
        None
      } else {
        let (r, w, values, used) = read_block(rest)?;
        rest = &rest[used..];
        if r != rows || w == 0 {
          return Err("a fixed block does not have its table's shape".into());
        }
        Some(RowMajorMatrix::new(values, w))
      };
      let circuit = circuit_inputs(&t["circuit"], fixed)?;
      tables.push(Table { kind, rows, circuit });
    }
    if !rest.is_empty() {
      return Err("trailing fixed blocks".into());
    }
    let request = out["request"]
      .as_array()
      .ok_or("wide layout without request")?
      .iter()
      .map(scalar)
      .collect::<Result<_, _>>()?;
    let bound = out["bound"].as_u64().ok_or("wide layout without bound")?;
    Ok(Self { tables, request, bound })
  }
}

impl<B: WitnessField> Backend<'_, '_, B> {
  /// This backend's circuit indices in the exporter's table order: single
  /// chips, then groups (each in layout order), then the map tables, then the
  /// ROM circuits by width.
  pub fn wide_order(&self) -> Result<Vec<usize>, String> {
    let layout = self.plan.layout()?;
    let singles = (0..self.members.len())
      .filter(|&ci| matches!(layout.circuits[ci], FunctionCircuit::Chip(_)));
    let groups = (0..self.members.len())
      .filter(|&ci| matches!(layout.circuits[ci], FunctionCircuit::Group(_)));
    Ok(
      singles
        .chain(groups)
        .chain(self.members.len()..self.system.circuits.len())
        .collect(),
    )
  }

  /// The exporter's input (`ix-wide-input-1`) for this backend's circuits,
  /// with `capacities` (exporter order, [`Self::wide_order`]) as the table
  /// rows: every map kept (`all_maps`) in the compiler's layout
  /// (`map_layout: "shared"`), power-of-two rows, and one ROM table per
  /// memory width whose capacity becomes its fixed height. `artifact` must
  /// hold the package this backend was built from; `artifact_blake3` names
  /// its contents, so that a cache keyed by the input tells artifacts apart.
  pub fn wide_input(
    &self,
    artifact: &Path,
    artifact_blake3: &str,
    entry: &str,
    capacities: &[usize],
  ) -> Result<Value, String> {
    if self.circuit_lanes.iter().any(|&lanes| lanes > 1) {
      return Err(
        "a wide stage does not support horizontally vectorized chips".into(),
      );
    }
    let order = self.wide_order()?;
    if capacities.len() != order.len() {
      return Err(format!(
        "expected {} wide table capacities, got {}",
        order.len(),
        capacities.len()
      ));
    }
    let layout = self.plan.layout()?;
    let functions = self.members.len();
    let roms = functions + self.tables.len();
    let (mut circuits, mut groups, mut rom) = (vec![], vec![], vec![]);
    for (&ci, &cap) in order.iter().zip(capacities) {
      if ci < functions {
        match layout.circuits[ci] {
          FunctionCircuit::Chip(c) => circuits.push(
            json!({"chip": self.plan.artifact.chips[c].name, "cap": cap}),
          ),
          FunctionCircuit::Group(g) => {
            groups.push(json!({"group_index": g, "cap": cap}));
          },
        }
      } else if ci >= roms {
        rom.push(json!([self.rom.widths[ci - roms], cap]));
      }
    }
    Ok(json!({
      "format": INPUT_FORMAT, "field": "goldilocks",
      "artifact": artifact, "artifact_blake3": artifact_blake3,
      "circuits": circuits, "groups": groups, "rom": rom, "entry": entry,
      "all_maps": true, "pow2": true, "map_layout": "shared",
    }))
  }
}

/// Where an exported circuit's witness comes from: the [`Backend`] circuit
/// `ci`, and for a ROM its payload width and fixed height.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
  Function { ci: usize },
  Table { ci: usize },
  Rom { ci: usize, words: usize, rows: usize },
}

impl Source {
  const fn ci(self) -> usize {
    match self {
      Self::Function { ci } | Self::Table { ci } | Self::Rom { ci, .. } => ci,
    }
  }
}

/// Exported circuits and their system, over a [`Backend`] that generates
/// the rows.
pub struct WideBackend<'p, 'a, B: WitnessField = PrimeField> {
  rust: Backend<'p, 'a, B>,
  system: System<GoldilocksBlake3V6Config>,
  key: ProverKey<GoldilocksBlake3V6Config>,
  names: Vec<String>,
  sources: Vec<Source>,
  lookup_plans: Vec<LookupPlan>,
  request: Vec<Val>,
  bound: u64,
}

/// What [`WideBackend::cross_check`] compared.
#[derive(Clone, Debug, Serialize)]
pub struct CrossCheck {
  pub trials: usize,
  pub function_circuits: usize,
  pub map_tables: usize,
  pub rom_tables: usize,
  pub mismatches: Vec<String>,
}

impl<'p, 'a, B: WitnessField> WideBackend<'p, 'a, B> {
  /// Adopt `export` as the system of `rust`'s program. Every exported table
  /// must be the one [`Backend::wide_order`] places there, with the same main
  /// width (and, for a map table, the same maps); a ROM table must be
  /// `romCircuit w` (main `[mult, words…]`, fixed `addr` = row index). The
  /// circuits themselves are taken as exported. Map tables get the lookup
  /// pairing rule of [`Backend`]'s fixed tables; every circuit is then
  /// tuned as in [`Backend`] (`build_system`).
  pub fn new(rust: Backend<'p, 'a, B>, export: Export) -> Result<Self, String> {
    if !rust.segmented_memory {
      return Err("a wide stage is proved as a batch".into());
    }
    if rust.rom_layout() != RomLayout::Scalar {
      return Err("a wide stage requires scalar ROM layout".into());
    }
    if rust.circuit_lanes.iter().any(|&lanes| lanes > 1) {
      return Err(
        "a wide stage does not support horizontally vectorized chips".into(),
      );
    }
    let order = rust.wide_order()?;
    if export.tables.len() != order.len() {
      return Err(format!(
        "the export has {} tables, the program {} circuits",
        export.tables.len(),
        order.len()
      ));
    }
    let layout = rust.plan.layout()?;
    let functions = rust.members.len();
    let roms = functions + rust.tables.len();
    let callables = rust.plan.program.program.functions.len();
    let mut inputs = Vec::with_capacity(order.len());
    let mut names = Vec::with_capacity(order.len());
    let mut sources = Vec::with_capacity(order.len());
    for (position, (table, &ci)) in
      export.tables.into_iter().zip(&order).enumerate()
    {
      let name = &rust.names[ci];
      let mut circuit = table.circuit;
      let (expected, source) = if ci < functions {
        let kind = match layout.circuits[ci] {
          FunctionCircuit::Chip(c) => {
            Kind::Unit { chip: rust.plan.artifact.chips[c].name.clone() }
          },
          FunctionCircuit::Group(g) => {
            Kind::Group { group: rust.plan.artifact.groups[g].name.clone() }
          },
        };
        (kind, Source::Function { ci })
      } else if ci < roms {
        let maps = rust.tables[ci - functions].maps();
        let pair =
          pair_lookups(maps.len(), table.rows, rust.parameters.log_blowup);
        circuit.lookup_group_size = if pair { 2 } else { 1 };
        let kind = Kind::Map {
          callables: maps.iter().map(|&m| (callables + m) as u64).collect(),
        };
        (kind, Source::Table { ci })
      } else {
        let words = rust.rom.widths[ci - roms];
        let addresses = circuit.preprocessed.as_ref().is_some_and(|f| {
          f.width == 1
            && f
              .values
              .iter()
              .enumerate()
              .all(|(i, &a)| a == Val::from_usize(i))
        });
        if circuit.main_width != words + 1
          || !addresses
          || !table.rows.is_power_of_two()
          || !circuit.constraints.is_empty()
          || circuit.lookups.len() != 1
        {
          return Err(format!(
            "wide table {position} ({name}) is not romCircuit {words}"
          ));
        }
        (Kind::Rom { words }, Source::Rom { ci, words, rows: table.rows })
      };
      if table.kind != expected {
        return Err(format!(
          "wide table {position} is {:?}, expected {expected:?}",
          table.kind
        ));
      }
      let rust_circuit = &rust.system.circuits[ci];
      if !matches!(source, Source::Rom { .. })
        && (circuit.main_width != rust_circuit.main_width
          || circuit.preprocessed.as_ref().map_or(0, |f| f.height())
            != rust_circuit.preprocessed_height)
      {
        return Err(format!("wide table {position} ({name}) differs in shape"));
      }
      inputs.push(circuit);
      names.push(name.clone());
      sources.push(source);
    }
    #[cfg(feature = "cuda")]
    let device = Some(rust.device);
    #[cfg(not(feature = "cuda"))]
    let device = None;
    let (system, key) = build_system(
      inputs,
      &names,
      rust.parameters,
      device,
      rust.system.config.stage_1_pinning(),
    )?;
    let lookup_plans = system
      .circuits
      .iter()
      .map(|circuit| LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    Ok(Self {
      rust,
      system,
      key,
      names,
      sources,
      lookup_plans,
      request: export.request,
      bound: export.bound,
    })
  }

  pub const fn parameters(&self) -> Parameters {
    self.rust.parameters
  }

  /// The row generator.
  pub const fn rows(&self) -> &Backend<'p, 'a, B> {
    &self.rust
  }

  /// The exporter's lookup bound (`bound` of its layout).
  pub const fn bound(&self) -> u64 {
    self.bound
  }

  pub fn statistics(&self) -> Vec<CircuitStatistics> {
    self
      .system
      .circuits
      .iter()
      .zip(&self.names)
      .map(|(c, name)| CircuitStatistics {
        name: name.clone(),
        stage1_width: c.main_width,
        stage2_width: c.stage_2_width,
        preprocessed_width: c.preprocessed_width,
        preprocessed_height: c.preprocessed_height,
        lookups: c.num_lookups,
        lookup_group_size: c.lookup_group_size,
        quotient_degree: c.quotient_degree(),
      })
      .collect()
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    self.rust.claim(entry, args, output)
  }

  /// Whether `claim` has the shape of the exporter's request `[CALL, id,
  /// 0…]`: the same length, call tag and callable.
  pub fn check_request(&self, claim: &[Val]) -> Result<(), String> {
    if claim.len() != self.request.len()
      || claim.get(..2) != self.request.get(..2)
      || self.request.iter().skip(2).any(|&x| x != Val::ZERO)
    {
      return Err(
        "the claim does not have the exported request's shape".into(),
      );
    }
    Ok(())
  }

  pub fn verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    stark_key::try_to_bytes_named(
      &self.system,
      self.parameters().commitment(),
      self.parameters().fri(),
      Some(&self.names),
    )
  }

  /// Unpadded rows per exported circuit; a map table's are its height and a
  /// ROM table's its stored cells, at most its height.
  pub fn execution_rows(&self, record: &Execution<B>) -> Vec<usize> {
    let rows = self.rust.execution_rows(record);
    self.sources.iter().map(|s| rows[s.ci()]).collect()
  }

  pub fn execution_statistics(
    &self,
    record: &Execution<B>,
  ) -> ExecutionStatistics {
    let rust = self.rust.execution_statistics(record);
    ExecutionStatistics {
      log_blowup: rust.log_blowup,
      extension_degree: rust.extension_degree,
      circuits: self
        .statistics()
        .into_iter()
        .zip(&self.sources)
        .map(|(shape, source)| {
          let measured = &rust.circuits[source.ci()];
          CircuitMeasurements {
            shape,
            rows: measured.rows,
            cache_hits: measured.cache_hits,
          }
        })
        .collect(),
    }
  }

  /// Power-of-two log heights covering `rows` with `headroom`; fixed tables
  /// (maps and ROMs) keep their height, which must cover their rows.
  pub fn normalized_log_heights(
    &self,
    rows: &[usize],
    headroom: u8,
  ) -> Result<Vec<u8>, String> {
    if rows.len() != self.system.circuits.len() {
      return Err(format!(
        "expected {} circuit row counts, got {}",
        self.system.circuits.len(),
        rows.len()
      ));
    }
    rows
      .iter()
      .zip(&self.system.circuits)
      .enumerate()
      .map(|(index, (&count, circuit))| {
        let height = circuit.preprocessed_height;
        if height != 0 {
          if count > height {
            return Err(format!(
              "fixed circuit {index} has {count} rows, more than its height {height}"
            ));
          }
          return u8::try_from(height.ilog2())
            .map_err(|e| format!("fixed circuit {index} log height: {e}"));
        }
        let base = count
          .max(2)
          .checked_next_power_of_two()
          .ok_or_else(|| format!("circuit {index} row count {count} overflows"))?
          .ilog2();
        base
          .checked_add(u32::from(headroom))
          .and_then(|log| u8::try_from(log).ok())
          .filter(|&log| log <= 26)
          .ok_or_else(|| {
            format!(
              "circuit {index} normalized log height exceeds 2^26 (rows={count}, headroom={headroom})"
            )
          })
      })
      .collect()
  }

  /// `(payload_width, circuit_index)` of every ROM table, by width.
  pub fn memory_circuits(&self) -> Vec<(usize, usize)> {
    self
      .sources
      .iter()
      .enumerate()
      .filter_map(|(i, s)| match *s {
        Source::Rom { words, .. } => Some((words, i)),
        _ => None,
      })
      .collect()
  }

  /// `romCircuit` rows from a [`Backend`] ROM trace: cell `[count, 1,
  /// address, words…]` at row `address` as `[count, words…]`, zero rows
  /// elsewhere, `rows` high.
  fn rom_rows(
    trace: &RowMajorMatrix<Val>,
    words: usize,
    rows: usize,
  ) -> Result<RowMajorMatrix<Val>, String> {
    let width = words + 1;
    if trace.width != words + 3 {
      return Err("ROM trace width mismatch".into());
    }
    let mut values =
      Val::zero_vec(rows.checked_mul(width).ok_or("ROM size overflow")?);
    let mut used = vec![false; rows];
    for row in trace.values.chunks_exact(trace.width) {
      if row[1] == Val::ZERO {
        if row.iter().any(|&x| x != Val::ZERO) {
          return Err("nonzero ROM padding".into());
        }
        continue;
      }
      let address =
        usize::try_from(row[2].as_canonical_u64()).unwrap_or(usize::MAX);
      if row[1] != Val::ONE
        || address >= rows
        || std::mem::replace(&mut used[address], true)
      {
        return Err(format!(
          "ROM:{words} cell at address {address} outside 0..{rows}"
        ));
      }
      let dest = &mut values[address * width..(address + 1) * width];
      dest[0] = row[0];
      dest[1..].copy_from_slice(&row[3..]);
    }
    Ok(RowMajorMatrix::new(values, width))
  }

  fn witness(&self, traces: Vec<RowMajorMatrix<Val>>) -> SystemWitness<Val> {
    let lookups = if self.rust.gpu_lookup_only {
      traces
        .iter()
        .zip(&self.lookup_plans)
        .map(|(trace, plan)| {
          LookupValues::shape_only(trace.height(), plan.widths())
        })
        .collect()
    } else {
      let lookups = |(ci, trace): (usize, &RowMajorMatrix<Val>)| {
        trace_lookups(
          &self.lookup_plans[ci],
          trace,
          self.system.circuits[ci].preprocessed.as_ref(),
        )
      };
      #[cfg(feature = "parallel")]
      let lookups = traces.par_iter().enumerate().map(lookups).collect();
      #[cfg(not(feature = "parallel"))]
      let lookups = traces.iter().enumerate().map(lookups).collect();
      lookups
    };
    SystemWitness { traces, lookups }
  }

  /// Prove a single-shard execution padded to `log_heights` (every circuit
  /// active, fixed tables at their height), with no boundary messages.
  pub fn prove_normalized(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    record: Execution<B>,
    log_heights: &[u8],
  ) -> Result<(Vec<Val>, BatchProof), String> {
    if log_heights.len() != self.system.circuits.len() {
      return Err(format!(
        "expected {} normalized circuit log heights, got {}",
        self.system.circuits.len(),
        log_heights.len()
      ));
    }
    let rows = self.execution_rows(&record);
    for (index, ((&log, circuit), &rows)) in
      log_heights.iter().zip(&self.system.circuits).zip(&rows).enumerate()
    {
      if !(1..=26).contains(&log) {
        return Err(format!(
          "circuit {index} log height {log} must be in 1..=26"
        ));
      }
      if circuit.preprocessed_height != 0
        && circuit.preprocessed_height != 1 << log
      {
        return Err(format!(
          "fixed circuit {index} requires height {}, got 2^{log}",
          circuit.preprocessed_height
        ));
      }
      if rows > 1 << log {
        return Err(format!(
          "circuit {index} has {rows} unpadded rows, exceeding normalized height 2^{log}"
        ));
      }
    }
    check_system_shape(
      &self.system,
      &vec![true; log_heights.len()],
      log_heights,
    )?;
    let claim = self.claim(entry, args, output)?;
    let mut generated = self.rust.generate_stage_1(&record, entry, args)?;
    drop(record);
    let convert = |(source, &log): (&Source, &u8)| {
      let height = 1usize << log;
      match *source {
        Source::Function { ci } | Source::Table { ci } => {
          let mut trace = std::mem::replace(
            &mut generated[ci],
            RowMajorMatrix::new(vec![], 1),
          );
          if trace.height() > height {
            return Err(format!("{} trace exceeds 2^{log}", self.names[ci]));
          }
          trace.values.resize(trace.width * height, Val::ZERO);
          Ok(trace)
        },
        Source::Rom { ci, words, rows } => {
          Self::rom_rows(&generated[ci], words, rows)
        },
      }
    };
    let traces = self
      .sources
      .iter()
      .zip(log_heights)
      .map(convert)
      .collect::<Result<Vec<_>, String>>()?;
    drop(generated);
    let mut witness = Some(self.witness(traces));
    let proof = self
      .system
      .prove_batch_with(
        &self.key,
        &[vec![claim.clone()]],
        vec![],
        multi_stark::batch::Retention::Retain,
        |_| witness.take().expect("a retained shard is built once"),
      )
      .map_err(|e| e.to_string())?;
    self.verify_batch(entry, args, output, &proof)?;
    Ok((claim, proof))
  }

  /// Verify with the exported system and the public call alone.
  pub fn verify_batch(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &BatchProof,
  ) -> Result<(), String> {
    batch::verify(
      &self.system,
      self.parameters().log_blowup,
      &[self.claim(entry, args, output)?],
      proof,
    )
  }

  /// Compare every exported circuit with [`Backend`]'s lowering of the same
  /// circuit at `trials` pseudo-random points: function circuits and map
  /// tables as constraint values (nonzero, as a set) and lookup messages (as
  /// a multiset), map tables also by their fixed matrices; a ROM table
  /// through the row conversion, its message at `[mult, words…]` with fixed
  /// `addr` against the [`Backend`] ROM's pull at `[mult, 1, addr, words…]`.
  pub fn cross_check(&self, trials: usize) -> Result<CrossCheck, String> {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
      seed ^= seed << 13;
      seed ^= seed >> 7;
      seed ^= seed << 17;
      Val::from_u64(seed % Val::ORDER_U64)
    };
    let mut report = CrossCheck {
      trials,
      function_circuits: 0,
      map_tables: 0,
      rom_tables: 0,
      mismatches: vec![],
    };
    for (position, source) in self.sources.iter().enumerate() {
      let lean = &self.system.circuits[position];
      let rust = &self.rust.system.circuits[source.ci()];
      let name = &self.names[position];
      let mut same = true;
      match *source {
        Source::Function { .. } | Source::Table { .. } => {
          if matches!(source, Source::Function { .. }) {
            report.function_circuits += 1;
          } else {
            report.map_tables += 1;
            same &= lean.preprocessed.as_ref().map(|m| &m.values)
              == rust.preprocessed.as_ref().map(|m| &m.values);
          }
          same &= lean.main_width == rust.main_width
            && lean.preprocessed_width == rust.preprocessed_width
            && lean.num_lookups == rust.num_lookups;
          for _ in 0..trials {
            if !same {
              break;
            }
            let main: Vec<Val> = (0..lean.main_width).map(|_| next()).collect();
            let fixed: Vec<Val> =
              (0..lean.preprocessed_width).map(|_| next()).collect();
            same &= point(&lean.graph, &main, &fixed)?
              == point(&rust.graph, &main, &fixed)?;
          }
        },
        Source::Rom { words, .. } => {
          report.rom_tables += 1;
          same &= lean.graph.zeros.is_empty() && lean.num_lookups == 1;
          for _ in 0..trials {
            if !same {
              break;
            }
            let main: Vec<Val> = (0..=words).map(|_| next()).collect();
            let address = next();
            let mut row = vec![main[0], Val::ONE, address];
            row.extend_from_slice(&main[1..]);
            let ours = lookup(&lean.graph, 0, &main, &[address])?;
            let theirs = lookup(&rust.graph, 0, &row, &[])?;
            same &= ours == theirs;
          }
        },
      }
      if !same {
        report.mismatches.push(format!("{position}: {name}"));
      }
    }
    if report.mismatches.is_empty() {
      Ok(report)
    } else {
      Err(format!(
        "the exported circuits differ from the Rust lowering: {}",
        report.mismatches.join(", ")
      ))
    }
  }
}

/// Node values of a one-row graph at `(main, fixed)`; `None` for nodes that
/// read another row, stage two, publics or row selectors.
fn evaluate(
  graph: &ConstraintGraph<Val>,
  main: &[Val],
  fixed: &[Val],
) -> Vec<Option<Val>> {
  let mut values: Vec<Option<Val>> = Vec::with_capacity(graph.nodes.len());
  for node in &graph.nodes {
    let get = |id: &multi_stark::graph::NodeId| values[id.index()];
    let value = match node {
      Node::Const(k) => Some(*k),
      Node::Var(c) if c.offset == RowOffset::Current => match c.source {
        Column::Main => main.get(c.index as usize).copied(),
        Column::Preprocessed => fixed.get(c.index as usize).copied(),
        Column::Stage2 => None,
      },
      Node::Add(a, b) => get(a).zip(get(b)).map(|(a, b)| a + b),
      Node::Sub(a, b) => get(a).zip(get(b)).map(|(a, b)| a - b),
      Node::Mul(a, b) => get(a).zip(get(b)).map(|(a, b)| a * b),
      Node::Neg(a) => get(a).map(|a| -a),
      _ => None,
    };
    values.push(value);
  }
  values
}

type Message = Vec<u64>;

/// Lookup `index` of `graph` as `[multiplicity, args…]`, from its node values.
fn message(
  graph: &ConstraintGraph<Val>,
  values: &[Option<Val>],
  index: usize,
) -> Result<Message, String> {
  let l = graph.lookups.get(index).ok_or("missing lookup")?;
  std::iter::once(&l.multiplicity)
    .chain(&l.args)
    .map(|id| {
      values[id.index()]
        .map(|v| v.as_canonical_u64())
        .ok_or_else(|| "a lookup reads another row".to_owned())
    })
    .collect()
}

/// Lookup `index` of `graph` at `(main, fixed)`.
fn lookup(
  graph: &ConstraintGraph<Val>,
  index: usize,
  main: &[Val],
  fixed: &[Val],
) -> Result<Message, String> {
  message(graph, &evaluate(graph, main, fixed), index)
}

/// The nonzero constraint values (as a set) and the lookup messages (as a
/// multiset) of a one-row graph at `(main, fixed)`.
fn point(
  graph: &ConstraintGraph<Val>,
  main: &[Val],
  fixed: &[Val],
) -> Result<(Vec<u64>, Vec<Message>), String> {
  let values = evaluate(graph, main, fixed);
  let mut zeros = graph
    .zeros
    .iter()
    .map(|z| {
      values[z.index()]
        .map(|v| v.as_canonical_u64())
        .ok_or("a constraint reads another row")
    })
    .collect::<Result<Vec<_>, _>>()?;
  zeros.retain(|&z| z != 0);
  zeros.sort_unstable();
  zeros.dedup();
  let mut lookups = (0..graph.lookups.len())
    .map(|i| message(graph, &values, i))
    .collect::<Result<Vec<_>, _>>()?;
  lookups.sort();
  Ok((zeros, lookups))
}

/// Smallest power-of-two log height `>= log_h.max(min_log)` and `<= max_log`
/// satisfying `(max_log - aligned) % max_log_arity == 0` when
/// `max_log_arity > 1`.
///
/// Aligning every active matrix height to `max_log - k * max_log_arity` avoids
/// forced low-arity FRI commit rounds on `max_log_arity > 1`.
pub fn align_log_height(
  log_h: usize,
  min_log: usize,
  max_log: usize,
  max_log_arity: usize,
) -> usize {
  let h = log_h.max(min_log);
  if max_log_arity <= 1 || h >= max_log {
    return h;
  }
  let rem = (max_log - h) % max_log_arity;
  if rem == 0 { h } else { (h + rem).min(max_log) }
}

/// Mandatory minimum power-of-two log height for any active outer circuit
/// under `(fri, is_zk)`:
/// - `v6-zk` requires `log_h >= min_zk_log_degree_for_arity(num_queries, 3,
///   max_log_arity)` (each FRI query opens a `2^max_log_arity`-element folding
///   coset of the blinding polynomial) AND
///   `effective_log_h = log_h + 1 > log_final_poly_len` (i.e. `log_h >= lfp`).
/// - Transparent `v6` requires `log_h > log_final_poly_len` whenever `lfp > 0`.
pub const fn min_outer_log_height(fri: FriParameters, is_zk: bool) -> usize {
  if is_zk {
    let zk_min = stark_key::security::min_zk_log_degree_for_arity(
      fri.num_queries,
      3,
      fri.max_log_arity,
    );
    let lfp_min = fri.log_final_poly_len;
    let m = if zk_min >= lfp_min { zk_min } else { lfp_min };
    if m >= 1 { m } else { 1 }
  } else if fri.log_final_poly_len > 0 {
    fri.log_final_poly_len + 1
  } else {
    1
  }
}

/// Configuration for [`WideOuterBackend`]: generalized Protocol `v6` / `v6-zk`
/// outer FRI proving over Lean-exported `WideExport` (`lean-wide-v1`) or
/// standalone `.ixa` circuits.
#[derive(Clone, Copy)]
pub struct WideOuterConfig {
  pub commitment: CommitmentParameters,
  pub fri: FriParameters,
  pub is_zk: bool,
  /// Align fixed and active dynamic trace log-heights to
  /// `max_log - k * fri.max_log_arity` to eliminate forced low-arity FRI steps.
  pub align_heights_to_fri_arity: bool,
  /// Optional explicit alignment anchor `max_log`. When `None`, derived
  /// deterministically from the export's maximum capacity (or dynamic trace
  /// peak in standalone mode).
  pub align_max_log: Option<usize>,
  /// Optional cell cap (`width * height`) above which dynamic circuits skip
  /// arity padding (while still obeying the hard `min_outer_log_height` floor)
  /// so an ultra-wide circuit like `Blake3::compress` is not unnecessarily
  /// doubled in LDE RAM.
  pub max_align_cells: Option<usize>,
  /// When `true` (and backed by a Lean `Export`), every circuit is proven
  /// active at its exact aligned capacity so outer `active`/`log_degrees` are
  /// 100% witness-independent.
  pub fixed_outer_shape: bool,
  pub device: Option<i32>,
  /// Retain the [`ProverKey`] for proving (`true`) or drop it immediately for
  /// lightweight CPU verification (`false`).
  pub keep_prover_key: bool,
  /// Enforce the full 128-bit production security floor (`true` in production;
  /// `false` only for small toy-parameter unit tests).
  pub enforce_security_floor: bool,
}

impl WideOuterConfig {
  pub fn validate(&self) -> Result<(), String> {
    if !(1..=4).contains(&self.fri.max_log_arity) {
      return Err(format!(
        "unsupported outer max_log_arity {}: expected 1..=4",
        self.fri.max_log_arity
      ));
    }
    if self.commitment.cap_height > 12 {
      return Err(format!(
        "unsupported outer cap_height {}: expected <= 12",
        self.commitment.cap_height
      ));
    }
    if self.fri.log_final_poly_len > 12 {
      return Err(format!(
        "unsupported outer log_final_poly_len {}: expected <= 12",
        self.fri.log_final_poly_len
      ));
    }
    if self.enforce_security_floor {
      let floor_cp = CommitmentParameters {
        log_blowup: self.commitment.log_blowup,
        cap_height: 0,
      };
      let floor_fp = FriParameters {
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: self.fri.num_queries,
        commit_proof_of_work_bits: self.fri.commit_proof_of_work_bits,
        query_proof_of_work_bits: self.fri.query_proof_of_work_bits,
      };
      stark_key::security::check(&floor_cp, &floor_fp)?;
    } else if !stark_key::security::LOG_BLOWUP_RANGE
      .contains(&self.commitment.log_blowup)
      || self.fri.num_queries == 0
    {
      return Err(
        "expected log_blowup in 1..=4 and positive num_queries".into(),
      );
    }
    if self.is_zk && self.commitment.log_blowup < 3 {
      return Err(format!(
        "v6-zk outer backend requires log_blowup >= 3 (got {})",
        self.commitment.log_blowup
      ));
    }
    if self.device.is_some_and(|d| d < 0) {
      return Err("negative CUDA device".into());
    }
    #[cfg(not(feature = "cuda"))]
    if self.device.is_some() {
      return Err(
        "GPU device requested from a CPU build; build with the cuda feature"
          .into(),
      );
    }
    #[cfg(feature = "cuda")]
    if self.keep_prover_key && self.commitment.cap_height != 0 {
      return Err(format!(
        "CUDA proving requires cap_height = 0 (got {})",
        self.commitment.cap_height
      ));
    }
    Ok(())
  }
}

/// Standalone outer proof produced by [`WideOuterBackend`].
///
/// Transparent Protocol `v6` proofs are 1-shard Stage-1 pinned `BatchProof`s
/// (`stage_1_pinning = 1`, zero `MEMSEG` boundary messages), directly
/// verifiable by pure-Lean `CertiFri.Stark.Profile.verifyBytesPinned`.
/// Hiding `v6-zk` proofs remain unpinned single `ZkProof`s (out of Release 0.5
/// formal scope).
#[allow(clippy::large_enum_variant)]
pub enum WideOuterProof {
  Transparent(BatchProof),
  Zk(ZkProof),
}

fn prove_one_shard_pinned(
  system: &System<GoldilocksBlake3V6Config>,
  key: &ProverKey<GoldilocksBlake3V6Config>,
  claims: &[&[Val]],
  stage1: multi_stark::prover::Stage1<GoldilocksBlake3V6Config>,
) -> Result<BatchProof, String> {
  let header = stage1.header(claims);
  let preamble = BatchPreamble { headers: vec![header], messages: Vec::new() };
  let pinning = system.pinning_transcript(&preamble);
  let retained = [Some(stage1)];
  let pins = system
    .batch_pins(
      key,
      &preamble,
      pinning.point(),
      &retained,
      |_| -> Result<multi_stark::witness::PreparedWitness<Val>, String> {
        unreachable!("shard 0 is retained")
      },
    )
    .map_err(|e| format!("v6 pinned batch_pins failed: {e}"))?;
  let transcript = pinning.absorb(pins.values());
  let [Some(stage1)] = retained else {
    unreachable!("shard 0 is retained")
  };
  let proof = system
    .prove_batch_shard(key, stage1, claims, &transcript, &pins, 0)
    .map_err(|e| format!("v6 pinned prove_batch_shard failed: {e:?}"))?;
  Ok(BatchProof { preamble, proofs: vec![proof], pinned: pins.into_values() })
}

/// Pad a `Kind::Map` preprocessed matrix to `target_rows` by repeating valid
/// row 0. Repeating a valid map claim preserves table membership while padding
/// rows receive multiplicity 0 in the main trace.
fn pad_map_preprocessed(prep: &mut RowMajorMatrix<Val>, target_rows: usize) {
  let cur_h = prep.height();
  if target_rows <= cur_h || cur_h == 0 {
    return;
  }
  let w = prep.width;
  let row0 = prep.values[..w].to_vec();
  prep.values.reserve((target_rows - cur_h) * w);
  for _ in cur_h..target_rows {
    prep.values.extend_from_slice(&row0);
  }
}

/// Pad a Lean `romCircuit` preprocessed address matrix `[0, 1, ..., cur_h - 1]`
/// to `[0, 1, ..., target_rows - 1]`. Every address remains unique, so zero
/// `MEMSEG` boundary messages are needed.
fn pad_rom_preprocessed(prep: &mut RowMajorMatrix<Val>, target_rows: usize) {
  let cur_h = prep.height();
  if target_rows <= cur_h {
    return;
  }
  debug_assert_eq!(prep.width, 1);
  prep.values.reserve(target_rows - cur_h);
  for addr in cur_h..target_rows {
    prep.values.push(Val::from_usize(addr));
  }
}

fn check_degree_bounds(
  inputs: &[CircuitInputs<Val>],
  names: &[String],
  log_blowup: usize,
  is_zk: bool,
) -> Result<(), String> {
  let blowup = 1usize << log_blowup;
  let max_degree = if is_zk { blowup } else { blowup + 1 };
  for (input, name) in inputs.iter().zip(names) {
    let user_degree = input.constraints.iter().map(degree).max().unwrap_or(0);
    let lookup_degree = input
      .lookups
      .iter()
      .map(|l| {
        (l.args.iter().map(degree).max().unwrap_or(0) + 1)
          .max(degree(&l.multiplicity))
      })
      .max()
      .unwrap_or(1);
    if user_degree.max(lookup_degree) > max_degree {
      return Err(format!(
        "{name}: increase log_blowup for {} constraint degree {} (limit {max_degree})",
        if is_zk { "v6-zk" } else { "v6" },
        user_degree.max(lookup_degree)
      ));
    }
  }
  Ok(())
}

/// The largest log trace height of an outer system: `31 - log_blowup` for the
/// transparent (unpinned `v6`) configuration, `31 - 1 - log_blowup` for the
/// hiding one ([`zk::zk_max_log_degree`]).
fn outer_max_log_degree(config: &WideOuterConfig) -> Result<usize, String> {
  let log_blowup = config.commitment.log_blowup;
  if config.is_zk {
    zk::zk_max_log_degree(log_blowup)
  } else {
    Ok(multi_stark::types::v6_max_log_degree(log_blowup, false))
  }
}

enum WideOuterSystem {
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

impl WideOuterSystem {
  fn build(
    inputs: Vec<CircuitInputs<Val>>,
    names: &[String],
    config: WideOuterConfig,
  ) -> Result<Self, String> {
    check_degree_bounds(
      &inputs,
      names,
      config.commitment.log_blowup,
      config.is_zk,
    )?;
    let blowup = 1usize << config.commitment.log_blowup;
    let device = if config.keep_prover_key { config.device } else { None };
    let fixed: Vec<(usize, RowMajorMatrix<Val>)> = inputs
      .iter()
      .enumerate()
      .filter_map(|(ci, input)| input.preprocessed.clone().map(|t| (ci, t)))
      .collect();
    if config.is_zk {
      let ext_degree =
        multi_stark::system::extension_params::<GoldilocksBlake3V6ZkConfig>()
          .degree;
      let sc = GoldilocksBlake3V6ZkConfig::with_options(
        config.commitment,
        config.fri,
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        device,
      );
      let (mut system, key) = System::new(sc, inputs);
      for circuit in &mut system.circuits {
        lookup_groups::retune_with_zk(circuit, blowup, ext_degree, true);
      }
      system.vk_digest = compute_vk_digest_with_domain::<Val, ExtVal3>(
        &system.circuits,
        Blake3Domain::ZkVerifyingKey,
      );
      let key = config.keep_prover_key.then_some(key);
      #[cfg(feature = "cuda")]
      if key.is_none() {
        multi_stark::cuda::release_device_memory();
      }
      Ok(Self::Zk { system, key, fixed })
    } else {
      let ext_degree =
        multi_stark::system::extension_params::<GoldilocksBlake3V6Config>()
          .degree;
      let sc = GoldilocksBlake3V6Config::with_device(
        config.commitment,
        config.fri,
        FriBatching::Tensor,
        device,
      )
      .with_stage_1_pinning(true);
      let (mut system, key) = System::new(sc, inputs);
      for circuit in &mut system.circuits {
        lookup_groups::retune_with_zk(circuit, blowup, ext_degree, false);
      }
      system.vk_digest = compute_vk_digest::<Val, ExtVal3>(&system.circuits);
      let key = config.keep_prover_key.then_some(key);
      #[cfg(feature = "cuda")]
      if key.is_none() {
        multi_stark::cuda::release_device_memory();
      }
      Ok(Self::Transparent { system, key, fixed })
    }
  }

  fn circuits(&self) -> &[multi_stark::system::Circuit<Val>] {
    match self {
      Self::Transparent { system, .. } => &system.circuits,
      Self::Zk { system, .. } => &system.circuits,
    }
  }

  fn vk_digest(&self) -> [u8; 32] {
    match self {
      Self::Transparent { system, .. } => system.vk_digest,
      Self::Zk { system, .. } => system.vk_digest,
    }
  }

  /// The verifying key in CertiFRI's byte layout: `stark_key::try_to_bytes`
  /// for the transparent system, `stark_key::try_to_bytes_zk` for the hiding one.
  fn key_bytes(&self, config: &WideOuterConfig) -> Result<Vec<u8>, String> {
    match self {
      Self::Transparent { system, .. } => {
        stark_key::try_to_bytes(system, config.commitment, config.fri)
      },
      Self::Zk { system, .. } => {
        stark_key::try_to_bytes_zk(system, config.commitment, config.fri)
      },
    }
  }

  fn fixed_traces(&self) -> &[(usize, RowMajorMatrix<Val>)] {
    match self {
      Self::Transparent { fixed, .. } | Self::Zk { fixed, .. } => fixed,
    }
  }

  fn config_max_log_degree(&self) -> usize {
    match self {
      Self::Transparent { system, .. } => system.config.max_log_degree(),
      Self::Zk { system, .. } => system.config.max_log_degree(),
    }
  }

  fn preprocessed_roots(&self) -> Option<Vec<[u8; 32]>> {
    match self {
      Self::Transparent { system, .. } => {
        system.preprocessed_commit.as_ref().map(|c| c.roots().to_vec())
      },
      Self::Zk { system, .. } => {
        system.preprocessed_commit.as_ref().map(|c| c.roots().to_vec())
      },
    }
  }

  fn zk_randomizer_width(&self) -> usize {
    match self {
      Self::Transparent { .. } => 0,
      Self::Zk { system, .. } => system.config.zk_randomizer_width(),
    }
  }

  fn min_log_degree(&self) -> usize {
    match self {
      Self::Transparent { .. } => 0,
      Self::Zk { system, .. } => system.config.min_log_degree(),
    }
  }

  fn prove_ref(
    &self,
    claim: &[Val],
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<WideOuterProof, String> {
    match self {
      Self::Transparent { system, key, .. } => {
        let key =
          key.as_ref().ok_or("verifier-only WideOuterBackend cannot prove")?;
        let stage1 = system.prove_stage_1_streaming(traces);
        let batch = prove_one_shard_pinned(system, key, &[claim], stage1)?;
        system
          .verify_one_shard(&[claim], &batch)
          .map_err(|e| format!("v6 pinned outer STARK self-verify failed: {e:?}"))?;
        Ok(WideOuterProof::Transparent(batch))
      },
      Self::Zk { system, key, .. } => {
        let key =
          key.as_ref().ok_or("verifier-only WideOuterBackend cannot prove")?;
        let stage1 = system.prove_stage_1_streaming(traces);
        let proof = system.prove_committed(key, &[claim], stage1);
        system.verify(claim, &proof).map_err(|e| {
          format!("v6-zk outer STARK self-verify failed: {e:?}")
        })?;
        Ok(WideOuterProof::Zk(proof))
      },
    }
  }

  fn prove_and_drop_key(
    &mut self,
    claim: &[Val],
    traces: Vec<RowMajorMatrix<Val>>,
  ) -> Result<WideOuterProof, String> {
    match self {
      Self::Transparent { system, key, .. } => {
        let key =
          key.take().ok_or("verifier-only WideOuterBackend cannot prove")?;
        let stage1 = system.prove_stage_1_streaming(traces);
        let batch = prove_one_shard_pinned(system, &key, &[claim], stage1)?;
        drop(key);
        #[cfg(feature = "cuda")]
        multi_stark::cuda::release_device_memory();
        system
          .verify_one_shard(&[claim], &batch)
          .map_err(|e| format!("v6 pinned outer STARK self-verify failed: {e:?}"))?;
        Ok(WideOuterProof::Transparent(batch))
      },
      Self::Zk { system, key, .. } => {
        let key =
          key.take().ok_or("verifier-only WideOuterBackend cannot prove")?;
        let stage1 = system.prove_stage_1_streaming(traces);
        let proof = system.prove_committed(&key, &[claim], stage1);
        drop(key);
        #[cfg(feature = "cuda")]
        multi_stark::cuda::release_device_memory();
        system.verify(claim, &proof).map_err(|e| {
          format!("v6-zk outer STARK self-verify failed: {e:?}")
        })?;
        Ok(WideOuterProof::Zk(proof))
      },
    }
  }

  fn verify_raw(
    &self,
    claim: &[Val],
    proof: &WideOuterProof,
    log_blowup: usize,
    max_htensor_volume: u128,
  ) -> Result<(), String> {
    match (self, proof) {
      (Self::Transparent { system, .. }, WideOuterProof::Transparent(batch)) => {
        if batch.proofs.len() != 1
          || batch.preamble.headers.len() != 1
          || !batch.preamble.messages.is_empty()
          || batch.pinned.len() != 1
        {
          return Err(
            "v6 pinned outer proof must have 1 shard, 1 pin table, and no messages"
              .into(),
          );
        }
        let p = &batch.proofs[0];
        stark_key::security::check_shard_htensor_cap(
          system,
          &p.active,
          &p.log_degrees,
          log_blowup,
          max_htensor_volume,
        )?;
        system
          .verify_one_shard(&[claim], batch)
          .map_err(|e| format!("v6 pinned outer STARK verification failed: {e:?}"))
      },
      (Self::Zk { system, .. }, WideOuterProof::Zk(p)) => {
        stark_key::security::check_shard_htensor_cap(
          system,
          &p.active,
          &p.log_degrees,
          log_blowup,
          max_htensor_volume,
        )?;
        system
          .verify(claim, p)
          .map_err(|e| format!("v6-zk outer STARK verification failed: {e:?}"))
      },
      _ => Err(
        "outer proof mode mismatch (cross-mode transparent/ZK replay rejected)"
          .into(),
      ),
    }
  }
}

enum OuterRowGen<'p, 'a, B: WitnessField> {
  Exported {
    rust: Box<Backend<'p, 'a, B>>,
    sources: Vec<Source>,
    capacities: Vec<usize>,
    request: Vec<Val>,
    bound: u64,
  },
  Standalone {
    plan: Shared<'p, TracePlan<'a, B>>,
    tables: Vec<tables::FixedTable>,
    rom: rom::Rom,
    lookup_plans: Vec<LookupPlan>,
    member_lookup_plans: Vec<witness::MemberLookupPlan>,
    circuit_chips: Vec<Vec<usize>>,
    circuit_lanes: Vec<usize>,
    members: Vec<Vec<usize>>,
    placements: Vec<grouping::Placement>,
  },
}

/// Generalized outer Protocol `v6` / `v6-zk` STARK backend for Lean-exported
/// `WideExport` (`lean-wide-v1`) or standalone `.ixa` circuits.
///
/// Supports arbitrary outer FRI parameters (`max_log_arity` up to 4,
/// `log_final_poly_len` up to 12), FRI-arity height alignment across fixed and
/// dynamic traces, `v6-zk` hiding PCS with zero `MEMSEG` boundary messages,
/// and the unified streaming/CUDA spilled prover path.
pub struct WideOuterBackend<'p, 'a, B: WitnessField = PrimeField> {
  rows: OuterRowGen<'p, 'a, B>,
  system: WideOuterSystem,
  names: Vec<String>,
  config: WideOuterConfig,
  align_max_log: Option<usize>,
}

impl<'p, 'a, B: WitnessField> WideOuterBackend<'p, 'a, B> {
  /// Build an outer `v6` or `v6-zk` backend directly from a Lean `wide_export`
  /// [`Export`] (`lean-wide-v1`). Every circuit (`Unit`, `Group`, shared `Map`,
  /// fixed-address scalar `Rom`) comes literally from `export`, with fixed
  /// tables deterministically padded to satisfy `min_outer_log_height` and
  /// optional FRI-arity height alignment.
  pub fn from_export(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    export: Export,
    config: WideOuterConfig,
  ) -> Result<Self, String> {
    config.validate()?;
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    // `rust` is used strictly as a stage-one row generator and circuit-order
    // metadata helper; `Parameters::DEFAULT` (lb=2) avoids redundant lb=4
    // fixed-table LDE work on the helper backend.
    let rust = Backend::assemble(
      plan,
      Parameters::DEFAULT,
      true,
      RomLayout::Scalar,
      None,
      false,
      false,
      config.keep_prover_key,
    )?;

    let order = rust.wide_order()?;
    if export.tables.len() != order.len() {
      return Err(format!(
        "the export has {} tables, the program {} circuits",
        export.tables.len(),
        order.len()
      ));
    }

    let min_log = min_outer_log_height(config.fri, config.is_zk);
    let max_valid_log = outer_max_log_degree(&config)?;
    if min_log > max_valid_log {
      return Err(format!(
        "minimum outer log height ({min_log}) exceeds the height cap ({max_valid_log})"
      ));
    }

    let export_max_log = export
      .tables
      .iter()
      .map(|t| t.rows.max(1).next_power_of_two().ilog2() as usize)
      .max()
      .unwrap_or(min_log)
      .max(min_log);
    let align_max_log =
      if config.align_heights_to_fri_arity && config.fri.max_log_arity > 1 {
        Some(
          config
            .align_max_log
            .unwrap_or(export_max_log)
            .max(min_log)
            .min(max_valid_log),
        )
      } else {
        None
      };

    let layout = rust.plan.layout()?;
    let functions = rust.members.len();
    let roms = functions + rust.tables.len();
    let callables = rust.plan.program.program.functions.len();
    let mut inputs = Vec::with_capacity(order.len());
    let mut names = Vec::with_capacity(order.len());
    let mut sources = Vec::with_capacity(order.len());
    let mut capacities = Vec::with_capacity(order.len());

    for (position, (table, &ci)) in
      export.tables.into_iter().zip(&order).enumerate()
    {
      let name = &rust.names[ci];
      let mut circuit = table.circuit;
      let mut table_rows = table.rows;
      let (expected, source) = if ci < functions {
        let kind = match layout.circuits[ci] {
          FunctionCircuit::Chip(c) => {
            Kind::Unit { chip: rust.plan.artifact.chips[c].name.clone() }
          },
          FunctionCircuit::Group(g) => {
            Kind::Group { group: rust.plan.artifact.groups[g].name.clone() }
          },
        };
        let raw_log = table_rows.max(2).next_power_of_two().ilog2() as usize;
        let target_log = match align_max_log {
          Some(anchor) => {
            align_log_height(raw_log, min_log, anchor, config.fri.max_log_arity)
          },
          None => raw_log.max(min_log),
        };
        if target_log > max_valid_log {
          return Err(format!(
            "wide table {position} ({name}) target height 2^{target_log} exceeds the height cap"
          ));
        }
        table_rows = 1usize << target_log;
        (kind, Source::Function { ci })
      } else if ci < roms {
        let maps = rust.tables[ci - functions].maps();
        if !table_rows.is_power_of_two() {
          return Err(format!(
            "wide map table {position} ({name}) height {table_rows} is not a power of two"
          ));
        }
        let raw_log = table_rows.ilog2() as usize;
        let target_log = match align_max_log {
          Some(anchor) => {
            align_log_height(raw_log, min_log, anchor, config.fri.max_log_arity)
          },
          None => raw_log.max(min_log),
        };
        if target_log > max_valid_log {
          return Err(format!(
            "wide map table {position} ({name}) target height 2^{target_log} exceeds the height cap"
          ));
        }
        let target_rows = 1usize << target_log;
        if let Some(prep) = circuit.preprocessed.as_mut() {
          pad_map_preprocessed(prep, target_rows);
        }
        table_rows = target_rows;
        let pair = !config.is_zk
          && pair_lookups(maps.len(), table_rows, config.commitment.log_blowup);
        circuit.lookup_group_size = if pair { 2 } else { 1 };
        let kind = Kind::Map {
          callables: maps.iter().map(|&m| (callables + m) as u64).collect(),
        };
        (kind, Source::Table { ci })
      } else {
        let words = rust.rom.widths[ci - roms];
        let addresses = circuit.preprocessed.as_ref().is_some_and(|f| {
          f.width == 1
            && f
              .values
              .iter()
              .enumerate()
              .all(|(i, &a)| a == Val::from_usize(i))
        });
        if circuit.main_width != words + 1
          || !addresses
          || !table_rows.is_power_of_two()
          || !circuit.constraints.is_empty()
          || circuit.lookups.len() != 1
        {
          return Err(format!(
            "wide table {position} ({name}) is not romCircuit {words}"
          ));
        }
        let raw_log = table_rows.ilog2() as usize;
        let target_log = match align_max_log {
          Some(anchor) => {
            align_log_height(raw_log, min_log, anchor, config.fri.max_log_arity)
          },
          None => raw_log.max(min_log),
        };
        if target_log > max_valid_log || target_log > 26 {
          return Err(format!(
            "wide ROM table {position} ({name}) target height 2^{target_log} exceeds supported capacity"
          ));
        }
        let target_rows = 1usize << target_log;
        if let Some(prep) = circuit.preprocessed.as_mut() {
          pad_rom_preprocessed(prep, target_rows);
        }
        table_rows = target_rows;
        (Kind::Rom { words }, Source::Rom { ci, words, rows: table_rows })
      };

      if table.kind != expected {
        return Err(format!(
          "wide table {position} is {:?}, expected {expected:?}",
          table.kind
        ));
      }
      let rust_circuit = &rust.system.circuits[ci];
      if !matches!(source, Source::Rom { .. }) {
        let prep_h = circuit.preprocessed.as_ref().map_or(0, Matrix::height);
        let prep_ok = match source {
          Source::Function { .. } => prep_h == rust_circuit.preprocessed_height,
          Source::Table { .. } => prep_h >= rust_circuit.preprocessed_height,
          Source::Rom { .. } => unreachable!(),
        };
        if circuit.main_width != rust_circuit.main_width || !prep_ok {
          return Err(format!(
            "wide table {position} ({name}) differs in shape"
          ));
        }
      }
      inputs.push(circuit);
      names.push(name.clone());
      sources.push(source);
      capacities.push(table_rows);
    }

    let system = WideOuterSystem::build(inputs, &names, config)?;
    Ok(Self {
      rows: OuterRowGen::Exported {
        rust: Box::new(rust),
        sources,
        capacities,
        request: export.request,
        bound: export.bound,
      },
      system,
      names,
      config,
      align_max_log,
    })
  }

  /// Build an outer `v6` or `v6-zk` backend directly from a Lean-compiled
  /// `.ixa` [`TracePlan`] using standalone non-segmented ROMs (zero `MEMSEG`
  /// boundary messages), `OuterFriParams`, and FRI-arity height alignment.
  pub fn from_plan_standalone(
    plan: impl Into<Shared<'p, TracePlan<'a, B>>>,
    config: WideOuterConfig,
  ) -> Result<Self, String> {
    config.validate()?;
    let plan: Shared<'p, TracePlan<'a, B>> = plan.into();
    if plan.program.field.modulus() != Val::ORDER_U64 {
      return Err(
        "multi-stark outer adapter requires the Goldilocks field".into(),
      );
    }
    let min_log = min_outer_log_height(config.fri, config.is_zk);
    let max_valid_log = outer_max_log_degree(&config)?;
    if min_log > max_valid_log {
      return Err(format!(
        "minimum outer log height ({min_log}) exceeds the height cap ({max_valid_log})"
      ));
    }
    let min_height = 1usize << min_log;

    let rom = rom::Rom::new(&plan, RomLayout::Vectorized);
    let mut inputs = vec![];
    let mut names = vec![];
    let placements = grouping::build(&plan, &rom, &mut inputs, &mut names)?;
    let function_circuits = inputs.len();
    let tables = tables::fixed_tables(
      &plan,
      &mut inputs,
      &mut names,
      config.commitment.log_blowup,
      true,
      min_height,
      config.is_zk,
    )?;
    // Standalone (non-segmented) ROM eliminates cleartext MEMSEG count leakage.
    rom.append_circuits(&mut inputs, &mut names, false)?;

    let align_max_log =
      if config.align_heights_to_fri_arity && config.fri.max_log_arity > 1 {
        config.align_max_log.map(|m| m.max(min_log).min(max_valid_log))
      } else {
        None
      };

    if let Some(anchor) = align_max_log {
      for input in
        &mut inputs[function_circuits..function_circuits + tables.len()]
      {
        if let Some(prep) = input.preprocessed.as_mut() {
          let cur_log = prep.height().ilog2() as usize;
          let target_log = align_log_height(
            cur_log,
            min_log,
            anchor,
            config.fri.max_log_arity,
          );
          if target_log <= max_valid_log {
            pad_map_preprocessed(prep, 1usize << target_log);
          }
        }
      }
    }

    let system = WideOuterSystem::build(inputs, &names, config)?;
    let lookup_plans = system
      .circuits()
      .iter()
      .map(|circuit| LookupPlan::compile(&circuit.graph))
      .collect::<Result<_, _>>()?;
    let member_lookup_plans =
      witness::compile_member_lookup_plans(&placements, system.circuits())?;
    let mut circuit_chips = vec![vec![]; function_circuits];
    let mut circuit_lanes = vec![1usize; function_circuits];
    for (chip, placement) in placements.iter().enumerate() {
      circuit_chips[placement.circuit].push(chip);
      circuit_lanes[placement.circuit] = placement.lanes;
    }
    let mut members = vec![vec![]; function_circuits];
    for (function, &chip) in plan.members.iter().enumerate() {
      members[placements[chip].circuit].push(function);
    }

    Ok(Self {
      rows: OuterRowGen::Standalone {
        plan,
        tables,
        rom,
        lookup_plans,
        member_lookup_plans,
        circuit_chips,
        circuit_lanes,
        members,
        placements,
      },
      system,
      names,
      config,
      align_max_log,
    })
  }

  pub const fn config(&self) -> WideOuterConfig {
    self.config
  }

  pub const fn is_zk(&self) -> bool {
    self.config.is_zk
  }

  pub const fn is_lean_export(&self) -> bool {
    matches!(self.rows, OuterRowGen::Exported { .. })
  }

  pub const fn system_v6(&self) -> Option<&System<GoldilocksBlake3V6Config>> {
    match &self.system {
      WideOuterSystem::Transparent { system, .. } => Some(system),
      WideOuterSystem::Zk { .. } => None,
    }
  }

  pub const fn system_zk(&self) -> Option<&System<GoldilocksBlake3V6ZkConfig>> {
    match &self.system {
      WideOuterSystem::Zk { system, .. } => Some(system),
      WideOuterSystem::Transparent { .. } => None,
    }
  }

  pub fn vk_digest(&self) -> [u8; 32] {
    self.system.vk_digest()
  }

  pub fn preprocessed_roots(&self) -> Option<Vec<[u8; 32]>> {
    self.system.preprocessed_roots()
  }

  /// The outer verifying key in CertiFRI's byte layout: the `v6` key of
  /// `stark-key` (layout [`stark_key::KEY_LAYOUT_VERSION`]) for a transparent
  /// system, the hiding key of [`stark_key::try_to_bytes_zk`] for a hiding one.
  pub fn verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    self.system.key_bytes(&self.config)
  }

  /// The fixed traces of the outer system, by circuit index.
  pub fn fixed_traces(&self) -> &[(usize, RowMajorMatrix<Val>)] {
    self.system.fixed_traces()
  }

  /// The outer system's shape, one line per circuit: main and fixed widths,
  /// fixed height, constraint and lookup counts and the largest constraint
  /// degree; then the height caps of the configuration and of the shape check.
  pub fn shape_report(&self) -> Result<String, String> {
    use std::fmt::Write as _;
    let circuits = self.system.circuits();
    let mut out = String::new();
    let fixed = circuits.iter().filter(|c| c.preprocessed_height != 0).count();
    let lookups: usize = circuits.iter().map(|c| c.graph.lookups.len()).sum();
    let _ = writeln!(
      out,
      "circuits {} (fixed {fixed}), lookups {lookups}, zk {}, config max_log_degree {}, shape-check cap {}, min_log_degree {}",
      circuits.len(),
      self.config.is_zk,
      self.system.config_max_log_degree(),
      outer_max_log_degree(&self.config)?,
      self.min_log_degree(),
    );
    for (ci, (c, name)) in circuits.iter().zip(&self.names).enumerate() {
      let _ = writeln!(
        out,
        "{ci} {name}: main {} fixed {}x{} zeros {} lookups {} max_degree {}",
        c.main_width,
        c.preprocessed_height,
        c.preprocessed_width,
        c.graph.zeros.len(),
        c.graph.lookups.len(),
        c.max_constraint_degree,
      );
    }
    Ok(out)
  }

  pub fn zk_randomizer_width(&self) -> usize {
    self.system.zk_randomizer_width()
  }

  /// Minimum admissible active log height: `0` for transparent `v6`, and for
  /// `v6-zk` the larger of the config's floor and the FRI-arity-aware floor
  /// `min_zk_log_degree_for_arity(num_queries, 3, max_log_arity)`.
  pub fn min_log_degree(&self) -> usize {
    if !self.config.is_zk {
      return 0;
    }
    let arity_min = stark_key::security::min_zk_log_degree_for_arity(
      self.config.fri.num_queries,
      3,
      self.config.fri.max_log_arity,
    );
    self.system.min_log_degree().max(arity_min)
  }

  pub fn num_circuits(&self) -> usize {
    self.system.circuits().len()
  }

  /// Export the outer transparent Protocol `v6` (`stage_1_pinning = 1`)
  /// verifying key in canonical `stark-key` wire format for pure-Lean
  /// verification (`CertiFri.Stark.Profile.verifyBytesPinned`).
  pub fn verifying_key_bytes(&self) -> Result<Vec<u8>, String> {
    match &self.system {
      WideOuterSystem::Transparent { system, .. } => {
        stark_key::try_to_bytes_named(
          system,
          self.config.commitment,
          self.config.fri,
          Some(&self.names),
        )
      },
      WideOuterSystem::Zk { .. } => Err(
        "v6-zk outer verifying key is not covered by transparent stark-key wire format"
          .into(),
      ),
    }
  }

  pub const fn bound(&self) -> Option<u64> {
    match &self.rows {
      OuterRowGen::Exported { bound, .. } => Some(*bound),
      OuterRowGen::Standalone { .. } => None,
    }
  }

  pub fn statistics(&self) -> Vec<CircuitStatistics> {
    let is_zk = self.config.is_zk;
    self
      .system
      .circuits()
      .iter()
      .zip(&self.names)
      .map(|(c, name)| CircuitStatistics {
        name: name.clone(),
        stage1_width: c.main_width,
        stage2_width: c.stage_2_width,
        preprocessed_width: c.preprocessed_width,
        preprocessed_height: c.preprocessed_height,
        lookups: c.num_lookups,
        lookup_group_size: c.lookup_group_size,
        quotient_degree: c.quotient_degree_for(is_zk),
      })
      .collect()
  }

  pub fn claim(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
  ) -> Result<Vec<Val>, String> {
    match &self.rows {
      OuterRowGen::Exported { rust, .. } => rust.claim(entry, args, output),
      OuterRowGen::Standalone { plan, .. } => {
        build_claim(plan, entry, args, output)
      },
    }
  }

  /// Validate that `claim` has the exported request's shape `[CALL, id, 0…]`
  /// when backed by a Lean [`Export`] (no-op in standalone mode).
  pub fn check_request(&self, claim: &[Val]) -> Result<(), String> {
    if let OuterRowGen::Exported { request, .. } = &self.rows
      && (claim.len() != request.len()
        || claim.get(..2) != request.get(..2)
        || request.iter().skip(2).any(|&x| x != Val::ZERO))
    {
      return Err(
        "the claim does not have the exported request's shape".into(),
      );
    }
    Ok(())
  }

  pub fn execution_rows(&self, record: &Execution<B>) -> Vec<usize> {
    match &self.rows {
      OuterRowGen::Exported { rust, sources, .. } => {
        let rows = rust.execution_rows(record);
        sources.iter().map(|s| rows[s.ci()]).collect()
      },
      OuterRowGen::Standalone { members, tables, rom, .. } => {
        let mut out = Vec::with_capacity(self.system.circuits().len());
        for group in members {
          out.push(group.iter().map(|&f| record.queries.tables[f].len()).sum());
        }
        for table in tables {
          out.push(table.height);
        }
        for &w in &rom.widths {
          out.push(
            rom.row_count_for_entries(w, record.memory.width_cells(w).len()),
          );
        }
        out
      },
    }
  }

  fn check_outer_shape(
    &self,
    active: &[bool],
    degrees: &[u8],
  ) -> Result<(), String> {
    let circuits = self.system.circuits();
    if active.len() != circuits.len() || !active.contains(&true) {
      return Err("invalid outer circuit activation".into());
    }
    let min_log_degree = self.min_log_degree();
    let extra_blowup = usize::from(self.config.is_zk);
    let max_log_degree = outer_max_log_degree(&self.config)?;
    let lfp = self.config.fri.log_final_poly_len;
    let mut degrees = degrees.iter();
    let mut budget = 1u64;
    let mut rows = 0u64;

    for (ci, (circuit, &on)) in circuits.iter().zip(active).enumerate() {
      if !on {
        if circuit.preprocessed_height != 0 {
          return Err(format!("inactive fixed table at circuit {ci}"));
        }
        continue;
      }
      let log = *degrees.next().ok_or("missing outer trace height")?;
      let log_usize = usize::from(log);
      if log_usize < min_log_degree {
        return Err(format!(
          "outer circuit {ci} log degree {log} is below minimum {min_log_degree}"
        ));
      }
      if lfp > 0 && log_usize + extra_blowup <= lfp {
        return Err(format!(
          "outer circuit {ci} effective log height {} must exceed log_final_poly_len {lfp}",
          log_usize + extra_blowup
        ));
      }
      if log_usize > max_log_degree {
        return Err(format!(
          "outer circuit {ci} log height {log_usize} exceeds the height cap {max_log_degree}"
        ));
      }
      let height = 1u64 << log;
      if circuit.preprocessed_height != 0
        && circuit.preprocessed_height as u64 != height
      {
        return Err(format!("outer fixed table {ci} height mismatch"));
      }
      let weight = match &self.rows {
        OuterRowGen::Exported { .. } => 1u64,
        OuterRowGen::Standalone { members, tables, rom, .. } => {
          let rom_start = members.len() + tables.len();
          if ci >= rom_start {
            rom.lanes_for_width(rom.widths[ci - rom_start]) as u64
          } else {
            1u64
          }
        },
      };
      rows = height
        .checked_mul(weight)
        .and_then(|w| rows.checked_add(w))
        .filter(|&r| r <= MAX_BATCH_ROWS)
        .ok_or("outer trace rows exceed the batch row bound (2^39)")?;
      budget = height
        .checked_mul(circuit.num_lookups.max(1) as u64)
        .and_then(|n| budget.checked_add(n))
        .filter(|&n| n < Val::ORDER_U64)
        .ok_or("outer lookup count reaches field characteristic")?;
    }
    if degrees.next().is_some() {
      return Err("extra outer trace heights".into());
    }
    Ok(())
  }

  fn build_aligned_traces(
    &self,
    entry: &str,
    args: &[B::Element],
    record: Execution<B>,
  ) -> Result<(Vec<RowMajorMatrix<Val>>, Vec<(usize, usize)>), String> {
    let min_log = min_outer_log_height(self.config.fri, self.config.is_zk);
    let max_valid_log = outer_max_log_degree(&self.config)?;
    let circuits = self.system.circuits();

    let mut traces = match &self.rows {
      OuterRowGen::Exported { rust, sources, capacities, .. } => {
        let mut generated = rust.generate_stage_1(&record, entry, args)?;
        drop(record);
        let mut out = Vec::with_capacity(sources.len());
        for (pos, (source, &cap)) in sources.iter().zip(capacities).enumerate()
        {
          let trace = match *source {
            Source::Function { ci } => {
              let mut tr = std::mem::replace(
                &mut generated[ci],
                RowMajorMatrix::new(vec![], 1),
              );
              if self.config.fixed_outer_shape {
                if tr.height() > cap {
                  return Err(format!(
                    "{} trace height {} exceeds fixed outer capacity {cap}",
                    self.names[pos],
                    tr.height()
                  ));
                }
                tr.values.resize(tr.width * cap, Val::ZERO);
              }
              tr
            },
            Source::Table { ci } => {
              let mut tr = std::mem::replace(
                &mut generated[ci],
                RowMajorMatrix::new(vec![], 1),
              );
              let target_h = circuits[pos].preprocessed_height;
              if tr.height() > target_h {
                return Err(format!(
                  "{} map trace height {} exceeds fixed height {target_h}",
                  self.names[pos],
                  tr.height()
                ));
              }
              tr.values.resize(tr.width * target_h, Val::ZERO);
              tr
            },
            Source::Rom { ci, words, rows } => {
              WideBackend::<B>::rom_rows(&generated[ci], words, rows)?
            },
          };
          out.push(trace);
        }
        out
      },
      OuterRowGen::Standalone {
        plan,
        tables,
        rom,
        lookup_plans,
        member_lookup_plans,
        circuit_chips,
        circuit_lanes,
        members,
        placements,
      } => {
        let view = witness::WitnessView {
          plan,
          circuits,
          tables,
          rom,
          lookup_plans,
          member_lookup_plans,
          circuit_chips,
          circuit_lanes,
          members,
          placements,
        };
        let min_height = 1usize << min_log;
        let mut trs = view
          .generate_with_min_active_height::<false>(
            &record,
            Some((entry, args)),
            min_height,
          )?
          .traces;
        drop(record);
        for (ci, tr) in trs.iter_mut().enumerate() {
          let prep_h = circuits[ci].preprocessed_height;
          if prep_h != 0 && tr.height() < prep_h {
            tr.values.resize(tr.width * prep_h, Val::ZERO);
          }
        }
        trs
      },
    };

    // Determine the alignment anchor `max_log` across all active traces after
    // enforcing the mandatory `min_log` floor.
    let mut max_log = self.align_max_log.unwrap_or(min_log);
    for (ci, tr) in traces.iter().enumerate() {
      let h = tr.height();
      if h > 0 {
        let log_h = (h.ilog2() as usize).max(min_log);
        if circuits[ci].preprocessed_height != 0 {
          max_log =
            max_log.max(circuits[ci].preprocessed_height.ilog2() as usize);
        } else {
          max_log = max_log.max(log_h);
        }
      }
    }

    // Pad dynamic traces to enforce `min_log` and optional FRI-arity alignment.
    for (ci, tr) in traces.iter_mut().enumerate() {
      if circuits[ci].preprocessed_height != 0 {
        continue;
      }
      let h = tr.height();
      if h == 0 {
        continue;
      }
      let cur_log = h.ilog2() as usize;
      let mut target_log = cur_log.max(min_log);
      if self.config.align_heights_to_fri_arity
        && self.config.fri.max_log_arity > 1
        && !self.config.fixed_outer_shape
      {
        let aligned = align_log_height(
          target_log,
          min_log,
          max_log,
          self.config.fri.max_log_arity,
        );
        let fits_cells = self.config.max_align_cells.is_none_or(|cap| {
          tr.width.checked_mul(1usize << aligned).is_some_and(|c| c <= cap)
        });
        if aligned <= max_valid_log && fits_cells {
          target_log = aligned;
        }
      }
      let target_h = 1usize << target_log;
      if target_h > h {
        tr.values.resize(tr.width * target_h, Val::ZERO);
      }
    }

    let dims: Vec<(usize, usize)> =
      traces.iter().map(|t| (t.height(), t.width)).collect();
    let (active, degrees) = trace_shape_for(circuits, &traces, &[])?;
    self.check_outer_shape(&active, &degrees)?;
    Ok((traces, dims))
  }

  /// Prove a standalone outer `v6` or `v6-zk` proof while retaining the
  /// [`ProverKey`] for reuse across multiple proofs.
  pub fn prove(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    record: Execution<B>,
  ) -> Result<(Vec<Val>, WideOuterProof, Vec<(usize, usize)>), String> {
    let claim = self.claim(entry, args, output)?;
    self.check_request(&claim)?;
    let (traces, dims) = self.build_aligned_traces(entry, args, record)?;
    let proof = self.system.prove_ref(&claim, traces)?;
    Ok((claim, proof, dims))
  }

  /// Prove a standalone outer `v6` or `v6-zk` proof and immediately drop the
  /// [`ProverKey`] (and release CUDA device memory when enabled) to minimize
  /// peak RAM/VRAM during self-verification.
  pub fn prove_and_drop_key(
    &mut self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    record: Execution<B>,
  ) -> Result<(Vec<Val>, WideOuterProof, Vec<(usize, usize)>), String> {
    let claim = self.claim(entry, args, output)?;
    self.check_request(&claim)?;
    let (traces, dims) = self.build_aligned_traces(entry, args, record)?;
    let proof = self.system.prove_and_drop_key(&claim, traces)?;
    Ok((claim, proof, dims))
  }

  /// Verify a standalone outer `v6` or `v6-zk` proof against `(entry, args, output)`.
  pub fn verify(
    &self,
    entry: &str,
    args: &[B::Element],
    output: &[B::Element],
    proof: &WideOuterProof,
  ) -> Result<(), String> {
    let claim = self.claim(entry, args, output)?;
    self.verify_claim(&claim, proof)
  }

  /// Verify a standalone outer `v6` or `v6-zk` proof against a prebuilt claim,
  /// enforcing the proved `htensor` cap for the configured FRI profile.
  pub fn verify_claim(
    &self,
    claim: &[Val],
    proof: &WideOuterProof,
  ) -> Result<(), String> {
    let cap = stark_key::security::proved_htensor_cap_for_profile(
      self.config.commitment.log_blowup,
      self.config.fri.num_queries,
      self.config.fri.max_log_arity,
    );
    self.verify_claim_with_htensor_cap(claim, proof, cap)
  }

  /// Verify a standalone outer proof with an explicit `htensor` volume cap
  /// (`2^(kCol + kOpen) * 2^logMaxHeight <= max_htensor_volume`).
  pub fn verify_claim_with_htensor_cap(
    &self,
    claim: &[Val],
    proof: &WideOuterProof,
    max_htensor_volume: u128,
  ) -> Result<(), String> {
    self.check_request(claim)?;
    match proof {
      WideOuterProof::Transparent(batch) => {
        if batch.proofs.len() != 1
          || batch.preamble.headers.len() != 1
          || !batch.preamble.messages.is_empty()
          || batch.pinned.len() != 1
        {
          return Err(
            "v6 pinned outer proof must have 1 shard, 1 pin table, and no messages"
              .into(),
          );
        }
        let p = &batch.proofs[0];
        self.check_outer_shape(&p.active, &p.log_degrees)?;
      },
      WideOuterProof::Zk(p) => {
        self.check_outer_shape(&p.active, &p.log_degrees)?;
      },
    }
    self.system.verify_raw(
      claim,
      proof,
      self.config.commitment.log_blowup,
      max_htensor_volume,
    )
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn block(rows: usize, values: &[u64]) -> Vec<u8> {
    let mut bytes = FIXED_MAGIC.to_vec();
    bytes.extend_from_slice(&(rows as u64).to_le_bytes());
    bytes.extend_from_slice(&((values.len() / rows) as u64).to_le_bytes());
    for &v in values {
      let le = v.to_le_bytes();
      let len = 8 - le.iter().rev().take_while(|&&b| b == 0).count();
      bytes.push(u8::try_from(len).expect("at most eight bytes"));
      bytes.extend_from_slice(&le[..len]);
    }
    bytes
  }

  /// A unit `[a, b, mult]` with `a·a − b = 0` and a pull of `[1, 7, a, b]`,
  /// and `romCircuit 1` over four addresses.
  fn layout() -> Value {
    json!({
      "format": LAYOUT_FORMAT, "modulus": Val::ORDER_U64.to_string(),
      "request": ["1", "7", "0", "0"], "bound": 9,
      "tables": [
        {"kind": "unit", "chip": "f", "rows": 2, "circuit": {
          "width": 3, "fixed_width": 0,
          "nodes": [["var", 0], ["var", 1], ["mul", 0, 0], ["sub", 2, 1],
                    ["const", "0"], ["var", 2], ["sub", 4, 5], ["const", "1"],
                    ["const", "7"]],
          "zeros": [3], "lookups": [[6, [7, 8, 0, 1]]]}},
        {"kind": "rom", "words": 1, "rows": 4, "circuit": {
          "width": 2, "fixed_width": 1,
          "nodes": [["const", "0"], ["var", 0], ["sub", 0, 1], ["const", "2"],
                    ["const", "1"], ["var", 2], ["var", 1]],
          "zeros": [], "lookups": [[2, [3, 4, 5, 6]]]}}
      ]
    })
  }

  #[test]
  fn export_parses_graphs_and_fixed_blocks_literally() {
    let bytes = serde_json::to_vec(&layout()).unwrap();
    let export = Export::parse(&bytes, &block(4, &[0, 1, 2, 3])).unwrap();
    assert_eq!(export.bound, 9);
    assert_eq!(export.request[1], Val::from_u64(7));
    let [unit, rom] = export.tables.as_slice() else { panic!("two tables") };
    assert_eq!(unit.kind, Kind::Unit { chip: "f".into() });
    assert_eq!(unit.circuit.main_width, 3);
    assert_eq!(unit.circuit.constraints.len(), 1);
    assert_eq!(rom.kind, Kind::Rom { words: 1 });
    let fixed = rom.circuit.preprocessed.as_ref().unwrap();
    assert_eq!(fixed.values, (0..4).map(Val::from_u64).collect::<Vec<_>>());
    // A missing, short or trailing fixed block, or a non-Goldilocks layout,
    // is rejected.
    assert!(Export::parse(&bytes, &[]).is_err());
    assert!(Export::parse(&bytes, &block(2, &[0, 1])).is_err());
    let mut trailing = block(4, &[0, 1, 2, 3]);
    trailing.extend(block(1, &[0]));
    assert!(Export::parse(&bytes, &trailing).is_err());
    let mut other = layout();
    other["modulus"] = "7".into();
    let other = serde_json::to_vec(&other).unwrap();
    assert!(Export::parse(&other, &block(4, &[0, 1, 2, 3])).is_err());
    assert!(
      Export::parse(&bytes, &block(4, &[0, 1, 2, Val::ORDER_U64])).is_err()
    );
  }

  #[test]
  fn rom_rows_place_each_cell_at_its_address() {
    let one = Val::ONE;
    let v = Val::from_u64;
    // [count, active, address, word], cells at addresses 0 and 1, padded.
    let trace = RowMajorMatrix::new(
      vec![v(3), one, v(0), v(10), v(1), one, v(1), v(11)]
        .into_iter()
        .chain(Val::zero_vec(8))
        .collect(),
      4,
    );
    let rows = WideBackend::<PrimeField>::rom_rows(&trace, 1, 4).unwrap();
    assert_eq!(rows.height(), 4);
    assert_eq!(rows.values[..4], [v(3), v(10), v(1), v(11)]);
    assert!(rows.values[4..].iter().all(|&x| x == Val::ZERO));
    assert!(WideBackend::<PrimeField>::rom_rows(&trace, 1, 1).is_err());
    let mut repeated = trace.clone();
    repeated.values[6] = v(0);
    assert!(WideBackend::<PrimeField>::rom_rows(&repeated, 1, 4).is_err());
  }

  #[test]
  fn align_log_height_and_fixed_table_padding_preserve_invariants() {
    // mla = 3, max_log = 20, min_log = 9 (v6 with lfp = 8): aligned grid is {11, 14, 17, 20}.
    for (raw, expected) in [
      (1, 11),
      (8, 11),
      (9, 11),
      (10, 11),
      (11, 11),
      (12, 14),
      (16, 17),
      (19, 20),
      (20, 20),
    ] {
      let got = align_log_height(raw, 9, 20, 3);
      assert_eq!(got, expected);
      assert_eq!((20 - got) % 3, 0);
      assert!(got >= 9 && got >= raw);
    }
    // mla = 3, max_log = 20, min_log = 8: aligned grid is {8, 11, 14, 17, 20}.
    assert_eq!(align_log_height(2, 8, 20, 3), 8);
    assert_eq!(align_log_height(9, 8, 20, 3), 11);

    let fp = FriParameters {
      log_final_poly_len: 8,
      max_log_arity: 3,
      num_queries: 58,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 28,
    };
    assert_eq!(min_outer_log_height(fp, false), 9);
    // v6-zk: ((q << 3) + 6).next_power_of_two() = 2^9 for q in {55, 58, 62}.
    for num_queries in [55, 58, 62] {
      let fp = FriParameters { num_queries, ..fp };
      assert_eq!(min_outer_log_height(fp, true), 9);
    }

    // Map table padding repeats row 0.
    let mut map_prep = RowMajorMatrix::new(
      vec![Val::ONE, Val::from_u64(7), Val::ONE, Val::from_u64(9)],
      2,
    );
    pad_map_preprocessed(&mut map_prep, 4);
    assert_eq!(map_prep.height(), 4);
    assert_eq!(
      map_prep.values,
      vec![
        Val::ONE,
        Val::from_u64(7),
        Val::ONE,
        Val::from_u64(9),
        Val::ONE,
        Val::from_u64(7),
        Val::ONE,
        Val::from_u64(7),
      ]
    );

    // ROM table padding extends unique addresses [0..target_rows).
    let mut rom_prep =
      RowMajorMatrix::new(vec![Val::from_u64(0), Val::from_u64(1)], 1);
    pad_rom_preprocessed(&mut rom_prep, 8);
    assert_eq!(rom_prep.height(), 8);
    assert_eq!(rom_prep.values, (0..8).map(Val::from_u64).collect::<Vec<_>>());
  }
}
