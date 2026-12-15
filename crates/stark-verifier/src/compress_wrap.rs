//! Generic Goldilocks Protocol `v6` recursion as a stable input to fixed-shape
//! Endpoint 1 (`v6` / `v6-zk`, `1..=8`-hop) compression.
//!
//! The recursive program verifies a key and claims supplied as data. Its public
//! arguments bind both byte strings, so the compression key can remain fixed
//! while a caller independently authorizes another root key and statement.
//! Normalized wrapper hops prove via streaming `prove_stage_1_streaming` and
//! support disk-backed LDE spilling via [`SPILL_DIR_ENV`]
//! (`IX_SHRINK_SPILL_DIR`).
use aiur::{
  artifact::{EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package},
  bytecode::{CheckedProgram, Program as RawProgram, Type},
  field::{FieldBackend, NativeField},
  hints::{HintChannels, PreparedHints},
  library::{advice::Advice, io::StreamAdvice},
  maps::MapOverrides,
  trace::{
    TracePlan,
    stark::{
      Backend, BatchProof, LookupGroupPolicy, MAX_BATCH_ROWS, Parameters,
      RomLayout, VerifyingKey, rom_lanes,
      wide::{CrossCheck, Export, WideBackend},
    },
  },
};
use multi_stark::{
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::{CommitmentParameters, FriParameters, Val},
};
use serde::{Deserialize, Serialize};
use std::{
  path::{Path, PathBuf},
  sync::Arc,
};

pub const ENTRY: &str = "CompressWrap::verify_root";
pub const STATEMENT_DOMAIN: &[u8; 20] = b"ix/compress-wrap/v1\0";
pub const STATEMENT_BYTES: usize = STATEMENT_DOMAIN.len() + 64;

/// Environment variable selecting a directory for disk-backed LDE spilling
/// (`multi-stark`'s `with_disk_spill`) across wide `Wrapper` and outer STARK
/// shrinker hops. Set to `"0"` / `"off"` / `"none"` to disable spilling.
pub const SPILL_DIR_ENV: &str = "IX_SHRINK_SPILL_DIR";

/// Parse an optional `IX_SHRINK_SPILL_DIR` value:
/// - `None` -> env var unset (caller chooses default).
/// - `Some(None)` -> explicitly disabled (`""`, `"0"`, `"off"`, `"none"`).
/// - `Some(Some(path))` -> explicit spill directory path.
pub fn parse_spill_dir_env(raw: Option<&str>) -> Option<Option<PathBuf>> {
  let value = raw?.trim();
  if value.is_empty()
    || value == "0"
    || value.eq_ignore_ascii_case("off")
    || value.eq_ignore_ascii_case("none")
  {
    Some(None)
  } else {
    Some(Some(PathBuf::from(value)))
  }
}

/// Read [`SPILL_DIR_ENV`] from the environment, creating the directory when a
/// spill path is configured.
pub fn spill_dir_from_env() -> Result<Option<Option<PathBuf>>, String> {
  let raw = match std::env::var(SPILL_DIR_ENV) {
    Ok(v) => Some(v),
    Err(std::env::VarError::NotPresent) => None,
    Err(err) => return Err(format!("{SPILL_DIR_ENV}: {err}")),
  };
  let parsed = parse_spill_dir_env(raw.as_deref());
  if let Some(Some(dir)) = &parsed {
    std::fs::create_dir_all(dir).map_err(|err| {
      format!("create spill directory {}: {err}", dir.display())
    })?;
  }
  Ok(parsed)
}

type Field = NativeField<Val>;
type Program = CheckedProgram<Field>;

/// Environment variable that permits the Aiur bytecode interpreter when no
/// native kernel executes the wrapper program.
pub const ALLOW_INTERPRETER_ENV: &str = "IX_ALLOW_INTERPRETER";

/// Whether [`ALLOW_INTERPRETER_ENV`] is set to `1`, `true` or `yes`
/// (case-insensitive).
pub fn interpreter_allowed() -> bool {
  std::env::var(ALLOW_INTERPRETER_ENV).is_ok_and(|value| {
    let value = value.trim();
    ["1", "true", "yes"].iter().any(|ok| value.eq_ignore_ascii_case(ok))
  })
}

/// Native executor callback tried during [`Wrapper::execute_with_hook`].
/// `Some(result)` is the execution result. `None` means no native kernel
/// matches the program: execution then fails unless [`interpreter_allowed`],
/// in which case the Aiur bytecode interpreter runs instead.
pub type ExecuteHook = fn(
  &CheckedProgram<NativeField<Val>>,
  &PreparedHints<'_, NativeField<Val>>,
  &str,
  Vec<Val>,
) -> Option<
  Result<aiur::Execution<NativeField<Val>>, aiur::ExecutionError>,
>;

/// Executes `entry` with `native_execute` when it returns a result. Otherwise
/// the Aiur bytecode interpreter runs if `allow_interpreter`, and execution
/// fails if not.
pub fn execute_entry(
  program: &Program,
  prepared: &PreparedHints<'_, Field>,
  entry: &str,
  args: Vec<Val>,
  native_execute: Option<ExecuteHook>,
  allow_interpreter: bool,
) -> Result<aiur::Execution<Field>, String> {
  let native = native_execute
    .and_then(|hook| hook(program, prepared, entry, args.clone()));
  match native {
    Some(result) => result,
    None if std::env::var("IX_FORMAL_NATIVE").as_deref() == Ok("1") => {
      return Err(format!(
        "IX_FORMAL_NATIVE=1: no generated kernel bound entry `{entry}`"
      ));
    },
    None if allow_interpreter => prepared.execute(entry, args),
    None => {
      return Err(format!(
        "no generated native kernel matches this program (entry `{entry}`); \
         set {ALLOW_INTERPRETER_ENV}=1 or pass --allow-interpreter to run the \
         Aiur bytecode interpreter"
      ));
    },
  }
  .map_err(|error| error.to_string())
}

/// An independently authorized root statement, before recursive claim encoding.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Statement {
  pub key_digest: [u8; 32],
  pub claims_digest: [u8; 32],
}

impl Statement {
  pub fn new(key_digest: [u8; 32], claims: &[Vec<Val>]) -> Self {
    Self {
      key_digest,
      claims_digest: *blake3::hash(&crate::claims_bytes(claims)).as_bytes(),
    }
  }

  /// The final statement's domain-separated digest preimage. Its two digests
  /// authenticate the original root key and every serialized root claim row.
  pub fn preimage(&self) -> [u8; STATEMENT_BYTES] {
    let mut bytes = [0; STATEMENT_BYTES];
    bytes[..STATEMENT_DOMAIN.len()].copy_from_slice(STATEMENT_DOMAIN);
    bytes[STATEMENT_DOMAIN.len()..STATEMENT_DOMAIN.len() + 32]
      .copy_from_slice(&self.key_digest);
    bytes[STATEMENT_DOMAIN.len() + 32..].copy_from_slice(&self.claims_digest);
    bytes
  }

  /// A fixed zero prefix and the packed statement digest. The fixed prefix
  /// keeps the outer compression verifier independent of the root's key.
  pub fn arguments(&self) -> [u64; 16] {
    let mut args = [0; 16];
    args[8..].copy_from_slice(&crate::digest_words(&self.preimage()));
    args
  }
}

/// Enforce `row_cap` (defaulting to [`MAX_BATCH_ROWS`] = `2^39` when `None`)
/// against `C6`-weighted logical trace rows `∑ 2^ld * weight(c)` across every
/// shard header of `proof`.
pub fn check_proof_row_cap(
  verifying_key: &VerifyingKey,
  proof: &BatchProof,
  row_cap: Option<u64>,
) -> Result<u128, String> {
  let cap = row_cap.unwrap_or(MAX_BATCH_ROWS);
  if cap == 0 || cap > MAX_BATCH_ROWS {
    return Err(format!(
      "S8-04 row_cap {cap} out of valid Goldilocks range 1..={MAX_BATCH_ROWS}"
    ));
  }
  if proof.preamble.headers.is_empty() {
    return Err("batch proof has no shard headers".into());
  }
  let weights = &verifying_key.admission().row_weights;
  let mut total: u128 = 0;
  for (shard_idx, header) in proof.preamble.headers.iter().enumerate() {
    if header.active.len() != weights.len() {
      return Err(format!(
        "shard {shard_idx}: active circuit count {} != key circuit count {}",
        header.active.len(),
        weights.len(),
      ));
    }
    let active_count = header.active.iter().filter(|&&on| on).count();
    if active_count != header.log_degrees.len() {
      return Err(format!(
        "shard {shard_idx}: active circuit count {active_count} != log_degrees count {}",
        header.log_degrees.len(),
      ));
    }
    let mut deg_idx = 0usize;
    for (circuit_idx, &on) in header.active.iter().enumerate() {
      if !on {
        continue;
      }
      let &log = header
        .log_degrees
        .get(deg_idx)
        .ok_or_else(|| format!("shard {shard_idx}: missing trace height"))?;
      deg_idx += 1;
      if u32::from(log) > 39 {
        return Err(format!(
          "shard {shard_idx}: circuit {circuit_idx}: trace log_degree {log} exceeds Goldilocks ceiling 39"
        ));
      }
      let weighted_rows = (1u128 << u32::from(log))
        .checked_mul(u128::from(weights[circuit_idx]))
        .ok_or_else(|| "shard trace row weight overflow".to_owned())?;
      total = total
        .checked_add(weighted_rows)
        .ok_or_else(|| "shard trace row sum overflow".to_owned())?;
    }
  }
  if total > u128::from(cap) {
    return Err(format!(
      "S8-04 row_cap refused: proof shard trace row sum {total} exceeds pinned row_cap {cap}"
    ));
  }
  Ok(total)
}

/// A natively verified proof whose key is checked against a caller-supplied pin.
/// The original claims remain available as the digest preimage of the wrapper
/// statement; they must not be confused with the original Ix claim bytes.
pub struct Input {
  statement: Statement,
  key: Vec<u8>,
  claims: Vec<Vec<Val>>,
  claims_bytes: Vec<u8>,
  proof: Vec<u8>,
  trace_rows: u128,
}

impl Input {
  pub fn new(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[Vec<Val>],
    proof: &[u8],
  ) -> Result<Self, String> {
    Self::new_with_shape_and_row_cap(
      key,
      expected_key_digest,
      expected_claims,
      proof,
      stark_key::security::ShapeLimits::BINARY,
      None,
    )
  }

  /// Like [`Self::new`], decoding `key` under an explicit FRI shape limit
  /// (e.g. 8-ary `max_log_arity <= 3, log_final_poly_len <= 8` for multi-hop
  /// outer recursion).
  pub fn new_with_shape(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[Vec<Val>],
    proof: &[u8],
    shape: stark_key::security::ShapeLimits,
  ) -> Result<Self, String> {
    Self::new_with_shape_and_row_cap(
      key,
      expected_key_digest,
      expected_claims,
      proof,
      shape,
      None,
    )
  }

  /// Like [`Self::new_with_shape`], enforcing an optional `S8-04` compiled-IxVM
  /// weighted trace row cap (`row_cap`, defaulting to `MAX_BATCH_ROWS = 2^39`)
  /// before accepting `proof`.
  pub fn new_with_shape_and_row_cap(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[Vec<Val>],
    proof: &[u8],
    shape: stark_key::security::ShapeLimits,
    row_cap: Option<u64>,
  ) -> Result<Self, String> {
    if blake3::hash(key).as_bytes() != &expected_key_digest {
      return Err(
        "compression wrapper root key differs from the trusted pin".into(),
      );
    }
    if expected_claims.is_empty() {
      return Err("compression wrapper needs an expected root claim".into());
    }
    let verifying_key = VerifyingKey::from_bytes_with_shape(key, shape)?;
    let decoded = aiur::trace::stark::decode_batch_proof(proof)
      .map_err(|error| error.to_string())?;
    if decoded.to_bytes().map_err(|error| error.to_string())? != proof {
      return Err("noncanonical or trailing root proof bytes".into());
    }
    let trace_rows = check_proof_row_cap(&verifying_key, &decoded, row_cap)?;
    verifying_key
      .verify(expected_claims, &decoded)
      .map_err(|error| format!("compression wrapper root proof: {error}"))?;
    Ok(Self {
      statement: Statement::new(expected_key_digest, expected_claims),
      key: key.to_vec(),
      claims: expected_claims.to_vec(),
      claims_bytes: crate::claims_bytes(expected_claims),
      proof: proof.to_vec(),
      trace_rows,
    })
  }

  pub fn from_bytes(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[u8],
    proof: &[u8],
  ) -> Result<Self, String> {
    Self::from_bytes_with_row_cap(
      key,
      expected_key_digest,
      expected_claims,
      proof,
      None,
    )
  }

  pub fn from_bytes_with_row_cap(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[u8],
    proof: &[u8],
    row_cap: Option<u64>,
  ) -> Result<Self, String> {
    Self::new_with_shape_and_row_cap(
      key,
      expected_key_digest,
      &decode_claims(expected_claims)?,
      proof,
      stark_key::security::ShapeLimits::BINARY,
      row_cap,
    )
  }

  pub fn from_bytes_with_shape(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[u8],
    proof: &[u8],
    shape: stark_key::security::ShapeLimits,
  ) -> Result<Self, String> {
    Self::from_bytes_with_shape_and_row_cap(
      key,
      expected_key_digest,
      expected_claims,
      proof,
      shape,
      None,
    )
  }

  pub fn from_bytes_with_shape_and_row_cap(
    key: &[u8],
    expected_key_digest: [u8; 32],
    expected_claims: &[u8],
    proof: &[u8],
    shape: stark_key::security::ShapeLimits,
    row_cap: Option<u64>,
  ) -> Result<Self, String> {
    Self::new_with_shape_and_row_cap(
      key,
      expected_key_digest,
      &decode_claims(expected_claims)?,
      proof,
      shape,
      row_cap,
    )
  }

  pub const fn statement(&self) -> &Statement {
    &self.statement
  }

  pub const fn trace_rows(&self) -> u128 {
    self.trace_rows
  }

  pub fn key_bytes(&self) -> &[u8] {
    &self.key
  }

  pub fn claims(&self) -> &[Vec<Val>] {
    &self.claims
  }

  pub fn claims_bytes(&self) -> &[u8] {
    &self.claims_bytes
  }

  pub fn proof_bytes(&self) -> &[u8] {
    &self.proof
  }

  pub fn invocation(&self) -> crate::Invocation {
    self.invocation_for(ENTRY)
  }

  pub fn invocation_for(&self, entry: &str) -> crate::Invocation {
    let mut invocation =
      crate::invocation(&self.key, &self.claims_bytes, &self.proof);
    invocation.entry = entry.into();
    invocation.args = self.statement.arguments().to_vec();
    invocation
  }
}

/// Decode the canonical little-endian list-of-claims format. Counts are bounded
/// by the remaining bytes before allocation, and every field word is canonical.
pub fn decode_claims(bytes: &[u8]) -> Result<Vec<Vec<Val>>, String> {
  let (words, rest) = bytes.as_chunks::<8>();
  if !rest.is_empty() || words.is_empty() {
    return Err("invalid root claims encoding".into());
  }
  let count = |word: [u8; 8]| {
    usize::try_from(u64::from_le_bytes(word))
      .map_err(|_error| "root claims length overflow".to_owned())
  };
  let rows = count(words[0])?;
  let mut words = &words[1..];
  if rows > words.len() {
    return Err("root claims count exceeds the input".into());
  }
  let mut claims = Vec::with_capacity(rows);
  for _ in 0..rows {
    let (length, rest) = words.split_first().ok_or("truncated root claims")?;
    let length = count(*length)?;
    if length > rest.len() {
      return Err("root claim length exceeds the input".into());
    }
    let (row, rest) = rest.split_at(length);
    let values = row
      .iter()
      .map(|bytes| {
        let word = u64::from_le_bytes(*bytes);
        if word >= Val::ORDER_U64 {
          Err("noncanonical root claim field word".to_owned())
        } else {
          Ok(Val::from_u64(word))
        }
      })
      .collect::<Result<_, _>>()?;
    claims.push(values);
    words = rest;
  }
  if !words.is_empty() {
    return Err("trailing root claims bytes".into());
  }
  Ok(claims)
}

/// A candidate normalized layout, bound to the generic verifier's compiled key.
/// Choosing a layout is a release/measurement operation, not part of proving
/// each input: all accepted inputs must fit the same independently chosen one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layout {
  pub key_blake3: String,
  pub log_heights: Vec<u8>,
  pub memory_circuits: Vec<(usize, usize)>,
  pub claim_len: usize,
  /// Where the wrapper's circuits come from: absent for the Rust lowering
  /// (with `MEMSEG`-closed ROM circuits), [`LEAN_LOWERING`] for the Lean
  /// exporter's tables (fixed-address ROM tables, no boundary messages).
  /// Absent, it is not serialized, so earlier layouts keep their digests.
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub lowering: Option<String>,
}

/// [`Layout::lowering`] of a wrapper whose circuits are `wide_export`'s
/// (singles, groups, every map in the compiler's shared layout, power-of-two
/// rows, one `romCircuit` per memory width at the layout's capacity).
pub const LEAN_LOWERING: &str = "lean-wide-v1";

impl Layout {
  /// Digest of the compact JSON encoding, used to pin a layout alongside the
  /// wrapper key in downstream stage policies.
  pub fn blake3(&self) -> Result<[u8; 32], String> {
    let bytes = serde_json::to_vec(self).map_err(|error| error.to_string())?;
    Ok(*blake3::hash(&bytes).as_bytes())
  }
}

pub const LAYOUT_CONFIG_FORMAT: &str = "ix-compress-wrap-layout-v1";

/// A versioned normalized layout for one wrapper artifact. Every root accepted
/// under this configuration is proven at exactly these capacities, so the
/// wrapper proof's geometry is independent of which root it wraps. `sizing`
/// records how the capacities were chosen and is not consulted when proving.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LayoutConfig {
  pub format: String,
  pub version: u32,
  pub grouping: String,
  pub artifact_blake3: String,
  pub layout: Layout,
  pub layout_blake3: String,
  pub sizing: serde_json::Value,
}

impl LayoutConfig {
  /// Check the package and layout pins before exporting circuits or building a key.
  pub fn check_pins(&self, artifact_digest: &[u8; 32]) -> Result<(), String> {
    if self.format != LAYOUT_CONFIG_FORMAT {
      return Err("unknown compression wrapper layout format".into());
    }
    let actual = blake3::Hash::from(*artifact_digest);
    if self.artifact_blake3 != actual.to_hex().as_str() {
      return Err(format!(
        "compression wrapper artifact BLAKE3 {actual} differs from the layout pin {}",
        self.artifact_blake3
      ));
    }
    if self.layout_blake3
      != blake3::Hash::from(self.layout.blake3()?).to_hex().as_str()
    {
      return Err("compression wrapper layout digest mismatch".into());
    }
    Ok(())
  }

  /// Check the pins and the built wrapper's key and geometry.
  pub fn check(&self, wrapper: &Wrapper) -> Result<(), String> {
    self.check_pins(wrapper.artifact_digest())?;
    wrapper.validate_layout(&self.layout)
  }
}

/// Unpadded per-circuit rows of one execution against a layout's capacities.
#[derive(Clone, Debug, Serialize)]
pub struct Admission {
  pub circuits: Vec<AdmittedCircuit>,
}

#[derive(Clone, Debug, Serialize)]
pub struct AdmittedCircuit {
  pub name: String,
  pub rows: usize,
  pub log_height: u8,
  pub fixed: bool,
}

/// The wrapper's circuits: the Rust lowering, or the Lean exporter's over a
/// Rust row generator.
enum Circuits {
  Rust(Box<Backend<'static, 'static, Field>>),
  Lean(Box<WideBackend<'static, 'static, Field>>),
}

/// The same call on either lowering.
macro_rules! circuits {
  ($circuits:expr, $backend:ident => $call:expr) => {
    match $circuits {
      Circuits::Rust($backend) => $call,
      Circuits::Lean($backend) => $call,
    }
  };
}

/// The trusted generic recursion artifact and its proving backend.
pub struct Wrapper {
  program: Arc<Program>,
  entry: String,
  advice_program: Option<RawProgram>,
  backend: Circuits,
  artifact_digest: [u8; 32],
  key: Vec<u8>,
  key_digest: [u8; 32],
  parameters: Parameters,
  cross_check: Option<CrossCheck>,
}

/// The Lean exporter `wide_export` and the directory caching its exports, by
/// exporter binary and input contents (`IX_WIDE_EXPORT`,
/// `IX_WIDE_EXPORT_CACHE`). Exports are layout-only, so a cached one is the
/// exporter's output for that input; a different export changes the key,
/// which the layout pins.
pub struct Exporter {
  pub binary: PathBuf,
  pub cache: PathBuf,
}

/// A source of `wide_export` exports: the artifact file the exporter input
/// names, and the export (layout JSON, fixed file) of an input.
pub trait WideExporter: Sync {
  /// The artifact's bytes at a path named by their digest.
  fn artifact(&self, bytes: &[u8], digest: &str) -> Result<PathBuf, String>;
  /// The layout and fixed file of `input`.
  fn export(
    &self,
    input: &serde_json::Value,
  ) -> Result<(Vec<u8>, Vec<u8>), String>;
}

impl WideExporter for Exporter {
  fn artifact(&self, bytes: &[u8], digest: &str) -> Result<PathBuf, String> {
    Self::artifact(self, bytes, digest)
  }

  fn export(
    &self,
    input: &serde_json::Value,
  ) -> Result<(Vec<u8>, Vec<u8>), String> {
    Self::export(self, input)
  }
}

const WIDE_COMPLETE_FORMAT: &str = "ix-wide-export-complete-v1";

static WIDE_STAGING_SEQ: std::sync::atomic::AtomicU64 =
  std::sync::atomic::AtomicU64::new(0);

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct WideCompleteMarker {
  format: String,
  key: String,
  binary_blake3: String,
  input_blake3: String,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  artifact_blake3: Option<String>,
  layout_blake3: String,
  fixed_blake3: String,
}

fn sync_path(path: &Path) -> Result<(), String> {
  let target = if path.as_os_str().is_empty() { Path::new(".") } else { path };
  std::fs::File::open(target)
    .and_then(|f| f.sync_all())
    .map_err(|e| format!("{}: {e}", target.display()))
}

fn write_synced_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
  use std::io::Write;
  let mut file = std::fs::OpenOptions::new()
    .write(true)
    .create_new(true)
    .open(path)
    .map_err(|e| format!("{}: {e}", path.display()))?;
  file.write_all(bytes).map_err(|e| format!("{}: {e}", path.display()))?;
  file.sync_all().map_err(|e| format!("{}: {e}", path.display()))
}

fn blake3_file(path: &Path) -> Result<String, String> {
  let mut file = std::fs::File::open(path)
    .map_err(|e| format!("{}: {e}", path.display()))?;
  let mut hasher = blake3::Hasher::new();
  std::io::copy(&mut file, &mut hasher)
    .map_err(|e| format!("{}: {e}", path.display()))?;
  Ok(hasher.finalize().to_hex().to_string())
}

fn check_wide_input_artifact(
  input: &[u8],
  base_dir: &Path,
) -> Result<Option<String>, String> {
  let Ok(value) = serde_json::from_slice::<serde_json::Value>(input) else {
    return Ok(None);
  };
  let Some(obj) = value.as_object() else {
    return Ok(None);
  };
  let artifact_path_str = obj.get("artifact").and_then(|v| v.as_str());
  let artifact_pin_str = obj.get("artifact_blake3").and_then(|v| v.as_str());
  match (artifact_path_str, artifact_pin_str) {
    (Some(_), None) => Err(
      "wide export input references an artifact without an artifact_blake3 pin"
        .into(),
    ),
    (_, Some(pin)) => {
      if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("invalid wide export artifact_blake3 pin: {pin}"));
      }
      let normalized = pin.to_ascii_lowercase();
      if let Some(rel) = artifact_path_str {
        let p = Path::new(rel);
        let resolved =
          if p.is_absolute() { p.to_path_buf() } else { base_dir.join(p) };
        let actual = blake3_file(&resolved)?;
        if actual != normalized {
          return Err(format!(
            "wide export artifact {} BLAKE3 {actual} differs from pinned {normalized}",
            resolved.display()
          ));
        }
      }
      Ok(Some(normalized))
    },
    (None, None) => Ok(None),
  }
}

impl Exporter {
  pub fn from_env() -> Result<Self, String> {
    let var = |name: &str| {
      std::env::var_os(name)
        .map(PathBuf::from)
        .ok_or_else(|| format!("set {name} for the Lean wrapper circuits"))
    };
    Ok(Self {
      binary: var("IX_WIDE_EXPORT")?,
      cache: var("IX_WIDE_EXPORT_CACHE")?,
    })
  }

  /// The artifact's bytes at a path named by their digest, for the exporter.
  fn artifact(&self, bytes: &[u8], digest: &str) -> Result<PathBuf, String> {
    if digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_hexdigit()) {
      return Err(format!(
        "wide export artifact digest must be 64 ASCII hex chars, got {digest:?}"
      ));
    }
    let actual = blake3::hash(bytes).to_hex().to_string();
    if actual != digest.to_ascii_lowercase() {
      return Err(format!(
        "wide export artifact bytes BLAKE3 {actual} differ from declared digest {digest}"
      ));
    }
    let directory = self.cache.join("artifacts");
    let path = directory.join(format!("{actual}.ixa"));
    if std::fs::read(&path).is_ok_and(|stored| stored == bytes) {
      return std::path::absolute(&path).map_err(|e| e.to_string());
    }
    std::fs::create_dir_all(&directory)
      .map_err(|e| format!("{}: {e}", directory.display()))?;
    let seq =
      WIDE_STAGING_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging =
      directory.join(format!(".{actual}.{}.{seq}", std::process::id()));
    let write_res = write_synced_new(&staging, bytes).and_then(|()| {
      std::fs::rename(&staging, &path)
        .map_err(|e| format!("{}: {e}", path.display()))
    });
    if let Err(err) = write_res {
      let _ = std::fs::remove_file(&staging);
      return Err(err);
    }
    sync_path(&directory)?;
    std::path::absolute(&path).map_err(|e| e.to_string())
  }

  /// Verify an existing cache entry's authenticated `complete` sentinel and
  /// return the verified `(layout.json, fixed.bin)` bytes. Refuses empty,
  /// malformed, mismatched, or tampered cache entries fail-closed.
  fn read_verified_entry(
    entry: &Path,
    key: &str,
    binary_blake3: &str,
    input_blake3: &str,
  ) -> Result<(Vec<u8>, Vec<u8>), String> {
    let read =
      |p: &Path| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()));
    let complete_path = entry.join("complete");
    let raw = read(&complete_path)?;
    if raw.is_empty() {
      return Err(format!(
        "{}: unauthenticated empty complete marker; refusing stale cache entry",
        complete_path.display()
      ));
    }
    let marker: WideCompleteMarker =
      serde_json::from_slice(&raw).map_err(|e| {
        format!(
          "{}: malformed complete marker ({e}); refusing cache entry",
          complete_path.display()
        )
      })?;
    if marker.format != WIDE_COMPLETE_FORMAT {
      return Err(format!(
        "{}: unsupported complete marker format {:?}",
        complete_path.display(),
        marker.format
      ));
    }
    if marker.key != key
      || marker.binary_blake3 != binary_blake3
      || marker.input_blake3 != input_blake3
    {
      return Err(format!(
        "{}: complete marker metadata differs from requested export",
        complete_path.display()
      ));
    }
    let stored_input = read(&entry.join("input.json"))?;
    let actual_input = blake3::hash(&stored_input).to_hex().to_string();
    if actual_input != marker.input_blake3 {
      return Err(format!(
        "{}: input.json BLAKE3 {actual_input} differs from complete marker {}",
        entry.display(),
        marker.input_blake3
      ));
    }
    let expected_artifact = check_wide_input_artifact(&stored_input, entry)?;
    if marker.artifact_blake3 != expected_artifact {
      return Err(format!(
        "{}: complete marker artifact_blake3 differs from input",
        complete_path.display()
      ));
    }
    let layout = read(&entry.join("layout.json"))?;
    let actual_layout = blake3::hash(&layout).to_hex().to_string();
    if actual_layout != marker.layout_blake3 {
      return Err(format!(
        "{}: layout.json BLAKE3 {actual_layout} differs from complete marker {}",
        entry.display(),
        marker.layout_blake3
      ));
    }
    let fixed = read(&entry.join("fixed.bin"))?;
    let actual_fixed = blake3::hash(&fixed).to_hex().to_string();
    if actual_fixed != marker.fixed_blake3 {
      return Err(format!(
        "{}: fixed.bin BLAKE3 {actual_fixed} differs from complete marker {}",
        entry.display(),
        marker.fixed_blake3
      ));
    }
    Ok((layout, fixed))
  }

  /// The layout and fixed file of `input`, exported once per exporter
  /// binary and input. Cache hits verify BLAKE3 digests of `input.json`,
  /// referenced `artifact_blake3`, `layout.json`, and `fixed.bin` recorded in
  /// the `complete` sentinel.
  pub fn export(
    &self,
    input: &serde_json::Value,
  ) -> Result<(Vec<u8>, Vec<u8>), String> {
    let read =
      |p: &Path| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display()));
    let input = serde_json::to_vec_pretty(input).map_err(|e| e.to_string())?;
    let binary_hash = blake3::hash(&read(&self.binary)?);
    let input_hash = blake3::hash(&input);
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ix/wide-export-cache/v1\0");
    hasher.update(binary_hash.as_bytes());
    hasher.update(input_hash.as_bytes());
    let key = hasher.finalize().to_hex().to_string();
    let binary_blake3 = binary_hash.to_hex().to_string();
    let input_blake3 = input_hash.to_hex().to_string();
    let entry = self.cache.join(&key);
    if entry.exists() {
      return Self::read_verified_entry(
        &entry,
        &key,
        &binary_blake3,
        &input_blake3,
      );
    }
    std::fs::create_dir_all(&self.cache)
      .map_err(|e| format!("{}: {e}", self.cache.display()))?;
    let seq =
      WIDE_STAGING_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = self.cache.join(format!(
      ".tmp-{}-{seq}-{}",
      std::process::id(),
      std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos())
    ));
    let io = |e: std::io::Error| format!("{}: {e}", staging.display());
    std::fs::create_dir(&staging).map_err(io)?;
    let staged_res = (|| -> Result<(Vec<u8>, Vec<u8>), String> {
      let input_path = staging.join("input.json");
      write_synced_new(&input_path, &input)?;
      let artifact_blake3 = check_wide_input_artifact(&input, &staging)?;
      let log_path = staging.join("export.log");
      let log = std::fs::File::create(&log_path).map_err(io)?;
      let status = std::process::Command::new(&self.binary)
        .arg(&input_path)
        .arg(staging.join("layout.json"))
        .arg(staging.join("fixed.bin"))
        .stderr(log)
        .status()
        .map_err(|e| format!("{}: {e}", self.binary.display()))?;
      if !status.success() {
        let stderr_snippet = std::fs::read(&log_path)
          .ok()
          .map(|b| {
            let take = b.len().min(1024);
            String::from_utf8_lossy(&b[..take]).trim().to_owned()
          })
          .filter(|s| !s.is_empty());
        return Err(match stderr_snippet {
          Some(msg) => {
            format!("{} failed ({status}): {msg}", self.binary.display())
          },
          None => format!("{} failed ({status})", self.binary.display()),
        });
      }
      let layout_path = staging.join("layout.json");
      let fixed_path = staging.join("fixed.bin");
      let layout = read(&layout_path)?;
      let fixed = read(&fixed_path)?;
      sync_path(&layout_path)?;
      sync_path(&fixed_path)?;
      let marker = WideCompleteMarker {
        format: WIDE_COMPLETE_FORMAT.to_owned(),
        key: key.clone(),
        binary_blake3: binary_blake3.clone(),
        input_blake3: input_blake3.clone(),
        artifact_blake3,
        layout_blake3: blake3::hash(&layout).to_hex().to_string(),
        fixed_blake3: blake3::hash(&fixed).to_hex().to_string(),
      };
      let marker_bytes =
        serde_json::to_vec_pretty(&marker).map_err(|e| e.to_string())?;
      write_synced_new(&staging.join("complete"), &marker_bytes)?;
      sync_path(&staging)?;
      Ok((layout, fixed))
    })();
    let (layout, fixed) = match staged_res {
      Ok(outputs) => outputs,
      Err(err) => {
        let _ = std::fs::remove_dir_all(&staging);
        return Err(err);
      },
    };
    if std::fs::rename(&staging, &entry).is_err() {
      // Another thread or process published this entry first; verify its sentinel too.
      let _ = std::fs::remove_dir_all(&staging);
      return Self::read_verified_entry(
        &entry,
        &key,
        &binary_blake3,
        &input_blake3,
      );
    }
    sync_path(&self.cache)?;
    Ok((layout, fixed))
  }
}

/// The exporter of a Rust-lowering layout, which exports nothing.
struct NoExporter;

impl WideExporter for NoExporter {
  fn artifact(&self, _: &[u8], _: &str) -> Result<PathBuf, String> {
    Err("this wrapper layout has no Lean circuits".into())
  }

  fn export(
    &self,
    _: &serde_json::Value,
  ) -> Result<(Vec<u8>, Vec<u8>), String> {
    Err("this wrapper layout has no Lean circuits".into())
  }
}

/// Whether to compare the Lean circuits with the Rust lowering on
/// construction (`IX_WRAP_RUST_CROSS_CHECK=1`).
fn cross_check_requested() -> Result<bool, String> {
  match std::env::var("IX_WRAP_RUST_CROSS_CHECK").as_deref() {
    Err(_) | Ok("" | "0") => Ok(false),
    Ok("1") => Ok(true),
    Ok(other) => {
      Err(format!("IX_WRAP_RUST_CROSS_CHECK must be 0 or 1, not {other:?}"))
    },
  }
}

/// Capacities of the Lean wrapper's tables (its ROM tables' fixed heights).
#[derive(Clone, Copy)]
pub enum Capacities<'a> {
  /// A Lean layout's heights, in its circuit order.
  Lean(&'a [u8]),
  /// A Rust-lowering layout's heights, translated by circuit.
  Rust(&'a [u8]),
}

/// An execution whose public arguments and originating wrapper are retained.
pub struct Executed<'a> {
  input: &'a Input,
  record: aiur::Execution<Field>,
  args: Vec<Val>,
  wrapper_key_digest: [u8; 32],
  wrapper_artifact_digest: [u8; 32],
}

impl Executed<'_> {
  pub const fn input(&self) -> &Input {
    self.input
  }

  pub const fn record(&self) -> &aiur::Execution<Field> {
    &self.record
  }
}

/// Raw wrapper material plus the original root statement's digest preimages.
/// The key is transport data; a consumer must independently authorize it.
pub struct Proven {
  pub key: Vec<u8>,
  pub claims: Vec<u8>,
  pub proof: Vec<u8>,
  pub root_key: Vec<u8>,
  pub root_claims: Vec<u8>,
  pub statement: [u8; STATEMENT_BYTES],
  pub layout: Layout,
}

impl Wrapper {
  /// Authenticate the compiler package and derived backend key against
  /// independently selected pins before accepting a wrapper proof.
  pub fn from_bytes(
    bytes: &[u8],
    artifact_pin: &[u8; 32],
    key_pin: &[u8; 32],
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::from_bytes_with_entry(
      bytes,
      artifact_pin,
      key_pin,
      parameters,
      device,
      ENTRY,
    )
  }

  /// [`Self::from_bytes`] selecting a custom entry point (e.g., `"Prog::main0"`
  /// for an `ixcc-aiur` compiled wrapper circuit).
  pub fn from_bytes_with_entry(
    bytes: &[u8],
    artifact_pin: &[u8; 32],
    key_pin: &[u8; 32],
    parameters: Parameters,
    device: Option<i32>,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    if blake3::hash(bytes).as_bytes() != artifact_pin {
      return Err(
        "compression wrapper artifact differs from the trusted pin".into(),
      );
    }
    let wrapper =
      Self::new_with_entry(Package::decode(bytes)?, parameters, device, entry)?;
    if wrapper.key_digest() != key_pin {
      return Err(
        "compression wrapper key differs from the trusted pin".into(),
      );
    }
    Ok(wrapper)
  }

  /// The wrapper for `layout`'s lowering ([`Self::new`] or [`Self::lean`]),
  /// checked against the layout.
  pub fn for_layout(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    layout: &Layout,
  ) -> Result<Self, String> {
    Self::for_layout_entry(package, parameters, device, layout, ENTRY)
  }

  /// [`Self::for_layout`] selecting a custom entry point.
  pub fn for_layout_entry(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    layout: &Layout,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    match layout.lowering.as_deref() {
      Some(LEAN_LOWERING) => Self::for_layout_with_entry(
        package,
        parameters,
        device,
        layout,
        &Exporter::from_env()?,
        entry,
      ),
      _ => Self::for_layout_with_entry(
        package,
        parameters,
        device,
        layout,
        &NoExporter,
        entry,
      ),
    }
  }

  /// [`Self::for_layout`] with the Lean circuits from `exporter`.
  pub fn for_layout_with(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    layout: &Layout,
    exporter: &dyn WideExporter,
  ) -> Result<Self, String> {
    Self::for_layout_with_entry(
      package, parameters, device, layout, exporter, ENTRY,
    )
  }

  /// [`Self::for_layout_with`] selecting a custom entry point (e.g.,
  /// `"Prog::main0"` or [`ENTRY`]).
  pub fn for_layout_with_entry(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    layout: &Layout,
    exporter: &dyn WideExporter,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    let entry = entry.into();
    let wrapper = match layout.lowering.as_deref() {
      None => Self::new_with_entry(package, parameters, device, entry)?,
      Some(LEAN_LOWERING) => Self::lean_with_entry(
        package,
        parameters,
        device,
        Capacities::Lean(&layout.log_heights),
        exporter,
        entry,
      )?,
      Some(other) => return Err(format!("unknown wrapper lowering {other:?}")),
    };
    wrapper.validate_layout(layout)?;
    Ok(wrapper)
  }

  /// [`Self::from_bytes`] for `layout`'s lowering ([`Self::for_layout`]).
  pub fn from_bytes_for_layout(
    bytes: &[u8],
    artifact_pin: &[u8; 32],
    key_pin: &[u8; 32],
    parameters: Parameters,
    device: Option<i32>,
    layout: &Layout,
  ) -> Result<Self, String> {
    Self::from_bytes_for_layout_with_entry(
      bytes,
      artifact_pin,
      key_pin,
      parameters,
      device,
      layout,
      ENTRY,
    )
  }

  /// [`Self::from_bytes_for_layout`] selecting a custom entry point.
  pub fn from_bytes_for_layout_with_entry(
    bytes: &[u8],
    artifact_pin: &[u8; 32],
    key_pin: &[u8; 32],
    parameters: Parameters,
    device: Option<i32>,
    layout: &Layout,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    if blake3::hash(bytes).as_bytes() != artifact_pin {
      return Err(
        "compression wrapper artifact differs from the trusted pin".into(),
      );
    }
    let wrapper = Self::for_layout_entry(
      Package::decode(bytes)?,
      parameters,
      device,
      layout,
      entry,
    )?;
    if wrapper.key_digest() != key_pin {
      return Err(
        "compression wrapper key differs from the trusted pin".into(),
      );
    }
    Ok(wrapper)
  }

  fn program(
    package: Package,
    entry: &str,
  ) -> Result<([u8; 32], Arc<Program>, Arc<TracePlan<'static, Field>>), String>
  {
    let artifact_digest = *blake3::hash(&package.encode()).as_bytes();
    let (program, trace) = package.traced()?;
    let mut program = program.check_field::<Val>()?;
    program.track_depth(&trace)?;
    program.entry(entry)?;
    let program = Arc::new(program);
    let plan = Arc::new(TracePlan::new(Arc::clone(&program), trace)?);
    Ok((artifact_digest, program, plan))
  }

  fn finish(
    program: Arc<Program>,
    entry: String,
    mut backend: Circuits,
    artifact_digest: [u8; 32],
    parameters: Parameters,
    cross_check: Option<CrossCheck>,
  ) -> Result<Self, String> {
    let (claim, key) = circuits!(&backend, b => (
      b.claim(&entry, &[Val::ZERO; 16], &[])?,
      b.verifying_key_bytes()?,
    ));
    if claim.len() != 18 {
      return Err("compression wrapper must expose an 18-word claim".into());
    }
    if let Some(env_spill) = spill_dir_from_env()? {
      match &mut backend {
        Circuits::Rust(b) => b.set_spill_dir(env_spill),
        Circuits::Lean(b) => b.set_spill_dir(env_spill),
      }
    }
    let key_digest = *blake3::hash(&key).as_bytes();
    Ok(Self {
      program,
      entry,
      advice_program: None,
      backend,
      artifact_digest,
      key,
      key_digest,
      parameters,
      cross_check,
    })
  }

  /// Enable or disable disk-backed LDE spilling on this wrapper's proving
  /// backend (`multi-stark` `with_disk_spill`). Creates `dir` when `Some`.
  /// Proofs produced with disk spilling are byte-identical to in-memory proofs.
  pub fn set_spill_dir(&mut self, dir: Option<PathBuf>) -> Result<(), String> {
    if let Some(path) = &dir {
      std::fs::create_dir_all(path).map_err(|err| {
        format!("create spill directory {}: {err}", path.display())
      })?;
    }
    match &mut self.backend {
      Circuits::Rust(b) => b.set_spill_dir(dir),
      Circuits::Lean(b) => b.set_spill_dir(dir),
    }
    Ok(())
  }

  /// Builder variant of [`Self::set_spill_dir`].
  pub fn with_spill_dir(
    mut self,
    dir: Option<PathBuf>,
  ) -> Result<Self, String> {
    self.set_spill_dir(dir)?;
    Ok(self)
  }

  /// Configured disk-spill directory for committed LDE matrices, if any.
  pub fn spill_dir(&self) -> Option<&Path> {
    match &self.backend {
      Circuits::Rust(b) => b.spill_dir(),
      Circuits::Lean(b) => b.spill_dir(),
    }
  }

  /// Attach an unmodified pre-guess `ixcc` advice package (written by
  /// `ixcc-aiur --advice-out`) so `"ixcc.guess.*"` channels in a compiled
  /// wrapper circuit are answered automatically during [`Self::execute`].
  /// Validates the advice program and its guess-channel bindings immediately.
  pub fn with_advice(mut self, advice: Package) -> Result<Self, String> {
    let raw = advice.program;
    let checked = raw.clone().check_field::<Val>()?;
    let mut probe = HintChannels::new();
    aiur::library::ixcc::register_advice_program(
      &mut probe,
      &self.program,
      checked,
    )?;
    self.advice_program = Some(raw);
    Ok(self)
  }

  /// Decode an `ixcc` advice artifact (`IXAIURP\0` or `IXAIURX\0`) and attach
  /// it via [`Self::with_advice`].
  pub fn with_advice_bytes(self, bytes: &[u8]) -> Result<Self, String> {
    let package = if bytes.starts_with(PACKAGE_MAGIC) {
      Package::decode(bytes)?
    } else if bytes.starts_with(EXECUTION_MAGIC) {
      ExecutionPackage::decode(bytes)?.package
    } else {
      return Err(
        "unrecognized advice artifact magic (expected IXAIURP\\0 or IXAIURX\\0)"
          .into(),
      );
    };
    self.with_advice(package)
  }

  /// The Rust lowering of the circuits (layouts without
  /// [`Layout::lowering`]). `package` must be trusted compiler output for
  /// the generic recursive verifier. This constructor checks structure, not
  /// the program's meaning.
  pub fn new(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::new_with_entry(package, parameters, device, ENTRY)
  }

  /// [`Self::new`] selecting a custom entry point (e.g., `"Prog::main0"`).
  pub fn new_with_entry(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    let entry = entry.into();
    let (artifact_digest, program, plan) = Self::program(package, &entry)?;
    let backend =
      Backend::for_one_shard_batch_on_device(plan, parameters, device)?;
    Self::finish(
      program,
      entry,
      Circuits::Rust(Box::new(backend)),
      artifact_digest,
      parameters,
      None,
    )
  }

  /// Build a `CompressWrap` wrapper under explicit multi-arity FRI parameters
  /// (e.g. an intermediate multi-arity hop of a multi-hop `LeanTiling2V1`
  /// pipeline using 8-ary FRI `lb=4, mla=3, lfp=8`), enforcing
  /// `stark_key::security::check_with_shape_pinned` (admitting `balanced` and
  /// `ultraZk`, rejecting `compact400KBFast`) and using
  /// [`LookupGroupPolicy::FriAware`] to minimize opened stage-2 columns.
  pub fn new_with_fri(
    package: Package,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
    device: Option<i32>,
  ) -> Result<Self, String> {
    Self::new_with_fri_and_entry(package, commitment, fri, shape, device, ENTRY)
  }

  /// [`Self::new_with_fri`] selecting a custom entry point.
  pub fn new_with_fri_and_entry(
    package: Package,
    commitment: CommitmentParameters,
    fri: FriParameters,
    shape: stark_key::security::ShapeLimits,
    device: Option<i32>,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    stark_key::security::check_with_shape_pinned(&commitment, &fri, shape)?;
    let entry = entry.into();
    let (artifact_digest, program, plan) = Self::program(package, &entry)?;
    let backend = Backend::new_pinned_on_device_with_fri_and_policy(
      plan,
      commitment,
      fri,
      shape,
      device,
      LookupGroupPolicy::FriAware,
    )?;
    let parameters = Parameters {
      log_blowup: commitment.log_blowup,
      num_queries: fri.num_queries,
      commit_proof_of_work_bits: fri.commit_proof_of_work_bits,
      query_proof_of_work_bits: fri.query_proof_of_work_bits,
    };
    Self::finish(
      program,
      entry,
      Circuits::Rust(Box::new(backend)),
      artifact_digest,
      parameters,
      None,
    )
  }

  /// The circuits of the Lean exporter ([`LEAN_LOWERING`], through
  /// [`Exporter::from_env`]), with ROM tables at `capacities`. The Rust
  /// lowering only generates rows; with `IX_WRAP_RUST_CROSS_CHECK=1` the
  /// exported circuits are also compared with it.
  pub fn lean(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    capacities: Capacities<'_>,
  ) -> Result<Self, String> {
    Self::lean_entry(package, parameters, device, capacities, ENTRY)
  }

  /// [`Self::lean`] selecting a custom entry point.
  pub fn lean_entry(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    capacities: Capacities<'_>,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    Self::lean_with_entry(
      package,
      parameters,
      device,
      capacities,
      &Exporter::from_env()?,
      entry,
    )
  }

  /// [`Self::lean`] with the circuits from `exporter`.
  pub fn lean_with(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    capacities: Capacities<'_>,
    exporter: &dyn WideExporter,
  ) -> Result<Self, String> {
    Self::lean_with_entry(
      package, parameters, device, capacities, exporter, ENTRY,
    )
  }

  /// [`Self::lean_with`] selecting a custom entry point.
  pub fn lean_with_entry(
    package: Package,
    parameters: Parameters,
    device: Option<i32>,
    capacities: Capacities<'_>,
    exporter: &dyn WideExporter,
    entry: impl Into<String>,
  ) -> Result<Self, String> {
    let entry = entry.into();
    let bytes = package.encode();
    let (artifact_digest, program, plan) = Self::program(package, &entry)?;
    let rows = Backend::for_batch_on_device_with_rom_layout(
      plan,
      parameters,
      RomLayout::Scalar,
      device,
    )?;
    let order = rows.wide_order()?;
    let heights: Vec<u8> = match capacities {
      Capacities::Lean(heights) => heights.to_vec(),
      Capacities::Rust(heights) => {
        if heights.len() != order.len() {
          return Err("the Rust layout has another circuit count".into());
        }
        // Rust-lowering layouts pack ROM entries across `rom_lanes(width)`
        // lanes per row, whereas Lean's `romCircuit` stores one entry per row.
        let rom_extra: std::collections::HashMap<usize, u8> = rows
          .memory_circuits()
          .into_iter()
          .map(|(width, ci)| {
            let extra = u8::try_from(rom_lanes(width).ilog2())
              .expect("ROM lane log2 fits in u8");
            (ci, extra)
          })
          .collect();
        order
          .iter()
          .map(|&ci| {
            let extra = rom_extra.get(&ci).copied().unwrap_or(0);
            heights[ci]
              .checked_add(extra)
              .ok_or_else(|| "ROM capacity overflow".to_string())
          })
          .collect::<Result<Vec<_>, _>>()?
      },
    };
    let capacities = heights
      .iter()
      .map(|&log| 1usize.checked_shl(u32::from(log)).filter(|_| log <= 26))
      .collect::<Option<Vec<_>>>()
      .ok_or("wrapper capacity above 2^26")?;
    let digest = blake3::Hash::from(artifact_digest).to_hex();
    let artifact = exporter.artifact(&bytes, digest.as_str())?;
    let input =
      rows.wide_input(&artifact, digest.as_str(), &entry, &capacities)?;
    let (layout, fixed) = exporter.export(&input)?;
    let wide = WideBackend::new(rows, Export::parse(&layout, &fixed)?)?;
    wide.check_request(&wide.claim(&entry, &[Val::ZERO; 16], &[])?)?;
    let cross_check =
      if cross_check_requested()? { Some(wide.cross_check(4)?) } else { None };
    Self::finish(
      program,
      entry,
      Circuits::Lean(Box::new(wide)),
      artifact_digest,
      parameters,
      cross_check,
    )
  }

  /// Entrypoint name invoked by this wrapper (default [`ENTRY`]).
  pub fn entry(&self) -> &str {
    &self.entry
  }

  /// Whether an `ixcc` advice package is attached for Tier-2 `"ixcc.guess.*"`
  /// host advice channels.
  pub const fn has_advice(&self) -> bool {
    self.advice_program.is_some()
  }

  /// The comparison with the Rust lowering, when [`Self::lean`] ran one.
  pub const fn cross_check(&self) -> Option<&CrossCheck> {
    self.cross_check.as_ref()
  }

  /// [`Layout::lowering`] of this wrapper's layouts.
  pub const fn lowering(&self) -> Option<&'static str> {
    match self.backend {
      Circuits::Rust(_) => None,
      Circuits::Lean(_) => Some(LEAN_LOWERING),
    }
  }

  pub fn key_bytes(&self) -> &[u8] {
    &self.key
  }

  pub const fn key_digest(&self) -> &[u8; 32] {
    &self.key_digest
  }

  pub const fn artifact_digest(&self) -> &[u8; 32] {
    &self.artifact_digest
  }

  pub const fn parameters(&self) -> Parameters {
    self.parameters
  }

  pub fn claim_for(&self, statement: &Statement) -> Result<Vec<Val>, String> {
    let args = self.program.field().decode(&statement.arguments())?;
    circuits!(&self.backend, b => b.claim(&self.entry, &args, &[]))
  }

  fn prepare_hints<'a>(
    &'a self,
    advice: &Advice<Field>,
  ) -> Result<PreparedHints<'a, Field>, String> {
    let field = self.program.field();
    let mut channels = HintChannels::new();
    aiur::library::u32::register(&mut channels, field)?;
    aiur::library::u64::register(&mut channels, field)?;
    aiur::library::ixcc::register(&mut channels, field)?;
    channels.insert_fixed::<1, 1>(
      "goldilocks.inverse",
      Type::Field,
      Type::Field,
      move |[x]| Ok([field.inverse(x).unwrap_or_else(|| field.zero())]),
    )?;
    advice.register_read::<1>("stark.io.read1", false, &mut channels)?;
    advice.register_read::<8>("stark.io.read8", false, &mut channels)?;
    advice.register_read::<64>("stark.io.read64", false, &mut channels)?;
    if let Some(adv_raw) = &self.advice_program {
      let checked_adv = adv_raw.clone().check_field::<Val>()?;
      aiur::library::ixcc::register_advice_program(
        &mut channels,
        &self.program,
        checked_adv,
      )?;
    }
    let mut data = advice.metadata(
      "stark.io.info",
      &Type::Tuple { items: vec![Type::Field; 2] },
      None,
      |_, key| key.len() == 1,
      false,
    )?;
    data.extend(advice.metadata(
      "stark.io.address",
      &Type::Tuple {
        items: vec![Type::Field, Type::Tuple { items: vec![Type::Field; 32] }],
      },
      None,
      |_, key| key.len() == 32,
      false,
    )?);
    data.extend(advice.metadata(
      "stark.io.digest",
      &Type::Tuple { items: vec![Type::Field; 8] },
      Some(4),
      |channel, key| channel == 4 && key.len() == 8,
      false,
    )?);
    let prepared = self.program.prepare_hint_channels(&data, &channels)?;
    let mut maps = MapOverrides::new();
    aiur::library::u8::register_maps(&self.program, &mut maps)?;
    prepared.with_map_overrides(&maps)
  }

  /// Executes without a native hook, so this fails unless
  /// [`interpreter_allowed`]. See [`Self::execute_with_hook`].
  pub fn execute<'a>(&self, input: &'a Input) -> Result<Executed<'a>, String> {
    self.execute_with_hook(input, None)
  }

  /// Executes with the Aiur bytecode interpreter regardless of
  /// [`ALLOW_INTERPRETER_ENV`].
  pub fn execute_interpreted<'a>(
    &self,
    input: &'a Input,
  ) -> Result<Executed<'a>, String> {
    self.execute_inner(input, None, true)
  }

  /// Executes with `native_execute` when it returns a result. Otherwise the
  /// Aiur bytecode interpreter runs only if [`interpreter_allowed`]; without
  /// that opt-in this returns an error.
  pub fn execute_with_hook<'a>(
    &self,
    input: &'a Input,
    native_execute: Option<ExecuteHook>,
  ) -> Result<Executed<'a>, String> {
    self.execute_allowing(input, native_execute, false)
  }

  /// Like [`Self::execute_with_hook`], with `allow_interpreter` as an explicit
  /// interpreter opt-in alongside [`ALLOW_INTERPRETER_ENV`].
  pub fn execute_allowing<'a>(
    &self,
    input: &'a Input,
    native_execute: Option<ExecuteHook>,
    allow_interpreter: bool,
  ) -> Result<Executed<'a>, String> {
    self.execute_inner(
      input,
      native_execute,
      allow_interpreter || interpreter_allowed(),
    )
  }

  fn execute_inner<'a>(
    &self,
    input: &'a Input,
    native_execute: Option<ExecuteHook>,
    allow_interpreter: bool,
  ) -> Result<Executed<'a>, String> {
    let args = self.program.field().decode(&input.statement.arguments())?;
    let advice = crate::advice(
      self.program.field(),
      &input.key,
      &input.claims_bytes,
      &input.proof,
    )?;
    let prepared = self.prepare_hints(&advice)?;
    let record = execute_entry(
      &self.program,
      &prepared,
      &self.entry,
      args.clone(),
      native_execute,
      allow_interpreter,
    )
    .map_err(|error| format!("compression wrapper execution: {error}"))?;
    if !record.output.is_empty() {
      return Err("compression wrapper returned a non-unit value".into());
    }
    Ok(Executed {
      input,
      record,
      args,
      wrapper_key_digest: self.key_digest,
      wrapper_artifact_digest: self.artifact_digest,
    })
  }

  pub fn statistics(
    &self,
    execution: &Executed<'_>,
  ) -> Result<aiur::trace::stark::ExecutionStatistics, String> {
    self.check_execution(execution)?;
    Ok(circuits!(&self.backend, b => b.execution_statistics(&execution.record)))
  }

  pub fn plan_layout(
    &self,
    execution: &Executed<'_>,
    headroom: u8,
  ) -> Result<Layout, String> {
    self.check_execution(execution)?;
    let rows =
      circuits!(&self.backend, b => b.execution_rows(&execution.record));
    Ok(Layout {
      key_blake3: blake3::Hash::from(self.key_digest).to_hex().to_string(),
      log_heights: circuits!(&self.backend, b => b.normalized_log_heights(&rows, headroom))?,
      memory_circuits: self.memory_circuits(),
      claim_len: 18,
      lowering: self.lowering().map(str::to_owned),
    })
  }

  /// Capacities covering both this execution and a per-circuit row bound
  /// (in canonical circuit order) that the caller derives from what can vary
  /// between admissible roots. Fixed tables keep their preprocessed height.
  pub fn plan_capacities(
    &self,
    execution: &Executed<'_>,
    row_bounds: &[usize],
  ) -> Result<Layout, String> {
    let mut layout = self.plan_layout(execution, 0)?;
    if row_bounds.len() != layout.log_heights.len() {
      return Err(format!(
        "expected {} circuit row bounds, got {}",
        layout.log_heights.len(),
        row_bounds.len()
      ));
    }
    for ((height, &bound), circuit) in layout
      .log_heights
      .iter_mut()
      .zip(row_bounds)
      .zip(self.circuit_statistics())
    {
      if circuit.preprocessed_height != 0 {
        continue;
      }
      while bound > 1usize << *height {
        *height += 1;
      }
    }
    self.validate_layout(&layout)?;
    Ok(layout)
  }

  /// Run before proving: reject an execution that does not fit the layout,
  /// and report each circuit's rows against its capacity.
  pub fn admit(
    &self,
    execution: &Executed<'_>,
    layout: &Layout,
  ) -> Result<Admission, String> {
    self.check_execution(execution)?;
    self.validate_layout(layout)?;
    let rows =
      circuits!(&self.backend, b => b.execution_rows(&execution.record));
    let statistics = self.circuit_statistics();
    let mut circuits = Vec::with_capacity(rows.len());
    for ((rows, &log_height), circuit) in
      rows.into_iter().zip(&layout.log_heights).zip(statistics)
    {
      if rows > 1usize << log_height {
        return Err(format!(
          "root exceeds the compression wrapper layout: {} needs {rows} rows, capacity 2^{log_height}",
          circuit.name
        ));
      }
      circuits.push(AdmittedCircuit {
        name: circuit.name,
        rows,
        log_height,
        fixed: circuit.preprocessed_height != 0,
      });
    }
    Ok(Admission { circuits })
  }

  /// Prove one all-active shard at an explicitly supplied layout. No layout
  /// resizing occurs here; executions exceeding its bounds are rejected.
  pub fn prove_normalized(
    &self,
    execution: Executed<'_>,
    layout: &Layout,
  ) -> Result<Proven, String> {
    self.check_execution(&execution)?;
    self.validate_layout(layout)?;
    let (claim, proof) = circuits!(&self.backend, b => b.prove_normalized(
      &self.entry,
      &execution.args,
      &[],
      execution.record,
      &layout.log_heights,
    ))?;
    check_normalized_shape_with(&proof, layout, self.segmented_memory())?;
    Ok(Proven {
      key: self.key.clone(),
      claims: crate::claims_bytes(&[claim]),
      proof: proof.to_bytes().map_err(|error| error.to_string())?,
      root_key: execution.input.key.clone(),
      root_claims: execution.input.claims_bytes.clone(),
      statement: execution.input.statement.preimage(),
      layout: layout.clone(),
    })
  }

  /// `(payload_width, circuit_index)` of every ROM circuit, by width.
  pub fn memory_circuits(&self) -> Vec<(usize, usize)> {
    circuits!(&self.backend, b => b.memory_circuits())
  }

  /// Every circuit's shape, in layout order.
  pub fn circuit_statistics(
    &self,
  ) -> Vec<aiur::trace::stark::CircuitStatistics> {
    circuits!(&self.backend, b => b.statistics())
  }

  pub fn validate_layout(&self, layout: &Layout) -> Result<(), String> {
    if layout.key_blake3
      != blake3::Hash::from(self.key_digest).to_hex().as_str()
      || layout.lowering.as_deref() != self.lowering()
      || layout.memory_circuits != self.memory_circuits()
      || layout.claim_len != 18
    {
      return Err("compression wrapper layout differs from its backend".into());
    }
    let statistics = self.circuit_statistics();
    if statistics.len() != layout.log_heights.len()
      || statistics.iter().zip(&layout.log_heights).any(|(circuit, &height)| {
        !(1..=26).contains(&height)
          || (circuit.preprocessed_height != 0
            && circuit.preprocessed_height != 1usize << height)
      })
    {
      return Err(
        "compression wrapper layout has invalid circuit heights".into(),
      );
    }
    Ok(())
  }

  /// Verify against root digests obtained independently of the wrapper proof.
  pub fn verify(
    &self,
    expected: &Statement,
    proof_bytes: &[u8],
  ) -> Result<(), String> {
    let proof = decode_proof(proof_bytes)?;
    let args = self.program.field().decode(&expected.arguments())?;
    circuits!(&self.backend, b => b.verify_batch(&self.entry, &args, &[], &proof))
  }

  /// Verify the independently expected statement and the exact geometry used
  /// by a fixed outer verifier, before constructing that verifier's circuit.
  pub fn verify_normalized(
    &self,
    expected: &Statement,
    proof_bytes: &[u8],
    layout: &Layout,
  ) -> Result<(), String> {
    self.validate_layout(layout)?;
    let proof = decode_proof(proof_bytes)?;
    check_normalized_shape_with(&proof, layout, self.segmented_memory())?;
    let args = self.program.field().decode(&expected.arguments())?;
    circuits!(&self.backend, b => b.verify_batch(&self.entry, &args, &[], &proof))
  }

  fn segmented_memory(&self) -> bool {
    match &self.backend {
      Circuits::Rust(b) => b.segmented_memory(),
      Circuits::Lean(_) => false,
    }
  }

  fn check_execution(&self, execution: &Executed<'_>) -> Result<(), String> {
    if execution.wrapper_artifact_digest != self.artifact_digest {
      return Err("compression execution belongs to another artifact".into());
    }
    if execution.wrapper_key_digest != self.key_digest {
      return Err("compression execution belongs to another wrapper".into());
    }
    Ok(())
  }
}

fn decode_proof(bytes: &[u8]) -> Result<BatchProof, String> {
  let proof = aiur::trace::stark::decode_batch_proof(bytes)
    .map_err(|error| error.to_string())?;
  if proof.to_bytes().map_err(|error| error.to_string())? != bytes {
    return Err("noncanonical or trailing wrapper proof bytes".into());
  }
  Ok(proof)
}

#[cfg(test)]
fn check_normalized_shape(
  proof: &BatchProof,
  layout: &Layout,
) -> Result<(), String> {
  check_normalized_shape_with(proof, layout, layout.lowering.is_none())
}

fn check_normalized_shape_with(
  proof: &BatchProof,
  layout: &Layout,
  segmented_memory: bool,
) -> Result<(), String> {
  let [header] = proof.preamble.headers.as_slice() else {
    return Err(
      "normalized compression wrapper must have exactly one header".into(),
    );
  };
  if proof.proofs.len() != 1
    || header.active.len() != layout.log_heights.len()
    || header.active.iter().any(|&active| !active)
    || header.log_degrees != layout.log_heights
  {
    return Err(
      "compression wrapper proof geometry differs from its layout".into(),
    );
  }
  let messages = if segmented_memory {
    2 * layout.memory_circuits.len()
  } else {
    0
  };
  if proof.preamble.messages.len() != messages {
    return Err(
      "compression wrapper proof has another number of boundary messages"
        .into(),
    );
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::{
    batch::ShardInput,
    expr::Expr,
    lookup::Lookup,
    p3_matrix::dense::RowMajorMatrix,
    system::{CircuitInputs, System, SystemWitness},
    types::GoldilocksBlake3V6Config,
  };
  use std::sync::OnceLock;

  struct Fixture {
    key: Vec<u8>,
    claims: Vec<Vec<Val>>,
    proof: Vec<u8>,
  }

  fn fixture() -> &'static Fixture {
    static FIXTURE: OnceLock<Fixture> = OnceLock::new();
    FIXTURE.get_or_init(|| {
      let parameters = Parameters::default();
      let cp = parameters.commitment();
      let fp = parameters.fri();
      let one = Expr::constant(Val::ONE);
      let mut message = vec![one.clone(), Expr::constant(Val::ZERO)];
      message.extend((0..16).map(Expr::main));
      let inputs = vec![CircuitInputs {
        main_width: 16,
        constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
        lookups: vec![Lookup::pull(one, message)],
        ..Default::default()
      }];
      let (system, pk) = System::new(
        GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
        inputs,
      );
      let mut words = (0..16).map(Val::from_u64).collect::<Vec<_>>();
      words[0] = Val::from_u64(3);
      words[1] = Val::from_u64(9);
      let mut claim = vec![Val::ONE, Val::ZERO];
      claim.extend_from_slice(&words);
      let claims = vec![claim];
      let witness = SystemWitness::from_stage_1(
        vec![RowMajorMatrix::new(words, 16)],
        &system,
      );
      let proof = system.prove_batch(
        &pk,
        vec![ShardInput { claims: claims.clone(), witness }],
        vec![],
      );
      Fixture {
        key: stark_key::to_bytes(&system, cp, fp),
        claims,
        proof: proof.to_bytes().unwrap(),
      }
    })
  }

  #[test]
  fn verified_input_preserves_the_original_statement_and_fixed_prefix() {
    let f = fixture();
    let pin = *blake3::hash(&f.key).as_bytes();
    let input = Input::new(&f.key, pin, &f.claims, &f.proof).unwrap();
    assert_eq!(input.key_bytes(), f.key);
    assert_eq!(input.claims(), f.claims);
    assert_eq!(input.proof_bytes(), f.proof);
    let bytes = input.statement().preimage();
    assert_eq!(&bytes[..20], STATEMENT_DOMAIN);
    assert_eq!(&bytes[20..52], &pin);
    assert_eq!(&bytes[52..], blake3::hash(input.claims_bytes()).as_bytes());
    let invocation = input.invocation();
    assert_eq!(invocation.entry, ENTRY);
    assert_eq!(&invocation.args[..8], &[0; 8]);
    assert_eq!(&invocation.args[8..], crate::digest_words(&bytes));
    assert_eq!(
      invocation.streams,
      crate::invocation(&f.key, input.claims_bytes(), &f.proof).streams
    );
  }

  #[test]
  fn input_rejects_another_trusted_key_or_expected_root_claim() {
    let f = fixture();
    let pin = *blake3::hash(&f.key).as_bytes();
    let mut wrong_pin = pin;
    wrong_pin[0] ^= 1;
    assert!(Input::new(&f.key, wrong_pin, &f.claims, &f.proof).is_err());
    for index in [0, 1, 2, 10, 17] {
      let mut wrong = f.claims.clone();
      wrong[0][index] += Val::ONE;
      assert!(Input::new(&f.key, pin, &wrong, &f.proof).is_err());
    }
    let mut extra = f.claims.clone();
    extra.push(extra[0].clone());
    assert!(Input::new(&f.key, pin, &extra, &f.proof).is_err());
    assert!(Input::new(&f.key, pin, &[], &f.proof).is_err());
  }

  #[test]
  fn input_rejects_changed_openings_and_trailing_proof_bytes() {
    let f = fixture();
    let pin = *blake3::hash(&f.key).as_bytes();
    let mut proof = BatchProof::from_bytes(&f.proof).unwrap();
    proof.proofs[0].stage_1_opened_values[0][0][0] +=
      multi_stark::types::ExtVal3::ONE;
    assert!(
      Input::new(&f.key, pin, &f.claims, &proof.to_bytes().unwrap()).is_err()
    );
    let mut trailing = f.proof.clone();
    trailing.push(0);
    assert!(Input::new(&f.key, pin, &f.claims, &trailing).is_err());
  }

  #[test]
  fn statement_binds_every_original_claim_word_and_the_key() {
    let claims = vec![(0..18).map(Val::from_u64).collect::<Vec<_>>()];
    let statement = Statement::new([7; 32], &claims);
    let changed_key = Statement::new([8; 32], &claims);
    assert_eq!(&statement.arguments()[..8], &changed_key.arguments()[..8]);
    assert_ne!(statement.arguments(), changed_key.arguments());
    for index in 0..claims[0].len() {
      let mut changed = claims.clone();
      changed[0][index] += Val::ONE;
      assert_ne!(
        statement.arguments(),
        Statement::new([7; 32], &changed).arguments()
      );
    }
  }

  #[test]
  fn claims_decoding_rejects_noncanonical_counts_words_and_suffixes() {
    let claims = vec![vec![Val::ZERO, Val::ONE], vec![]];
    let encoded = crate::claims_bytes(&claims);
    assert_eq!(decode_claims(&encoded).unwrap(), claims);
    for end in 0..encoded.len() {
      assert!(decode_claims(&encoded[..end]).is_err());
    }
    let mut too_many = encoded.clone();
    too_many[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(decode_claims(&too_many).is_err());
    let mut too_long = encoded.clone();
    too_long[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(decode_claims(&too_long).is_err());
    let mut noncanonical = encoded.clone();
    noncanonical[16..24].copy_from_slice(&Val::ORDER_U64.to_le_bytes());
    assert!(decode_claims(&noncanonical).is_err());
    let mut trailing = encoded;
    trailing.extend_from_slice(&0u64.to_le_bytes());
    assert!(decode_claims(&trailing).is_err());
  }

  #[test]
  fn normalized_geometry_rejects_other_heights_inactive_circuits_and_batches() {
    let f = fixture();
    let proof = BatchProof::from_bytes(&f.proof).unwrap();
    let layout = Layout {
      key_blake3: blake3::hash(&f.key).to_hex().to_string(),
      log_heights: proof.preamble.headers[0].log_degrees.clone(),
      memory_circuits: vec![],
      claim_len: 18,
      lowering: None,
    };
    check_normalized_shape(&proof, &layout).unwrap();
    let mut wrong = layout.clone();
    wrong.log_heights[0] += 1;
    assert!(check_normalized_shape(&proof, &wrong).is_err());
    let mut inactive = proof.clone();
    inactive.preamble.headers[0].active[0] = false;
    assert!(check_normalized_shape(&inactive, &layout).is_err());
    let mut extra_header = proof.clone();
    extra_header
      .preamble
      .headers
      .push(extra_header.preamble.headers[0].clone());
    assert!(check_normalized_shape(&extra_header, &layout).is_err());
    let mut extra_proof = proof.clone();
    extra_proof.proofs.push(extra_proof.proofs[0].clone());
    assert!(check_normalized_shape(&extra_proof, &layout).is_err());
  }

  #[test]
  fn layout_config_round_trips_and_its_digest_binds_every_height() {
    let layout = Layout {
      key_blake3: "00".repeat(32),
      log_heights: vec![1, 19, 21, 8],
      memory_circuits: vec![(3, 3)],
      claim_len: 18,
      lowering: None,
    };
    let digest = layout.blake3().unwrap();
    for index in 0..layout.log_heights.len() {
      let mut other = layout.clone();
      other.log_heights[index] += 1;
      assert_ne!(other.blake3().unwrap(), digest);
    }
    let config = LayoutConfig {
      format: LAYOUT_CONFIG_FORMAT.into(),
      version: 1,
      grouping: "t65536".into(),
      artifact_blake3: "11".repeat(32),
      layout_blake3: blake3::Hash::from(digest).to_hex().to_string(),
      layout,
      sizing: serde_json::json!({"rule": "test"}),
    };
    let bytes = serde_json::to_vec(&config).unwrap();
    assert_eq!(serde_json::from_slice::<LayoutConfig>(&bytes).unwrap(), config);
    let mut extra: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    extra["unknown"] = 1.into();
    assert!(serde_json::from_value::<LayoutConfig>(extra).is_err());
  }

  #[test]
  fn released_layouts_keep_their_digests_and_lowerings() {
    for (bytes, lowering) in [
      (&include_bytes!("../compress-wrap/m16384w64-v2.layout.json")[..], None),
      (
        &include_bytes!("../compress-wrap/m16384w64-v3.layout.json")[..],
        Some(LEAN_LOWERING),
      ),
      (
        &include_bytes!("../compress-wrap/m16384w64-v4.layout.json")[..],
        Some(LEAN_LOWERING),
      ),
      (
        &include_bytes!("../compress-wrap/m16384w64-v5.layout.json")[..],
        Some(LEAN_LOWERING),
      ),
    ] {
      let config: LayoutConfig = serde_json::from_slice(bytes).unwrap();
      assert_eq!(config.layout.lowering.as_deref(), lowering);
      let pin = blake3::Hash::from_hex(&config.artifact_blake3).unwrap();
      config.check_pins(pin.as_bytes()).unwrap();
      assert!(config.check_pins(&[0; 32]).is_err());
      let mut altered = config;
      altered.layout.claim_len += 1;
      assert!(altered.check_pins(pin.as_bytes()).is_err());
    }
  }

  #[test]
  #[ignore = "requires IX_COMPRESS_WRAP_TEST_ARTIFACT to name an exported CompressWrap package"]
  fn execution_replay_rejects_another_artifact_with_the_same_key() {
    let path = std::env::var("IX_COMPRESS_WRAP_TEST_ARTIFACT").unwrap();
    let (package, _) = Package::load(path.as_ref()).unwrap();
    let mut variant = package.clone();
    variant.program.tables[0].name.push_str("_metadata_variant");
    let wrapper = Wrapper::new(package, Parameters::default(), None).unwrap();
    let other = Wrapper::new(variant, Parameters::default(), None).unwrap();
    assert_eq!(wrapper.key_bytes(), other.key_bytes());
    assert_ne!(wrapper.artifact_digest(), other.artifact_digest());
    let bytes = std::fs::read(&path).unwrap();
    assert!(
      Wrapper::from_bytes(
        &bytes,
        blake3::hash(&bytes).as_bytes(),
        wrapper.key_digest(),
        Parameters::default(),
        None
      )
      .is_ok()
    );
    assert!(
      Wrapper::from_bytes(
        &bytes,
        &[0; 32],
        wrapper.key_digest(),
        Parameters::default(),
        None
      )
      .is_err()
    );
    assert!(
      Wrapper::from_bytes(
        &bytes,
        blake3::hash(&bytes).as_bytes(),
        &[0; 32],
        Parameters::default(),
        None
      )
      .is_err()
    );
    let f = fixture();
    let input =
      Input::new(&f.key, *blake3::hash(&f.key).as_bytes(), &f.claims, &f.proof)
        .unwrap();
    let execution = wrapper.execute_interpreted(&input).unwrap();
    let layout = wrapper.plan_layout(&execution, 0).unwrap();
    assert!(other.statistics(&execution).is_err());
    assert!(other.plan_layout(&execution, 0).is_err());
    assert!(other.prove_normalized(execution, &layout).is_err());
  }

  fn compiled_wrapper_fixture(guess_offset: u64) -> (Package, Package) {
    use aiur::{
      bytecode::{Binary, Entry, Function, Instruction, VERSION},
      trace::TraceArtifact,
      value::IoType,
    };
    let pair = Type::Tuple { items: vec![Type::Field; 2] };
    let args_ty = Type::Tuple { items: vec![Type::Field; 16] };
    let unit_ty = Type::Tuple { items: vec![] };
    let main_prog = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "Prog::main0".into(),
        params: vec![args_ty],
        result: unit_ty,
        registers: 28,
        code: vec![
          Instruction::Literal { dest: 16, value: 1 },
          Instruction::Literal { dest: 17, value: 0 },
          Instruction::Hint {
            channel: "stark.io.info".into(),
            key_type: pair.clone(),
            r#type: pair.clone(),
            key: vec![16, 17],
            dest: vec![18, 19],
          },
          Instruction::Literal { dest: 20, value: 7 },
          Instruction::Hint {
            channel: "ixcc.divmod".into(),
            key_type: pair.clone(),
            r#type: pair,
            key: vec![8, 20],
            dest: vec![21, 22],
          },
          Instruction::Binary {
            dest: 23,
            operator: Binary::Mul,
            left: 21,
            right: 20,
          },
          Instruction::Binary {
            dest: 24,
            operator: Binary::Add,
            left: 23,
            right: 22,
          },
          Instruction::AssertEq {
            left: vec![24],
            right: vec![8],
            message: Some("divmod check".into()),
            runtime_check: true,
          },
          Instruction::Hint {
            channel: "ixcc.guess.stmt_check".into(),
            key_type: Type::Field,
            r#type: Type::Field,
            key: vec![8],
            dest: vec![25],
          },
          Instruction::Literal { dest: 26, value: 5 },
          Instruction::Binary {
            dest: 27,
            operator: Binary::Add,
            left: 8,
            right: 26,
          },
          Instruction::AssertEq {
            left: vec![25],
            right: vec![27],
            message: Some("guess check".into()),
            runtime_check: true,
          },
          Instruction::Ret { value: vec![] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "Prog::main0".into(),
        function: 0,
        inputs: vec![IoType::Tuple { items: vec![IoType::Field; 16] }],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let writes: Vec<serde_json::Value> = (0..16)
      .map(|i| {
        serde_json::json!({
          "column": i,
          "source": i,
          "guard": { "const": 1 }
        })
      })
      .collect();
    let trace: TraceArtifact = serde_json::from_value(serde_json::json!({
      "version": 3,
      "modulus": Val::ORDER_U64,
      "functions": [{
        "name": "Prog::main0",
        "chip": "Prog::main0",
        "witnesses": 16,
        "inputs": (0..16).collect::<Vec<_>>(),
        "output": [],
        "steps": [],
        "writes": writes
      }],
      "chips": [{
        "name": "Prog::main0",
        "width": 17,
        "activation": 16,
        "inputs": (0..16).collect::<Vec<_>>(),
        "output": [],
        "constraints": [{
          "mul": [
            { "var": 16 },
            { "sub": [{ "const": 1 }, { "var": 16 }] }
          ]
        }],
        "sends": [],
        "memory": []
      }]
    }))
    .unwrap();
    let advice_prog = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "Prog::stmt_check".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 3,
        code: vec![
          Instruction::Literal { dest: 1, value: guess_offset },
          Instruction::Binary {
            dest: 2,
            operator: Binary::Add,
            left: 0,
            right: 1,
          },
          Instruction::Ret { value: vec![2] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "Prog::stmt_check".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    (
      Package { program: main_prog, trace: Some(trace) },
      Package { program: advice_prog, trace: None },
    )
  }

  #[test]
  fn custom_entry_with_ixcc_and_guess_advice_proves_and_verifies() {
    let f = fixture();
    let pin = *blake3::hash(&f.key).as_bytes();
    let input = Input::new(&f.key, pin, &f.claims, &f.proof).unwrap();
    let (pkg, good_advice) = compiled_wrapper_fixture(5);
    let (_, bad_advice) = compiled_wrapper_fixture(6);
    // The proved inner preset (the key floor admits no other inner parameters).
    let params = Parameters::DEFAULT;

    // Without advice attached, execution fails on the unbound guess channel.
    let no_advice =
      Wrapper::new_with_entry(pkg.clone(), params, None, "Prog::main0")
        .unwrap();
    assert_eq!(no_advice.entry(), "Prog::main0");
    assert!(!no_advice.has_advice());
    assert!(no_advice.execute_interpreted(&input).is_err());

    // Invalid advice magic fails closed.
    assert!(
      Wrapper::new_with_entry(pkg.clone(), params, None, "Prog::main0")
        .unwrap()
        .with_advice_bytes(b"NOT_AIUR")
        .is_err()
    );

    // Wrong advice fails the circuit's verified checker during execution.
    let bad_wrapper =
      Wrapper::new_with_entry(pkg.clone(), params, None, "Prog::main0")
        .unwrap()
        .with_advice(bad_advice)
        .unwrap();
    assert!(bad_wrapper.execute_interpreted(&input).is_err());

    // Honest advice executes, proves normalized, and verifies via for_layout_with_entry.
    let advice_bytes = good_advice.encode();
    let wrapper =
      Wrapper::new_with_entry(pkg.clone(), params, None, "Prog::main0")
        .unwrap()
        .with_advice_bytes(&advice_bytes)
        .unwrap();
    assert!(wrapper.has_advice());
    // Without a native result and without the interpreter opt-in, execution
    // fails and names the opt-in.
    fn no_kernel(
      _: &Program,
      _: &PreparedHints<'_, Field>,
      _: &str,
      _: Vec<Val>,
    ) -> Option<Result<aiur::Execution<Field>, aiur::ExecutionError>> {
      None
    }
    for hook in [None, Some(no_kernel as ExecuteHook)] {
      let Err(error) = wrapper.execute_inner(&input, hook, false) else {
        panic!("execution without a native kernel must fail closed");
      };
      assert!(error.contains("--allow-interpreter"), "{error}");
      assert!(error.contains(ALLOW_INTERPRETER_ENV), "{error}");
    }
    let execution = wrapper.execute_interpreted(&input).unwrap();
    let layout = wrapper.plan_layout(&execution, 0).unwrap();
    let _admission = wrapper.admit(&execution, &layout).unwrap();
    let proven = wrapper.prove_normalized(execution, &layout).unwrap();
    wrapper
      .verify_normalized(input.statement(), &proven.proof, &layout)
      .unwrap();

    // Reconstruct through `for_layout_with_entry` and verify + reject forged statement.
    let reloaded = Wrapper::for_layout_with_entry(
      pkg,
      params,
      None,
      &layout,
      &NoExporter,
      "Prog::main0",
    )
    .unwrap()
    .with_advice_bytes(&advice_bytes)
    .unwrap();
    reloaded
      .verify_normalized(input.statement(), &proven.proof, &layout)
      .unwrap();
    let mut wrong_stmt = input.statement().clone();
    wrong_stmt.claims_digest[0] ^= 1;
    assert!(
      reloaded.verify_normalized(&wrong_stmt, &proven.proof, &layout).is_err()
    );
  }

  #[test]
  fn exporter_cache_complete_sentinel_authenticates_layout_and_fixed() {
    use std::os::unix::fs::PermissionsExt;

    let base = std::env::temp_dir()
      .join(format!("ix-compress-wrap-exporter-m9-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let cache = base.join("cache");
    std::fs::create_dir_all(&cache).unwrap();

    let count_file = base.join("runs.txt");
    let script = base.join("fake_wide_export.sh");
    std::fs::write(
      &script,
      format!(
        "#!/bin/sh\nset -e\necho x >> '{}'\nprintf '{{\"ok\":true}}' > \"$2\"\nprintf 'FIXED_BYTES' > \"$3\"\n",
        count_file.display()
      ),
    )
    .unwrap();
    let mut perms = std::fs::metadata(&script).unwrap().permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&script, perms).unwrap();

    let exporter = Exporter { binary: script.clone(), cache: cache.clone() };
    let req = serde_json::json!({"test": "m9"});

    // First export runs the binary and writes an authenticated JSON `complete` marker.
    let (layout1, fixed1) = exporter.export(&req).unwrap();
    assert_eq!(layout1, br#"{"ok":true}"#);
    assert_eq!(fixed1, b"FIXED_BYTES");
    assert_eq!(
      std::fs::read_to_string(&count_file).unwrap().lines().count(),
      1
    );

    // Second export hits the verified cache without re-running the binary.
    let (layout2, fixed2) = exporter.export(&req).unwrap();
    assert_eq!((layout2, fixed2), (layout1.clone(), fixed1.clone()));
    assert_eq!(
      std::fs::read_to_string(&count_file).unwrap().lines().count(),
      1
    );

    // Locate the single cache entry directory.
    let entry = std::fs::read_dir(&cache)
      .unwrap()
      .filter_map(Result::ok)
      .map(|e| e.path())
      .find(|p| p.join("complete").is_file())
      .expect("cache entry directory");
    let orig_complete = std::fs::read(entry.join("complete")).unwrap();

    // Negative control 1: tampered layout.json fails closed.
    std::fs::write(entry.join("layout.json"), br#"{"ok":false}"#).unwrap();
    assert!(exporter.export(&req).unwrap_err().contains("layout.json"));
    std::fs::write(entry.join("layout.json"), &layout1).unwrap();

    // Negative control 2: tampered fixed.bin fails closed.
    std::fs::write(entry.join("fixed.bin"), b"TAMPERED").unwrap();
    assert!(exporter.export(&req).unwrap_err().contains("fixed.bin"));
    std::fs::write(entry.join("fixed.bin"), &fixed1).unwrap();

    // Negative control 3: tampered input.json fails closed.
    let orig_input = std::fs::read(entry.join("input.json")).unwrap();
    std::fs::write(entry.join("input.json"), b"{}").unwrap();
    assert!(exporter.export(&req).unwrap_err().contains("input.json"));
    std::fs::write(entry.join("input.json"), &orig_input).unwrap();

    // Negative control 4: legacy 0-byte `complete` sentinel fails closed.
    std::fs::write(entry.join("complete"), b"").unwrap();
    assert!(exporter.export(&req).unwrap_err().contains("empty complete"));

    // Negative control 5: malformed JSON in `complete` fails closed.
    std::fs::write(entry.join("complete"), b"not-json").unwrap();
    assert!(exporter.export(&req).unwrap_err().contains("malformed complete"));

    // Restoring the valid sentinel restores cache hit cleanly.
    std::fs::write(entry.join("complete"), &orig_complete).unwrap();
    assert_eq!(exporter.export(&req).unwrap(), (layout1, fixed1));

    let _ = std::fs::remove_dir_all(&base);
  }

  #[test]
  fn exporter_artifact_validates_digest_prevents_traversal_and_matches_hit_miss_paths()
   {
    let base = std::env::temp_dir()
      .join(format!("ix-compress-wrap-n4-n5-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    // Use a relative cache path to prove hit & miss return identical absolute paths.
    let rel_cache = PathBuf::from(format!(
      "target/ix-compress-wrap-rel-cache-{}",
      std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&rel_cache);
    let exporter =
      Exporter { binary: base.join("unused"), cache: rel_cache.clone() };
    let payload = b"sample-wrapper-artifact-bytes";
    let digest = blake3::hash(payload).to_hex().to_string();

    // Reject path traversal, short digests, non-hex ('+'), and wrong BLAKE3.
    assert!(exporter.artifact(payload, "../escape").is_err());
    assert!(
      exporter.artifact(payload, &format!("../{}", "a".repeat(61))).is_err()
    );
    let mut plus_digest = digest.clone();
    plus_digest.replace_range(0..2, "+f");
    assert!(exporter.artifact(payload, &plus_digest).is_err());
    assert!(exporter.artifact(payload, &"00".repeat(32)).is_err());
    assert!(!base.join("escape.ixa").exists());

    // Miss and hit return the exact same absolute path.
    let miss_path = exporter.artifact(payload, &digest).unwrap();
    assert!(miss_path.is_absolute());
    let hit_path = exporter.artifact(payload, &digest).unwrap();
    assert!(hit_path.is_absolute());
    assert_eq!(miss_path, hit_path);

    // Concurrent same-PID threads calling artifact() on a fresh digest must not collide.
    let payload2 = b"concurrent-wrapper-artifact-bytes";
    let digest2 = blake3::hash(payload2).to_hex().to_string();
    let shared_cache = base.join("concurrent-cache");
    let handles: Vec<_> = (0..8)
      .map(|_| {
        let cache = shared_cache.clone();
        let d = digest2.clone();
        let bin = base.join("unused");
        std::thread::spawn(move || {
          let exp = Exporter { binary: bin, cache };
          exp.artifact(payload2, &d).unwrap()
        })
      })
      .collect();
    let paths: Vec<_> =
      handles.into_iter().map(|h| h.join().unwrap()).collect();
    for p in &paths {
      assert_eq!(p, &paths[0]);
      assert!(p.is_absolute());
    }

    let _ = std::fs::remove_dir_all(&rel_cache);
    let _ = std::fs::remove_dir_all(&base);
  }

  #[test]
  fn exporter_export_pins_artifact_blake3_cleans_failed_staging_and_is_thread_safe()
   {
    use std::os::unix::fs::PermissionsExt;

    let base = std::env::temp_dir()
      .join(format!("ix-compress-wrap-n15-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let cache = base.join("cache");
    std::fs::create_dir_all(&cache).unwrap();

    let ok_script = base.join("ok_wide_export.sh");
    std::fs::write(
      &ok_script,
      "#!/bin/sh\nset -e\nprintf '{\"ok\":true}' > \"$2\"\nprintf 'FIXED_N15' > \"$3\"\n",
    )
    .unwrap();
    std::fs::set_permissions(
      &ok_script,
      std::fs::Permissions::from_mode(0o755),
    )
    .unwrap();

    let fail_script = base.join("fail_wide_export.sh");
    std::fs::write(&fail_script, "#!/bin/sh\necho boom >&2\nexit 1\n").unwrap();
    std::fs::set_permissions(
      &fail_script,
      std::fs::Permissions::from_mode(0o755),
    )
    .unwrap();

    let exporter = Exporter { binary: ok_script.clone(), cache: cache.clone() };
    let art_bytes = b"pinned-ixa-bytes";
    let art_hex = blake3::hash(art_bytes).to_hex().to_string();
    let art_path = exporter.artifact(art_bytes, &art_hex).unwrap();

    // Unpinned artifact reference fails closed.
    let unpinned = serde_json::json!({"artifact": art_path});
    assert!(exporter.export(&unpinned).is_err());

    // Pinned export succeeds concurrently across same-PID threads.
    let pinned =
      serde_json::json!({"artifact": art_path, "artifact_blake3": art_hex});
    let handles: Vec<_> = (0..4)
      .map(|_| {
        let bin = ok_script.clone();
        let c = cache.clone();
        let req = pinned.clone();
        std::thread::spawn(move || {
          Exporter { binary: bin, cache: c }.export(&req).unwrap()
        })
      })
      .collect();
    for h in handles {
      assert_eq!(
        h.join().unwrap(),
        (br#"{"ok":true}"#.to_vec(), b"FIXED_N15".to_vec())
      );
    }

    // Tampering with the referenced artifact fails closed on cache hit.
    std::fs::write(&art_path, b"corrupted-ixa-bytes").unwrap();
    assert!(exporter.export(&pinned).is_err());
    std::fs::write(&art_path, art_bytes).unwrap();
    assert!(exporter.export(&pinned).is_ok());

    // Failed export cleans up its .tmp-* staging directory.
    let fail_exporter = Exporter { binary: fail_script, cache: cache.clone() };
    let err = fail_exporter
      .export(&serde_json::json!({"trigger": "fail"}))
      .unwrap_err();
    assert!(err.contains("boom"), "expected stderr in error: {err}");
    let lingering_tmp = std::fs::read_dir(&cache)
      .unwrap()
      .filter_map(Result::ok)
      .any(|e| e.file_name().to_string_lossy().starts_with(".tmp-"));
    assert!(!lingering_tmp, "failed export left .tmp-* staging dir behind");

    let _ = std::fs::remove_dir_all(&base);
  }

  #[test]
  fn spill_dir_env_parser_handles_unset_disable_and_paths() {
    assert_eq!(parse_spill_dir_env(None), None);
    assert_eq!(parse_spill_dir_env(Some("")), Some(None));
    assert_eq!(parse_spill_dir_env(Some("0")), Some(None));
    assert_eq!(parse_spill_dir_env(Some("OFF")), Some(None));
    assert_eq!(parse_spill_dir_env(Some("none")), Some(None));
    assert_eq!(
      parse_spill_dir_env(Some(" /tmp/ix-spill ")),
      Some(Some(PathBuf::from("/tmp/ix-spill")))
    );
  }

  #[test]
  fn wrapper_new_with_fri_rejects_pinned_compact_400kb_fast() {
    let (lb, lfp, mla, q, cpow, qpow) = stark_key::security::EP1_FAST_PRESET;
    let cp = CommitmentParameters { log_blowup: lb, cap_height: 0 };
    let fp = FriParameters {
      log_final_poly_len: lfp,
      max_log_arity: mla,
      num_queries: q,
      commit_proof_of_work_bits: cpow,
      query_proof_of_work_bits: qpow,
    };
    let wide = stark_key::security::ShapeLimits {
      max_log_arity: 3,
      max_log_final_poly_len: 8,
    };
    let (pkg, _) = compiled_wrapper_fixture(0);
    let err = Wrapper::new_with_fri(pkg, cp, fp, wide, None)
      .err()
      .expect("Wrapper::new_with_fri must reject COMPACT_400KB_FAST");
    assert!(err.contains("compact400KBFast"), "{err}");
  }

  #[test]
  fn input_from_bytes_with_row_cap_enforces_weighted_row_cap() {
    let parameters = Parameters::default();
    let cp = parameters.commitment();
    let fp = parameters.fri();
    let one = Expr::constant(Val::ONE);
    let mut message = vec![one.clone(), Expr::constant(Val::ZERO)];
    message.extend((0..16).map(Expr::main));
    let inputs = vec![CircuitInputs {
      main_width: 16,
      constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
      lookups: vec![Lookup::pull(one, message)],
      ..Default::default()
    }];
    let (system, pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      inputs,
    );
    let mut row0 = (0..16).map(Val::from_u64).collect::<Vec<_>>();
    row0[0] = Val::from_u64(3);
    row0[1] = Val::from_u64(9);
    let mut row1 = (0..16).map(Val::from_u64).collect::<Vec<_>>();
    row1[0] = Val::from_u64(4);
    row1[1] = Val::from_u64(16);
    let mut claim0 = vec![Val::ONE, Val::ZERO];
    claim0.extend_from_slice(&row0);
    let mut claim1 = vec![Val::ONE, Val::ZERO];
    claim1.extend_from_slice(&row1);
    let claims = vec![claim0, claim1];
    let mut flat = row0;
    flat.extend_from_slice(&row1);
    let witness =
      SystemWitness::from_stage_1(vec![RowMajorMatrix::new(flat, 16)], &system);
    let proof = system.prove_batch(
      &pk,
      vec![ShardInput { claims: claims.clone(), witness }],
      vec![],
    );
    let key = stark_key::to_bytes(&system, cp, fp);
    let key_digest = *blake3::hash(&key).as_bytes();
    let claims_bytes = crate::claims_bytes(&claims);
    let proof_bytes = proof.to_bytes().unwrap();

    // 2 rows (log_degree = 1, weight = 1): accepted at cap = None and cap = Some(2),
    // rejected at cap = Some(1) and out-of-range caps (0, 2^39 + 1).
    let ok_default =
      Input::from_bytes(&key, key_digest, &claims_bytes, &proof_bytes).unwrap();
    assert_eq!(ok_default.trace_rows(), 2);
    let ok_exact = Input::from_bytes_with_row_cap(
      &key,
      key_digest,
      &claims_bytes,
      &proof_bytes,
      Some(2),
    )
    .unwrap();
    assert_eq!(ok_exact.trace_rows(), 2);

    let err_tight = Input::from_bytes_with_row_cap(
      &key,
      key_digest,
      &claims_bytes,
      &proof_bytes,
      Some(1),
    )
    .err()
    .expect("row_cap = 1 must reject 2-row proof");
    assert!(err_tight.contains("S8-04 row_cap refused"), "{err_tight}");

    let err_zero = Input::from_bytes_with_row_cap(
      &key,
      key_digest,
      &claims_bytes,
      &proof_bytes,
      Some(0),
    )
    .err()
    .expect("row_cap = 0 must be rejected");
    assert!(err_zero.contains("out of valid Goldilocks range"), "{err_zero}");

    let err_over_max = Input::from_bytes_with_row_cap(
      &key,
      key_digest,
      &claims_bytes,
      &proof_bytes,
      Some(MAX_BATCH_ROWS + 1),
    )
    .err()
    .expect("row_cap > 2^39 must be rejected");
    assert!(
      err_over_max.contains("out of valid Goldilocks range"),
      "{err_over_max}"
    );
  }
}
