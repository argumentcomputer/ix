//! Measure exact active chip and ROM capacities of a `StarkShrinkNarrow`
//! (`.ixa`) package on a real inner proof (after optional intermediate wide
//! verifier hops) and emit `ix-tiling-v2-input-2` JSON files for
//! `tiling_export2 --goldilocks`:
//! - `outer-optc.input.json` (SingleCircuit, no `"wide"` units)
//! - `outer-optb.input.json` (mixed compact with `"wide"` chip, default
//!   `Blake3::g_function`, excluded from `"circuits"`).
//!
//! Usage:
//!   cargo run --release --features parallel,cuda -p stark-shrinker \
//!     --example tiling2_size -- \
//!     --root-dir <EXPORTED_ROOT_DIR> \
//!     --hop1 <hop1.ixa> --narrow <narrow.ixa> --out-dir <OUT_DIR> \
//!     [--hop-count 3] [--width 16] [--shards 1] [--headroom 25] \
//!     [--wide-chip Blake3::g_function] [--intermediate-fri balanced] \
//!     [--device 0 | --cpu] [--spill-dir <DIR>] [--allow-interpreter]
//!
//! This build has no native kernel, so hop and narrow execution need
//! `--allow-interpreter`. The `tiling2_size_native` example of `ix-ffi` runs
//! the same tool with the generated native kernels of `ix-prover`.
//!
//! `<EXPORTED_ROOT_DIR>` contains `root-vk.bin`, `root-claims.bin`, and
//! `root-proof.bin` (as written by `ix-prover --example export_root extract`,
//! or pass `--inner-vk`, `--inner-claims`, `--inner-proof` explicitly).

use aiur::{
  artifact::Package,
  field::{FieldBackend, NativeField},
  trace::{TracePlan, stark::Parameters},
};
use multi_stark::types::Val;
use serde_json::{Value, json};
use stark_key::security::ShapeLimits;
use stark_shrinker::{
  AIUR_COMPACT_PARAMS, AIUR_DEFAULT_PARAMS, AIUR_FAST_PARAMS,
  AIUR_LB5_COMPACT_PARAMS, AIUR_LB5_DEFAULT_PARAMS, AIUR_LB5_FAST_PARAMS,
  AiurEntrypoint,
  COMPRESS_WRAP_ENTRYPOINT, DEFAULT_TILING2_LOOKUP_GROUP_SIZE,
  FIXED_HOP_ROOT_ENTRYPOINT, OuterFriParams, Tiling2FixedMatrices,
  Tiling2Layout, Tiling2OuterBackend, Tiling2OuterConfig, envelope::ShrinkMode,
  params::OUTER_SHAPE_LIMITS,
};
use stark_verifier::compress_wrap::{self, Wrapper};
use std::{
  collections::{BTreeMap, BTreeSet},
  fs,
  path::{Path, PathBuf},
  sync::Arc,
  time::Instant,
};

const USAGE: &str = "\
usage: tiling2_size [options]
  --invocation <INPUT.ixi>      Size or prove a single explicit invocation (e.g. aggregation)
  --root-dir <DIR>              Directory with root-{vk,claims,proof}.bin
  --inner-vk <PATH>             Inner verifying key bytes (overrides --root-dir)
  --inner-claims <PATH>         Inner claims bytes (overrides --root-dir)
  --inner-proof <PATH>          Inner batch proof bytes (overrides --root-dir)
  --hop1 <PATH>                 Intermediate wide verifier .ixa (required if --hop-count >= 2)
  --hop2 <PATH>                 Optional 2nd intermediate .ixa (defaults to --hop1)
  --narrow <PATH>               Target StarkShrinkNarrow .ixa to size (required)
  --out-dir <DIR>               Output directory for input JSONs and hop proofs (required)
  --hop-count <N>               Total hops including narrow outer (default: 3; 1..=8)
  --intermediate-fri <PRESET>   Final intermediate hop FRI: balanced|compact|fast|binary (default: balanced)
  --width <W>                   Narrow tile width W (default: 16)
  --shards <S>                  Outer shard count (default: 1)
  --headroom <PCT>              Capacity headroom percent (default: 25 => ceil(rows * 1.25))
  --include-inactive-cap <N>    Include 0-row chips in output layouts with capacity N (default: 0, omit)
  --wide-chip <NAME[,NAME...]>  Option B wide chip name(s) (default: Blake3::g_function);
                                names that match no active chip are reported loudly
  --compact-carries             Write `compact_carries: true` into the input JSONs
                                (`tiling_export2` lowers carry chains compactly)
  --template-rows <LAYOUT>      Size from real `lower2` template rows: a tiling2
                                layout JSON of the same artifact, width and carry
                                mode (any caps, e.g. a probe export with cap 1)
  --prove-tiling2 <L,F,T,FRI>   Prove narrow hop via Tiling2OuterBackend (stage_1_pinning=true)
                                and write root-{vk,claims,proof}.bin into --out-dir;
                                T may be `none`/`-`/empty; FRI: binary|balanced|compact|fast|lb4-mla3
  --prover-cache-dir <DIR>      ProverKeyCache dir for --prove-tiling2 (default: env/NVMe)
  --lookup-group-size <N>       Lookup group size for --prove-tiling2 (default: 4)
  --device <IDX>                CUDA device index (default: 0 under cuda feature)
  --cpu                         Force CPU proving for intermediate hops
  --spill-dir <DIR>             Disk-spill dir for intermediate hops (overrides env/NVMe default)
  --allow-interpreter           Run the Aiur bytecode interpreter when no native kernel
                                matches a program (sets IX_ALLOW_INTERPRETER=1)
";

#[derive(Debug)]
struct ProveTiling2Spec {
  layout_json: PathBuf,
  fixed_bin: PathBuf,
  tables_bin: Option<PathBuf>,
  params: OuterFriParams,
}

#[derive(Debug)]
enum Input<R, I> {
  Root { vk: R, claims: R, proof: R },
  Invocation(I),
}

#[derive(Debug)]
struct Cli {
  input: Input<PathBuf, PathBuf>,
  hop1: Option<PathBuf>,
  hop2: Option<PathBuf>,
  narrow: PathBuf,
  out_dir: PathBuf,
  hop_count: usize,
  intermediate_fri: Option<OuterFriParams>,
  width: usize,
  shards: usize,
  headroom_pct: usize,
  include_inactive_cap: usize,
  wide_chip: String,
  compact_carries: bool,
  template_rows: Option<PathBuf>,
  prove_tiling2: Option<ProveTiling2Spec>,
  unpinned_outer: bool,
  prover_cache_dir: Option<PathBuf>,
  lookup_group_size: usize,
  device: Option<i32>,
  spill_dir: Option<PathBuf>,
  allow_interpreter: bool,
}

fn parse_fri_preset(name: &str) -> Result<Option<OuterFriParams>, String> {
  match name {
    "binary" => Ok(None),
    "balanced" | "balanced-mla3" | "lb4-mla3" => Ok(Some(AIUR_DEFAULT_PARAMS)),
    "compact" => Ok(Some(AIUR_COMPACT_PARAMS)),
    "fast" => Ok(Some(AIUR_FAST_PARAMS)),
    "balanced-lb5" => Ok(Some(AIUR_LB5_DEFAULT_PARAMS)),
    "compact-lb5" => Ok(Some(AIUR_LB5_COMPACT_PARAMS)),
    "fast-lb5" => Ok(Some(AIUR_LB5_FAST_PARAMS)),
    other => Err(format!(
      "unknown FRI preset `{other}` (expected binary, balanced, balanced-mla3, lb4-mla3, compact, fast, balanced-lb5, compact-lb5, or fast-lb5)"
    )),
  }
}

fn parse_prove_tiling2(raw: &str) -> Result<ProveTiling2Spec, String> {
  let parts: Vec<&str> = raw.split(',').collect();
  if parts.len() != 4 {
    return Err(format!(
      "--prove-tiling2 expects <layout.json>,<fixed.bin>,<tables.bin|none>,<fri>, got `{raw}`"
    ));
  }
  let layout_json = PathBuf::from(parts[0].trim());
  let fixed_bin = PathBuf::from(parts[1].trim());
  let t = parts[2].trim();
  let tables_bin = if t.is_empty() || t == "-" || t.eq_ignore_ascii_case("none")
  {
    None
  } else {
    Some(PathBuf::from(t))
  };
  let params = parse_fri_preset(parts[3].trim())?
    .unwrap_or(OuterFriParams::BINARY_DEFAULT);
  Ok(ProveTiling2Spec { layout_json, fixed_bin, tables_bin, params })
}

fn default_prover_cache_dir() -> Option<PathBuf> {
  if let Ok(raw) = std::env::var("IX_SHRINK_PROVER_CACHE") {
    let trimmed = raw.trim();
    if matches!(
      trimmed.to_ascii_lowercase().as_str(),
      "0" | "off" | "none" | "false"
    ) {
      return None;
    }
    if !trimmed.is_empty() {
      return Some(PathBuf::from(trimmed));
    }
  }
  None
}

fn default_spill_dir() -> Result<Option<PathBuf>, String> {
  if let Some(env_val) = compress_wrap::spill_dir_from_env()? {
    return Ok(env_val);
  }
  Ok(None)
}

fn parse_args() -> Result<Cli, String> {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
    eprintln!("{USAGE}");
    std::process::exit(0);
  }
  let mut invocation: Option<PathBuf> = None;
  let mut root_dir: Option<PathBuf> = None;
  let mut inner_vk: Option<PathBuf> = None;
  let mut inner_claims: Option<PathBuf> = None;
  let mut inner_proof: Option<PathBuf> = None;
  let mut hop1: Option<PathBuf> = None;
  let mut hop2: Option<PathBuf> = None;
  let mut narrow: Option<PathBuf> = None;
  let mut out_dir: Option<PathBuf> = None;
  let mut hop_count: Option<usize> = None;
  let mut intermediate_fri = Some(AIUR_DEFAULT_PARAMS);
  let mut width = 16usize;
  let mut shards = 1usize;
  let mut headroom_pct = 25usize;
  let mut include_inactive_cap = 0usize;
  let mut wide_chip = "Blake3::g_function".to_owned();
  let mut compact_carries = false;
  let mut template_rows: Option<PathBuf> = None;
  let mut prove_tiling2: Option<ProveTiling2Spec> = None;
  let mut unpinned_outer = false;
  let mut prover_cache_dir: Option<Option<PathBuf>> = None;
  let mut lookup_group_size = DEFAULT_TILING2_LOOKUP_GROUP_SIZE;
  let mut device: Option<i32> =
    if cfg!(feature = "cuda") { Some(0) } else { None };
  let mut spill_dir: Option<Option<PathBuf>> = None;
  let mut allow_interpreter = false;

  let mut i = 0;
  let next_val = |args: &[String], i: &mut usize, flag: &str| {
    *i += 1;
    args.get(*i).cloned().ok_or_else(|| format!("{flag} requires a value"))
  };
  while i < args.len() {
    match args[i].as_str() {
      "--invocation" => {
        invocation =
          Some(PathBuf::from(next_val(&args, &mut i, "--invocation")?));
      },
      "--root-dir" => {
        root_dir = Some(PathBuf::from(next_val(&args, &mut i, "--root-dir")?));
      },
      "--inner-vk" => {
        inner_vk = Some(PathBuf::from(next_val(&args, &mut i, "--inner-vk")?));
      },
      "--inner-claims" => {
        inner_claims =
          Some(PathBuf::from(next_val(&args, &mut i, "--inner-claims")?));
      },
      "--inner-proof" => {
        inner_proof =
          Some(PathBuf::from(next_val(&args, &mut i, "--inner-proof")?));
      },
      "--hop1" => {
        hop1 = Some(PathBuf::from(next_val(&args, &mut i, "--hop1")?));
      },
      "--hop2" => {
        hop2 = Some(PathBuf::from(next_val(&args, &mut i, "--hop2")?));
      },
      "--narrow" => {
        narrow = Some(PathBuf::from(next_val(&args, &mut i, "--narrow")?));
      },
      "--out-dir" => {
        out_dir = Some(PathBuf::from(next_val(&args, &mut i, "--out-dir")?));
      },
      "--hop-count" => {
        let v = next_val(&args, &mut i, "--hop-count")?;
        hop_count = Some(
          v.parse().map_err(|e| format!("invalid --hop-count `{v}`: {e}"))?,
        );
      },
      "--intermediate-fri" => {
        let v = next_val(&args, &mut i, "--intermediate-fri")?;
        intermediate_fri = parse_fri_preset(&v)?;
      },
      "--width" => {
        let v = next_val(&args, &mut i, "--width")?;
        width = v.parse().map_err(|e| format!("invalid --width `{v}`: {e}"))?;
      },
      "--shards" => {
        let v = next_val(&args, &mut i, "--shards")?;
        shards =
          v.parse().map_err(|e| format!("invalid --shards `{v}`: {e}"))?;
      },
      "--headroom" => {
        let v = next_val(&args, &mut i, "--headroom")?;
        headroom_pct =
          v.parse().map_err(|e| format!("invalid --headroom `{v}`: {e}"))?;
      },
      "--wide-chip" => {
        wide_chip = next_val(&args, &mut i, "--wide-chip")?;
      },
      "--compact-carries" => {
        compact_carries = true;
      },
      "--template-rows" => {
        template_rows =
          Some(PathBuf::from(next_val(&args, &mut i, "--template-rows")?));
      },
      "--prove-tiling2" => {
        let v = next_val(&args, &mut i, "--prove-tiling2")?;
        prove_tiling2 = Some(parse_prove_tiling2(&v)?);
      },
      "--unpinned-outer" => {
        unpinned_outer = true;
      },
      "--prover-cache-dir" => {
        let v = next_val(&args, &mut i, "--prover-cache-dir")?;
        let trimmed = v.trim();
        prover_cache_dir = Some(
          if trimmed.is_empty()
            || matches!(
              trimmed.to_ascii_lowercase().as_str(),
              "0" | "off" | "none" | "false"
            )
          {
            None
          } else {
            Some(PathBuf::from(trimmed))
          },
        );
      },
      "--lookup-group-size" => {
        let v = next_val(&args, &mut i, "--lookup-group-size")?;
        lookup_group_size = v
          .parse()
          .map_err(|e| format!("invalid --lookup-group-size `{v}`: {e}"))?;
      },
      "--device" => {
        let v = next_val(&args, &mut i, "--device")?;
        device =
          Some(v.parse().map_err(|e| format!("invalid --device `{v}`: {e}"))?);
      },
      "--cpu" => {
        device = None;
      },
      "--spill-dir" => {
        let v = next_val(&args, &mut i, "--spill-dir")?;
        let trimmed = v.trim();
        spill_dir = Some(
          if trimmed.is_empty()
            || matches!(
              trimmed.to_ascii_lowercase().as_str(),
              "0" | "off" | "none" | "false"
            )
          {
            None
          } else {
            Some(PathBuf::from(trimmed))
          },
        );
      },
      "--allow-interpreter" => {
        allow_interpreter = true;
      },
      "--include-inactive-cap" => {
        let v = next_val(&args, &mut i, "--include-inactive-cap")?;
        include_inactive_cap = v
          .parse()
          .map_err(|e| format!("invalid --include-inactive-cap `{v}`: {e}"))?;
      },
      other => return Err(format!("unknown argument `{other}`\n{USAGE}")),
    }
    i += 1;
  }

  let hop_count = hop_count.unwrap_or(if invocation.is_some() { 1 } else { 3 });
  let input = if let Some(path) = invocation {
    if root_dir.is_some()
      || inner_vk.is_some()
      || inner_claims.is_some()
      || inner_proof.is_some()
      || hop1.is_some()
      || hop2.is_some()
      || hop_count != 1
    {
      return Err("--invocation takes a single narrow package and excludes inner-root or intermediate-hop arguments".into());
    }
    Input::Invocation(path)
  } else {
    Input::Root {
      vk: inner_vk
        .or_else(|| root_dir.as_ref().map(|d| d.join("root-vk.bin")))
        .ok_or("missing --invocation, --root-dir or --inner-vk")?,
      claims: inner_claims
        .or_else(|| root_dir.as_ref().map(|d| d.join("root-claims.bin")))
        .ok_or("missing --root-dir or --inner-claims")?,
      proof: inner_proof
        .or_else(|| root_dir.as_ref().map(|d| d.join("root-proof.bin")))
        .ok_or("missing --root-dir or --inner-proof")?,
    }
  };
  let narrow = narrow.ok_or("missing required --narrow <narrow.ixa>")?;
  let out_dir = out_dir.ok_or("missing required --out-dir <DIR>")?;
  if !(1..=8).contains(&hop_count) {
    return Err(format!("--hop-count must be in 1..=8, got {hop_count}"));
  }
  if hop_count >= 2 && hop1.is_none() {
    return Err("--hop-count >= 2 requires --hop1 <hop1.ixa>".into());
  }
  if width == 0 {
    return Err("--width must be positive".into());
  }
  if shards == 0 {
    return Err("--shards must be positive".into());
  }
  let spill_dir = match spill_dir {
    Some(explicit) => explicit,
    None => default_spill_dir()?,
  };
  let prover_cache_dir = match prover_cache_dir {
    Some(explicit) => explicit,
    None => default_prover_cache_dir(),
  };
  Ok(Cli {
    input,
    hop1,
    hop2,
    narrow,
    out_dir,
    hop_count,
    intermediate_fri,
    width,
    shards,
    headroom_pct,
    include_inactive_cap,
    wide_chip,
    compact_carries,
    template_rows,
    prove_tiling2,
    unpinned_outer,
    prover_cache_dir,
    lookup_group_size,
    device,
    spill_dir,
    allow_interpreter,
  })
}

fn apply_headroom(rows: usize, headroom_pct: usize) -> usize {
  let scaled = rows.saturating_mul(100 + headroom_pct).div_ceil(100);
  scaled.max(1)
}

fn ceil_log2(n: usize) -> u32 {
  if n <= 1 { 0 } else { (n - 1).ilog2() + 1 }
}

fn decode_input_auto_shape(
  vk: &[u8],
  claims: &[u8],
  proof: &[u8],
) -> Result<(compress_wrap::Input, ShapeLimits), String> {
  let vk_digest = *blake3::hash(vk).as_bytes();
  match compress_wrap::Input::from_bytes_with_shape(
    vk,
    vk_digest,
    claims,
    proof,
    ShapeLimits::BINARY,
  ) {
    Ok(inp) => Ok((inp, ShapeLimits::BINARY)),
    Err(bin_err) => compress_wrap::Input::from_bytes_with_shape(
      vk,
      vk_digest,
      claims,
      proof,
      OUTER_SHAPE_LIMITS,
    )
    .map(|inp| (inp, OUTER_SHAPE_LIMITS))
    .map_err(|outer_err| {
      format!(
        "inner proof decode failed under BINARY ({bin_err}) and OUTER ({outer_err})"
      )
    }),
  }
}

fn detect_wide_entry(pkg: &Package) -> Result<&'static str, String> {
  if pkg.program.entries.iter().any(|e| e.name == FIXED_HOP_ROOT_ENTRYPOINT) {
    Ok(FIXED_HOP_ROOT_ENTRYPOINT)
  } else if pkg
    .program
    .entries
    .iter()
    .any(|e| e.name == COMPRESS_WRAP_ENTRYPOINT)
  {
    Ok(COMPRESS_WRAP_ENTRYPOINT)
  } else {
    Err(format!(
      "intermediate hop package exposes neither `{FIXED_HOP_ROOT_ENTRYPOINT}` nor `{COMPRESS_WRAP_ENTRYPOINT}`"
    ))
  }
}

struct Input2Meta<'a> {
  artifact_abs: &'a Path,
  artifact_blake3: &'a str,
  width: usize,
  shards: usize,
  entry_name: &'a str,
  compact_carries: bool,
}

/// Template rows per instance of every laid-out chip of a tiling2 layout JSON,
/// with the layout's width and carry mode.
fn read_template_rows(
  path: &Path,
) -> Result<(BTreeMap<String, usize>, usize, bool), String> {
  let bytes =
    fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
  let v: Value = serde_json::from_slice(&bytes)
    .map_err(|e| format!("parse {}: {e}", path.display()))?;
  let width = v["width"]
    .as_u64()
    .ok_or_else(|| format!("{}: layout without width", path.display()))?;
  let circuits = v["circuits"]
    .as_array()
    .ok_or_else(|| format!("{}: layout without circuits", path.display()))?;
  let templates = v["templates"]
    .as_array()
    .ok_or_else(|| format!("{}: layout without templates", path.display()))?;
  if circuits.len() != templates.len() {
    return Err(format!("{}: one template per circuit", path.display()));
  }
  let mut rows = BTreeMap::new();
  for (c, t) in circuits.iter().zip(templates) {
    let chip = c["chip"]
      .as_str()
      .ok_or_else(|| format!("{}: circuit without chip", path.display()))?;
    let n = t["rows"]
      .as_array()
      .ok_or_else(|| format!("{}: template without rows", path.display()))?
      .len();
    rows.insert(chip.to_owned(), n);
  }
  let compact = v["compact_carries"].as_bool().unwrap_or(false);
  Ok((rows, usize::try_from(width).map_err(|e| e.to_string())?, compact))
}

fn build_input2_json(
  meta: &Input2Meta<'_>,
  circuits: &[(String, usize)],
  roms: &[(usize, usize)],
  wide: &[(String, usize)],
) -> Value {
  let circuits_json: Vec<Value> = circuits
    .iter()
    .map(|(chip, cap)| json!({"chip": chip, "cap": cap.div_ceil(meta.shards)}))
    .collect();
  let rom_json: Vec<Value> =
    roms.iter().map(|(w, cap)| json!([w, cap])).collect();
  let mut doc = json!({
    "format": "ix-tiling-v2-input-2",
    "artifact": meta.artifact_abs,
    "artifact_blake3": meta.artifact_blake3,
    "width": meta.width,
    "shards": meta.shards,
    "entry": meta.entry_name,
    "circuits": circuits_json,
    "rom": rom_json,
  });
  if meta.compact_carries {
    doc["compact_carries"] = Value::Bool(true);
  }
  if !wide.is_empty() {
    let wide_json: Vec<Value> = wide
      .iter()
      .map(|(chip, cap)| json!({"chip": chip, "cap": cap}))
      .collect();
    doc["wide"] = Value::Array(wide_json);
  }
  doc
}

fn load_root(
  cli: &Cli,
  vk: &Path,
  claims: &Path,
  proof: &Path,
  native_execute: Option<compress_wrap::ExecuteHook>,
  allow_interpreter: bool,
) -> Result<(Vec<u8>, Vec<u8>, Vec<u8>), String> {
  let mut cur_vk =
    fs::read(vk).map_err(|e| format!("read {}: {e}", vk.display()))?;
  let mut cur_claims =
    fs::read(claims).map_err(|e| format!("read {}: {e}", claims.display()))?;
  let mut cur_proof =
    fs::read(proof).map_err(|e| format!("read {}: {e}", proof.display()))?;
  let (_, mut cur_shape) =
    decode_input_auto_shape(&cur_vk, &cur_claims, &cur_proof)?;
  eprintln!(
    "[tiling2_size] inner proof loaded: vk={} B, claims={} B, proof={} B (shape max_log_arity={})",
    cur_vk.len(),
    cur_claims.len(),
    cur_proof.len(),
    cur_shape.max_log_arity,
  );

  // Run intermediate wide hops (hops 1 .. hop_count - 1).
  let inter_count = cli.hop_count - 1;
  for hop_idx in 0..inter_count {
    let hop_num = hop_idx + 1;
    let is_last_inter = hop_num == inter_count;
    let pkg_path = if hop_idx >= 1 {
      cli.hop2.as_ref().or(cli.hop1.as_ref()).expect("hop1 validated")
    } else {
      cli.hop1.as_ref().expect("hop1 validated")
    };
    let pkg_bytes = fs::read(pkg_path)
      .map_err(|e| format!("read {}: {e}", pkg_path.display()))?;
    let pkg = Package::decode(&pkg_bytes)?;
    let entry = detect_wide_entry(&pkg)?;
    let outer_fri = if is_last_inter { cli.intermediate_fri } else { None };
    let t0 = Instant::now();
    let wrapper = match outer_fri {
      Some(fri) => Wrapper::new_with_fri_and_entry(
        pkg,
        fri.commitment(),
        fri.fri(),
        OUTER_SHAPE_LIMITS,
        cli.device,
        entry,
      )?
      .with_spill_dir(cli.spill_dir.clone())?,
      None => {
        Wrapper::new_with_entry(pkg, Parameters::DEFAULT, cli.device, entry)?
          .with_spill_dir(cli.spill_dir.clone())?
      },
    };
    let vk_digest = *blake3::hash(&cur_vk).as_bytes();
    let input = compress_wrap::Input::from_bytes_with_shape(
      &cur_vk,
      vk_digest,
      &cur_claims,
      &cur_proof,
      cur_shape,
    )
    .map_err(|e| format!("hop {hop_num} input decode: {e}"))?;
    let executed = wrapper
      .execute_allowing(&input, native_execute, allow_interpreter)
      .map_err(|e| format!("hop {hop_num} execute: {e}"))?;
    let layout = wrapper.plan_layout(&executed, 0)?;
    let proven = wrapper
      .prove_normalized(executed, &layout)
      .map_err(|e| format!("hop {hop_num} prove: {e}"))?;
    let elapsed = t0.elapsed().as_secs_f64();
    let fri_label = match outer_fri {
      Some(f) => format!(
        "lb={},q={},qpow={},mla={},lfp={}",
        f.log_blowup,
        f.num_queries,
        f.query_proof_of_work_bits,
        f.max_log_arity,
        f.log_final_poly_len
      ),
      None => "binary(lb=2)".to_owned(),
    };
    eprintln!(
      "[tiling2_size] hop {hop_num}/{inter_count} ({entry}, {fri_label}): {elapsed:.2}s -> vk={} B, claims={} B, proof={} B",
      proven.key.len(),
      proven.claims.len(),
      proven.proof.len(),
    );
    let hop_dir = cli.out_dir.join(format!("hop{hop_num}"));
    fs::create_dir_all(&hop_dir)
      .map_err(|e| format!("create {}: {e}", hop_dir.display()))?;
    fs::write(hop_dir.join("root-vk.bin"), &proven.key)
      .map_err(|e| format!("write hop{hop_num} vk: {e}"))?;
    fs::write(hop_dir.join("root-claims.bin"), &proven.claims)
      .map_err(|e| format!("write hop{hop_num} claims: {e}"))?;
    fs::write(hop_dir.join("root-proof.bin"), &proven.proof)
      .map_err(|e| format!("write hop{hop_num} proof: {e}"))?;

    cur_vk = proven.key;
    cur_claims = proven.claims;
    cur_proof = proven.proof;
    cur_shape = if outer_fri.is_some() {
      OUTER_SHAPE_LIMITS
    } else {
      ShapeLimits::BINARY
    };
    drop(wrapper);
    #[cfg(feature = "cuda")]
    multi_stark::cuda::release_device_memory();
  }

  Ok((cur_vk, cur_claims, cur_proof))
}

fn run(
  native_execute: Option<compress_wrap::ExecuteHook>,
) -> Result<(), String> {
  let cli = parse_args()?;
  let allow_interpreter =
    cli.allow_interpreter || compress_wrap::interpreter_allowed();
  if native_execute.is_some() && allow_interpreter {
    return Err("tiling2_size_native requires generated kernels; use tiling2_size for explicit interpreter comparisons".into());
  }
  fs::create_dir_all(&cli.out_dir)
    .map_err(|e| format!("create {}: {e}", cli.out_dir.display()))?;

  let input = match &cli.input {
    Input::Root { vk, claims, proof } => {
      let (vk, claims, proof) =
        load_root(&cli, vk, claims, proof, native_execute, allow_interpreter)?;
      Input::Root { vk, claims, proof }
    },
    Input::Invocation(path) => {
      Input::Invocation(stark_verifier::Invocation::load(path)?)
    },
  };
  let t_narrow = Instant::now();
  // Execute narrow.ixa on the final inner proof and measure exact trace rows.
  let narrow_bytes = fs::read(&cli.narrow)
    .map_err(|e| format!("read {}: {e}", cli.narrow.display()))?;
  let narrow_blake3 = blake3::hash(&narrow_bytes).to_hex().to_string();
  let narrow_abs = std::path::absolute(&cli.narrow)
    .map_err(|e| format!("resolve {}: {e}", cli.narrow.display()))?;
  let pkg = Package::decode(&narrow_bytes)?;
  let (raw_prog, trace_art) = pkg.traced()?;
  let mut program = raw_prog.check_field::<Val>()?;
  program.track_depth(&trace_art)?;
  let program = Arc::new(program);
  let plan = Arc::new(TracePlan::<NativeField<Val>>::new(
    Arc::clone(&program),
    trace_art,
  )?);
  let (entry_name, args, prepared) = match input {
    Input::Root { vk, claims, proof } => {
      let entry = AiurEntrypoint::detect(&program)?;
      let args = entry
        .args(blake3::hash(&vk).as_bytes(), blake3::hash(&claims).as_bytes());
      let advice =
        stark_verifier::advice(program.field(), &vk, &claims, &proof)?;
      (
        entry.name().to_owned(),
        args,
        stark_verifier::prepare_advice(&program, &advice)?,
      )
    },
    Input::Invocation(invocation) => {
      let args = program.field().decode(&invocation.args)?;
      (
        invocation.entry,
        args,
        stark_verifier::prepare(&program, &invocation.streams)?,
      )
    },
  };
  let record = compress_wrap::execute_entry(
    &program,
    &prepared,
    &entry_name,
    args.clone(),
    native_execute,
    allow_interpreter,
  )
  .map_err(|e| format!("narrow execution (`{entry_name}`) failed: {e}"))?;
  drop(prepared);
  if !record.output.is_empty() {
    return Err("narrow execution returned a non-unit value".into());
  }
  let trace = plan.generate(&record, &entry_name, &args, false)?;
  eprintln!(
    "[tiling2_size] narrow `{}` executed + generated in {:.2}s ({} total chips)",
    &entry_name,
    t_narrow.elapsed().as_secs_f64(),
    trace.matrices.len(),
  );

  // Collect active chip counts (always keeping `entry`, plus inactive chips
  // when `--include-inactive-cap > 0`) and ROM widths.
  let chips_meta = &plan.artifact().chips;
  let mut chip_stats: Vec<(String, usize, usize)> = Vec::new();
  let mut active_indices: Vec<usize> = Vec::new();
  for (i, m) in trace.matrices.iter().enumerate() {
    let is_entry = m.chip == entry_name;
    let include_inactive =
      cli.include_inactive_cap > 0 && plan.callable_id(&m.chip).is_some();
    if m.unpadded_height > 0 || is_entry || include_inactive {
      let width = chips_meta.get(i).map_or(m.width, |c| c.width);
      chip_stats.push((m.chip.clone(), m.unpadded_height, width));
      active_indices.push(i);
    }
  }
  // Put entry first so `circuits[0]` matches `entry`.
  if let Some(pos) = chip_stats.iter().position(|(n, _, _)| n == &entry_name) {
    chip_stats.swap(0, pos);
    active_indices.swap(0, pos);
  }

  let mem_counts: BTreeMap<usize, usize> =
    record.memory.width_counts().collect();
  let mut referenced_widths: BTreeSet<usize> = BTreeSet::new();
  for &idx in &active_indices {
    if let Some(chip) = chips_meta.get(idx) {
      for mem in &chip.memory {
        referenced_widths.insert(mem.values.len());
      }
    }
  }
  for (&w, &cnt) in &mem_counts {
    if cnt > 0 {
      referenced_widths.insert(w);
    }
  }
  let roms: Vec<(usize, usize)> = referenced_widths
    .iter()
    .map(|&w| {
      let rows = mem_counts.get(&w).copied().unwrap_or(0);
      let cap = if rows == 0 && cli.include_inactive_cap > 0 {
        cli.include_inactive_cap
      } else {
        apply_headroom(rows, cli.headroom_pct)
      };
      (w, cap)
    })
    .collect();

  // Option C: all selected chips in `circuits`, no `wide`.
  let cap_for = |rows: usize| -> usize {
    if rows == 0 && cli.include_inactive_cap > 0 {
      cli.include_inactive_cap
    } else {
      apply_headroom(rows, cli.headroom_pct)
    }
  };
  let optc_circuits: Vec<(String, usize)> =
    chip_stats.iter().map(|(name, rows, _)| (name.clone(), cap_for(*rows))).collect();

  // Option B: move configured `wide_chip` name(s) out of `circuits` into `wide`.
  let wide_set: BTreeSet<&str> =
    cli.wide_chip.split(',').map(str::trim).filter(|s| !s.is_empty()).collect();
  let mut optb_circuits: Vec<(String, usize)> = Vec::new();
  let mut optb_wide: Vec<(String, usize)> = Vec::new();
  for (name, rows, _) in &chip_stats {
    let cap = cap_for(*rows);
    if wide_set.contains(name.as_str()) {
      optb_wide.push((name.clone(), cap));
    } else {
      optb_circuits.push((name.clone(), cap));
    }
  }
  let unmatched_wide: Vec<(String, &'static str)> = wide_set
    .iter()
    .filter(|w| !chip_stats.iter().any(|(n, _, _)| n == *w))
    .map(|w| {
      let why = if trace.matrices.iter().any(|m| m.chip == *w) {
        "inactive in this execution"
      } else {
        "no such chip in the artifact"
      };
      ((*w).to_owned(), why)
    })
    .collect();
  for (w, why) in &unmatched_wide {
    eprintln!(
      "[tiling2_size] WARNING: --wide-chip `{w}` matches no active chip ({why}); \
       it is NOT laid out wide"
    );
  }
  if !unmatched_wide.is_empty() && optb_wide.is_empty() {
    eprintln!(
      "[tiling2_size] WARNING: Option B has NO wide units: every --wide-chip name missed"
    );
  }

  // Real narrow places from `lower2` template rows: rows per shard of the
  // place matrix, `Σ ceil(cap / shards) · template rows` over narrow chips.
  let real_places = match &cli.template_rows {
    None => None,
    Some(path) => {
      let (rows, w, compact) = read_template_rows(path)?;
      if w != cli.width {
        return Err(format!(
          "--template-rows layout has width {w}, sizing uses {}",
          cli.width
        ));
      }
      if compact != cli.compact_carries {
        return Err(format!(
          "--template-rows layout has compact_carries {compact}, sizing uses {}",
          cli.compact_carries
        ));
      }
      let places = |circuits: &[(String, usize)]| -> Result<usize, String> {
        let missing: Vec<&str> = circuits
          .iter()
          .filter(|(n, _)| !rows.contains_key(n))
          .map(|(n, _)| n.as_str())
          .collect();
        if !missing.is_empty() {
          return Err(format!(
            "--template-rows layout lacks {} chip(s): {}",
            missing.len(),
            missing.join(", ")
          ));
        }
        Ok(
          circuits
            .iter()
            .map(|(n, cap)| cap.div_ceil(cli.shards) * rows[n])
            .sum(),
        )
      };
      Some((places(&optc_circuits)?, places(&optb_circuits)?))
    },
  };

  let meta = Input2Meta {
    artifact_abs: &narrow_abs,
    artifact_blake3: &narrow_blake3,
    width: cli.width,
    shards: cli.shards,
    entry_name: &entry_name,
    compact_carries: cli.compact_carries,
  };
  let optc_doc = build_input2_json(&meta, &optc_circuits, &roms, &[]);
  let optb_doc = build_input2_json(&meta, &optb_circuits, &roms, &optb_wide);

  let optc_path = cli.out_dir.join("outer-optc.input.json");
  let optb_path = cli.out_dir.join("outer-optb.input.json");
  fs::write(
    &optc_path,
    serde_json::to_string_pretty(&optc_doc)
      .map_err(|e| format!("serialize optc: {e}"))?,
  )
  .map_err(|e| format!("write {}: {e}", optc_path.display()))?;
  fs::write(
    &optb_path,
    serde_json::to_string_pretty(&optb_doc)
      .map_err(|e| format!("serialize optb: {e}"))?,
  )
  .map_err(|e| format!("write {}: {e}", optb_path.display()))?;

  // Print concise summary + top 10 hottest chips and rough tiled row estimates.
  let total_exec_rows: usize = chip_stats.iter().map(|(_, r, _)| *r).sum();
  let rom_rows_total: usize =
    roms.iter().map(|(w, cap)| cap.saturating_mul(w.div_ceil(cli.width))).sum();
  let est_optc_rows: usize = chip_stats
    .iter()
    .map(|(_, rows, w)| {
      apply_headroom(*rows, cli.headroom_pct)
        .saturating_mul(w.div_ceil(cli.width).max(1))
    })
    .sum::<usize>()
    .saturating_add(rom_rows_total);
  let est_optb_narrow_rows: usize = chip_stats
    .iter()
    .filter(|(n, _, _)| !wide_set.contains(n.as_str()))
    .map(|(_, rows, w)| {
      apply_headroom(*rows, cli.headroom_pct)
        .saturating_mul(w.div_ceil(cli.width).max(1))
    })
    .sum::<usize>()
    .saturating_add(rom_rows_total);
  let wide_rows: usize = optb_wide.iter().map(|(_, cap)| *cap).sum();
  match real_places {
    Some((c, b)) => eprintln!(
      "[tiling2_size] real places per shard (lower2 templates): Option C {c} (2^{}), \
       Option B {b} (2^{}); x{} shards = {} / {} narrow rows in total",
      ceil_log2(c),
      ceil_log2(b),
      cli.shards,
      c.saturating_mul(cli.shards),
      b.saturating_mul(cli.shards),
    ),
    None => eprintln!(
      "[tiling2_size] WARNING: the `est` figures below are a ceil(width/{})-per-row \
       proxy summed over ALL shards; real lower2 templates take several rows per \
       instance (measured 6-16x the proxy). Pass --template-rows <layout.json> \
       from a probe export for real places per shard.",
      cli.width
    ),
  }

  let mut by_work: Vec<(String, usize, usize, usize)> = chip_stats
    .iter()
    .map(|(n, r, w)| (n.clone(), *r, *w, r.saturating_mul(*w)))
    .collect();
  by_work.sort_by_key(|a| std::cmp::Reverse(a.3));

  eprintln!(
    "[tiling2_size] active chips: {}/{} (total exec rows: {}, ROM widths: {}, ROM tiled est: {})",
    chip_stats.len(),
    trace.matrices.len(),
    total_exec_rows,
    roms.len(),
    rom_rows_total,
  );
  eprintln!(
    "[tiling2_size] Option C ({}): {} narrow chips, est tiled rows ~{} (log2 ~{})",
    optc_path.display(),
    optc_circuits.len(),
    est_optc_rows,
    ceil_log2(est_optc_rows),
  );
  eprintln!(
    "[tiling2_size] Option B ({}): {} narrow + {} wide (`{}` cap {}), est narrow rows ~{} (log2 ~{}), wide log2 {}",
    optb_path.display(),
    optb_circuits.len(),
    optb_wide.len(),
    cli.wide_chip,
    wide_rows,
    est_optb_narrow_rows,
    ceil_log2(est_optb_narrow_rows),
    ceil_log2(wide_rows),
  );
  eprintln!("[tiling2_size] top 10 chips by rows*width:");
  for (name, rows, w, work) in by_work.iter().take(10) {
    eprintln!("  {name:44} rows={rows:>8} width={w:>4} cells={work:>10}");
  }

  let report = json!({
    "narrow_artifact": narrow_abs,
    "narrow_blake3": narrow_blake3,
    "entrypoint": entry_name,
    "hop_count": cli.hop_count,
    "width": cli.width,
    "shards": cli.shards,
    "headroom_pct": cli.headroom_pct,
    "total_chips": trace.matrices.len(),
    "active_chips": chip_stats.len(),
    "total_exec_rows": total_exec_rows,
    "rom_capacities": roms,
    "optc_path": optc_path,
    "optc_est_tiled_rows": est_optc_rows,
    "est_note": "optc/optb est fields are a ceil(width/W) proxy summed over all shards, not lower2 places",
    "real_places_per_shard_optc": real_places.map(|p| p.0),
    "real_places_per_shard_optb": real_places.map(|p| p.1),
    "compact_carries": cli.compact_carries,
    "unmatched_wide_chips": unmatched_wide.iter().map(|(w, why)| json!({"chip": w, "reason": why})).collect::<Vec<_>>(),
    "optc_est_log2": ceil_log2(est_optc_rows),
    "optb_path": optb_path,
    "optb_wide": optb_wide,
    "optb_est_narrow_rows": est_optb_narrow_rows,
    "optb_est_narrow_log2": ceil_log2(est_optb_narrow_rows),
    "top_chips": by_work.iter().take(15).map(|(n, r, w, c)| json!({
      "chip": n, "rows": r, "width": w, "cells": c
    })).collect::<Vec<_>>(),
    "all_chips": chip_stats.iter().zip(&active_indices).map(|((n, r, w), i)| json!({
      "chip": n, "index": i, "rows": r, "width": w
    })).collect::<Vec<_>>(),
  });
  let report_path = cli.out_dir.join("sizing-report.json");
  fs::write(
    &report_path,
    serde_json::to_string_pretty(&report)
      .map_err(|e| format!("serialize report: {e}"))?,
  )
  .map_err(|e| format!("write {}: {e}", report_path.display()))?;

  if let Some(t2) = &cli.prove_tiling2 {
    let t_prove = Instant::now();
    let layout_bytes = fs::read(&t2.layout_json)
      .map_err(|e| format!("read {}: {e}", t2.layout_json.display()))?;
    let fixed_bytes = fs::read(&t2.fixed_bin)
      .map_err(|e| format!("read {}: {e}", t2.fixed_bin.display()))?;
    let tables_bytes = match &t2.tables_bin {
      Some(p) => {
        Some(fs::read(p).map_err(|e| format!("read {}: {e}", p.display()))?)
      },
      None => None,
    };
    let read_s = t_prove.elapsed().as_secs_f64();
    let layout = Tiling2Layout::parse(&layout_bytes)?;
    drop(layout_bytes);
    if let Some(pin) = layout.artifact_blake3()
      && !pin.eq_ignore_ascii_case(&narrow_blake3)
    {
      return Err(format!(
        "tiling2 layout artifact_blake3 {pin} disagrees with narrow artifact {narrow_blake3}"
      ));
    }
    let fixed = Tiling2FixedMatrices::load(
      &layout,
      &fixed_bytes,
      tables_bytes.as_deref(),
    )?;
    drop(fixed_bytes);
    drop(tables_bytes);
    let load_s = t_prove.elapsed().as_secs_f64();
    let backend_cfg = Tiling2OuterConfig {
      mode: ShrinkMode::Stark128,
      params: t2.params,
      lookup_group_size: cli.lookup_group_size,
      device: cli.device,
      spill_dir: cli.spill_dir.clone(),
      prover_cache_dir: cli.prover_cache_dir.clone(),
      keep_prover_key: true,
      enforce_security_floor: true,
      stage_1_pinning: !cli.unpinned_outer,
    };
    let mut backend = Tiling2OuterBackend::new(layout, fixed, backend_cfg)?;
    let backend_s = t_prove.elapsed().as_secs_f64();
    let claim_shape = backend.layout().claim_shape()?;
    let vk_bytes = backend.verifying_key_bytes()?;
    let public_args = plan.public_args(&record, &entry_name, &args)?;
    let wide_claim =
      plan.public_claim(&entry_name, &public_args, &record.output)?;
    let (packed_traces, packed_claims) =
      backend.pack_witness(&plan, &record, &trace, &wide_claim)?;
    drop(trace);
    drop(record);
    let pack_s = t_prove.elapsed().as_secs_f64();
    eprintln!(
      "[tiling2_size] setup: read {read_s:.1}s, parse+load {:.1}s, backend {:.1}s, pack witness {:.1}s",
      load_s - read_s,
      backend_s - load_s,
      pack_s - backend_s,
    );
    let expected_narrow_claims = claim_shape.encode_claims(&args)?;
    if packed_claims != expected_narrow_claims {
      return Err(
        "tiling2 packed narrow claims disagree with deterministic Tiling2ClaimShape"
          .into(),
      );
    }
    let (narrow_claims, proof_bytes) = if cli.unpinned_outer {
      let (nc, proof, _dims) =
        backend.prove_packed(packed_traces, packed_claims, true)?;
      let (compact_bytes, breakdown) = backend.encode_proof(&proof)?;
      eprintln!("[tiling2_size] compact-v1 breakdown: {breakdown:?}");
      let t_verify = Instant::now();
      let (decoded, _active) = backend.decode_proof(&compact_bytes)?;
      backend.verify_claims(&nc, &decoded)?;
      eprintln!(
        "[tiling2_size] compact-v1 proof decoded and verified in {:.2}s",
        t_verify.elapsed().as_secs_f64()
      );
      (nc, compact_bytes)
    } else {
      let (nc, batch, _) =
        backend.prove_batch_packed(packed_traces, packed_claims, true)?;
      let raw = batch
        .to_bytes()
        .map_err(|e| format!("serialize tiling2 proof: {e}"))?;
      (nc, raw)
    };
    let claims_bytes = stark_verifier::claims_bytes(&narrow_claims);
    fs::write(cli.out_dir.join("root-vk.bin"), &vk_bytes)
      .map_err(|e| format!("write root-vk.bin: {e}"))?;
    fs::write(cli.out_dir.join("root-claims.bin"), &claims_bytes)
      .map_err(|e| format!("write root-claims.bin: {e}"))?;
    fs::write(cli.out_dir.join("root-proof.bin"), &proof_bytes)
      .map_err(|e| format!("write root-proof.bin: {e}"))?;
    eprintln!(
      "[tiling2_size] proved tiling2 hop (lb={}, q={}, qpow={}, mla={}, lfp={}, stage_1_pinning={}) in {:.2}s -> vk={} B, claims={} B, proof={} B",
      t2.params.log_blowup,
      t2.params.num_queries,
      t2.params.query_proof_of_work_bits,
      t2.params.max_log_arity,
      t2.params.log_final_poly_len,
      !cli.unpinned_outer,
      t_prove.elapsed().as_secs_f64(),
      vk_bytes.len(),
      claims_bytes.len(),
      proof_bytes.len(),
    );
    drop(backend);
    #[cfg(feature = "cuda")]
    multi_stark::cuda::release_device_memory();
  }

  println!("{}", serde_json::to_string(&report).unwrap_or_default());
  Ok(())
}

/// Runs the tool with `native_execute` as the native executor of every hop
/// and of the narrow program.
pub(crate) fn main_with(native_execute: Option<compress_wrap::ExecuteHook>) {
  if let Err(err) = run(native_execute) {
    eprintln!("error: {err}");
    std::process::exit(1);
  }
}

fn main() {
  main_with(None);
}
