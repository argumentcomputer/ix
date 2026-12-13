//! Legacy pairing compression stages (`ix_proof_compression::aiur_backend::stages`)
//! in the `ix` process, with the Lean exporters linked into it.
//!
//! **Legacy pairing disclaimer (unsupported in production):** These BN254
//! (`~100`b classical exTNFS / `0`b PQ) and BLS12-381 (`~113.4`b classical
//! limited by Cheon's attack on Filecoin `challenge_19` `2^28` setup — **not**
//! 128-bit — and `0`b PQ) KZG/PLONK stages are retained only for academic
//! demonstration under `ix legacy` and refused by `ix verify` unless
//! `--allow-legacy` is passed. Production compression uses transparent
//! Endpoint 1 STARK shrinking (`ix compress --stark` / `--stark-zk`). See
//! `docs/legacy-pairing.md`.
//!
//! The stages never call into Lean: Lean serves export requests by polling
//! `rs_stages_next_export` from its own task and answering with
//! `rs_stages_complete_export`, while `rs_stages_run` blocks the calling
//! thread until every stage has ended. All Lean arguments are borrowed and
//! copied before the call returns.
use ix_proof_compression::aiur_backend::{
  l3_verifier::{L3VerifierBundle, verify_l3_proof_with_options},
  stages::{
    Manifest, Options, Stages,
    exports::{Broker, Exports, Kind, Runner},
  },
};
use lean_ffi::object::{
  ExternalClass, LeanBorrowed, LeanByteArray, LeanExternal, LeanIOResult,
  LeanOwned, LeanString,
};
use serde_json::Value;
use std::{
  path::{Path, PathBuf},
  sync::{Arc, LazyLock},
};

pub(crate) struct StagesHandle {
  stages: Stages,
  broker: Arc<Broker>,
}

static STAGES_CLASS: LazyLock<ExternalClass> =
  LazyLock::new(crate::register_external::<StagesHandle>);

fn io<T: Into<LeanOwned>>(
  f: impl FnOnce() -> Result<T, String>,
) -> LeanIOResult<LeanOwned> {
  match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
    Ok(Ok(value)) => LeanIOResult::ok(value),
    Ok(Err(error)) => LeanIOResult::error_string(&error),
    Err(_) => LeanIOResult::error_string("the compression stages panicked"),
  }
}

/// BLAKE3 of this process's executable: the identity of the exporters
/// linked into it.
fn own_executable_id() -> Result<[u8; 32], String> {
  let path = std::fs::read_link("/proc/self/exe").map_err(|e| e.to_string())?;
  let mut hasher = blake3::Hasher::new();
  hasher
    .update_mmap_rayon(&path)
    .map_err(|e| format!("{}: {e}", path.display()))?;
  Ok(*hasher.finalize().as_bytes())
}

/// Per-kind exporter ids from `options.exporter_trace`: the Lake trace hash
/// (`depHash`) of each linked exporter's module, which `ix` records when it
/// is compiled. `None` unless both kinds have one.
fn trace_ids(options: &Value) -> Option<[(Kind, [u8; 32]); 2]> {
  let id = |kind: Kind| {
    let hash = options["exporter_trace"][kind.name()].as_str()?;
    if hash.is_empty() {
      return None;
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ix/aiur-stages-exporter/lake-trace/v1\0");
    hasher.update(kind.name().as_bytes());
    hasher.update(&[0]);
    hasher.update(hash.as_bytes());
    Some((kind, *hasher.finalize().as_bytes()))
  };
  Some([id(Kind::Wide)?, id(Kind::Tiling2)?])
}

fn open(
  manifest_path: &str,
  pin: &str,
  options: &str,
) -> Result<StagesHandle, String> {
  let _ = tracing_subscriber::fmt()
    .with_env_filter(
      tracing_subscriber::EnvFilter::try_from_default_env()
        .unwrap_or_else(|_error| "info".into()),
    )
    .with_writer(std::io::stderr)
    .try_init();
  let options: Value =
    serde_json::from_str(options).map_err(|e| e.to_string())?;
  let manifest_path =
    std::path::absolute(manifest_path).map_err(|e| e.to_string())?;
  let bytes = std::fs::read(&manifest_path)
    .map_err(|e| format!("{}: {e}", manifest_path.display()))?;
  let base = manifest_path.parent().unwrap_or(Path::new(".")).to_path_buf();
  let manifest = Manifest::new(&bytes, pin, &base)?;
  let cache = match options["cache"].as_str() {
    Some(dir) => PathBuf::from(dir),
    None => manifest.path(&manifest.value["cache"])?,
  };
  let broker = Arc::new(Broker::default());
  let runner = Runner::Broker(Arc::clone(&broker));
  let exports = match (options["exporter_id"].as_str(), trace_ids(&options)) {
    (Some(hex), _) if hex != "self" => Exports::new(
      &cache,
      runner,
      Some(*blake3::Hash::from_hex(hex).map_err(|e| e.to_string())?.as_bytes()),
    )?,
    (None, Some(ids)) => Exports::with_ids(&cache, runner, ids)?,
    _ => {
      if options["exporter_id"].is_null() {
        eprintln!(
          "[stages] no Lake trace for the linked exporters; the export cache \
           is keyed by this executable's digest"
        );
      }
      Exports::new(&cache, runner, Some(own_executable_id()?))?
    },
  };
  let memory_gb = options["memory_gb"]
    .as_f64()
    .or_else(|| manifest.value["memory_gb"].as_f64())
    .ok_or("no memory budget (options or manifest memory_gb)")?;
  let options = Options {
    root_dir: PathBuf::from(options["root_dir"].as_str().ok_or("root_dir")?),
    out: PathBuf::from(options["out"].as_str().ok_or("out")?),
    memory_gb,
    gpu_lock: options["gpu_lock"].as_bool().unwrap_or(true),
    native_execute: Some(ix_prover::try_execute_native),
    allow_interpreter: false,
  };
  let stages = Stages::open(manifest, exports, &options)?;
  Ok(StagesHandle { stages, broker })
}

/// `Stages.checkManifest (manifest pin : @& String) : IO String`
/// Validates the manifest BLAKE3 pin, format, curve, and stage graph before
/// any output directory is created or modified. Returns the manifest's curve
/// (`"bn254"` or `"bls12-381"`).
#[unsafe(no_mangle)]
extern "C" fn rs_stages_check_manifest(
  manifest: LeanString<LeanBorrowed<'_>>,
  pin: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let (manifest_path, pin) = (manifest.to_string(), pin.to_string());
  io(|| {
    let manifest_path =
      std::path::absolute(&manifest_path).map_err(|e| e.to_string())?;
    let bytes = std::fs::read(&manifest_path)
      .map_err(|e| format!("{}: {e}", manifest_path.display()))?;
    let base = manifest_path.parent().unwrap_or(Path::new("."));
    let parsed = Manifest::new(&bytes, &pin, base)?;
    Ok(LeanString::new(parsed.curve()?.as_str()))
  })
}

/// `Stages.open (manifest pin options : @& String) : IO Stages`
#[unsafe(no_mangle)]
extern "C" fn rs_stages_open(
  manifest: LeanString<LeanBorrowed<'_>>,
  pin: LeanString<LeanBorrowed<'_>>,
  options: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let (manifest, pin, options) =
    (manifest.to_string(), pin.to_string(), options.to_string());
  io(|| {
    let handle = open(&manifest, &pin, &options)?;
    Ok(LeanExternal::alloc(&STAGES_CLASS, handle))
  })
}

/// `Stages.nextExport (l : @& Stages) : IO String`: blocks until a stage
/// needs an export; `id\tkind\tdir`, or empty once the run has ended.
#[unsafe(no_mangle)]
extern "C" fn rs_stages_next_export(
  handle: LeanExternal<StagesHandle, LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let broker = Arc::clone(&handle.get().broker);
  io(move || {
    Ok(LeanString::new(&match broker.next() {
      None => String::new(),
      Some(request) => format!(
        "{}\t{}\t{}",
        request.id,
        request.kind.name(),
        request.dir.display()
      ),
    }))
  })
}

/// `Stages.completeExport (l : @& Stages) (id : UInt64) (error : @& String)
/// : IO Unit`: the answer to request `id` (empty `error`: success).
#[unsafe(no_mangle)]
extern "C" fn rs_stages_complete_export(
  handle: LeanExternal<StagesHandle, LeanBorrowed<'_>>,
  id: u64,
  error: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let error = error.to_string();
  let broker = Arc::clone(&handle.get().broker);
  io(move || {
    broker.complete(id, if error.is_empty() { Ok(()) } else { Err(error) });
    Ok(LeanOwned::box_usize(0))
  })
}

/// `Stages.run (l : @& Stages) : IO String`: proves every stage; the run
/// summary (JSON). The export server's loop ends when this returns.
#[unsafe(no_mangle)]
extern "C" fn rs_stages_run(
  handle: LeanExternal<StagesHandle, LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  let handle = handle.get();
  io(|| {
    let result = handle.stages.run();
    handle.broker.close();
    let (_, summary) = result?;
    Ok(LeanString::new(
      &serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?,
    ))
  })
}

fn verify_l3_bundle_file(
  proof: &[u8],
  claim: &[u8],
  bundle_path: &str,
  bundle_pin: &str,
  allow_development: bool,
) -> Result<String, String> {
  let pins =
    L3VerifierBundle::from_pinned_file(Path::new(bundle_path), bundle_pin)?;
  let setup =
    verify_l3_proof_with_options(claim, proof, &pins, allow_development)?;
  Ok(format!("{}\t{}", pins.curve.as_str(), setup.label()))
}

/// Verify an Aiur L3 proof envelope (`IXL3BN1\0` / `IXL3BL1\0`) against
/// serialized `claim` bytes and an independently BLAKE3-pinned `ix-l3-verifier-v1`
/// bundle file. Returns `"<curve>\t<setup>"`.
#[unsafe(no_mangle)]
extern "C" fn rs_l3_verify_bundle(
  proof: LeanByteArray<LeanBorrowed<'_>>,
  claim: LeanByteArray<LeanBorrowed<'_>>,
  bundle_path: LeanString<LeanBorrowed<'_>>,
  bundle_pin: LeanString<LeanBorrowed<'_>>,
  allow_development: bool,
) -> LeanIOResult<LeanOwned> {
  let proof = proof.as_bytes().to_vec();
  let claim = claim.as_bytes().to_vec();
  let bundle_path = bundle_path.to_string();
  let bundle_pin = bundle_pin.to_string();
  io(move || {
    let info = verify_l3_bundle_file(
      &proof,
      &claim,
      &bundle_path,
      &bundle_pin,
      allow_development,
    )?;
    Ok(LeanString::new(&info))
  })
}

#[cfg(test)]
mod tests {
  use super::*;
  use ix_proof_compression::aiur_backend::l3_verifier::{
    L3_BLS12_381_PROOF_TAG, L3_BN254_PROOF_TAG, L3_PROOF_FAMILY_PREFIX,
    L3ProofEnvelope, L3VerifierPins,
  };
  use ix_proof_compression::{
    aiur_backend::compress_gl::WrapPolicy,
    kzg::setup::SetupClass,
    kzg::{Curve, KzgCurve, curve::Bn254},
  };
  use sha2::{Digest, Sha256};

  #[test]
  fn ixon_and_proof_compression_l3_tags_match() {
    assert_eq!(ixon::proof::L3_PROOF_FAMILY_PREFIX, L3_PROOF_FAMILY_PREFIX);
    assert_eq!(ixon::proof::L3_BN254_PROOF_TAG, L3_BN254_PROOF_TAG);
    assert_eq!(ixon::proof::L3_BLS12_381_PROOF_TAG, L3_BLS12_381_PROOF_TAG);
  }

  #[test]
  fn ffi_l3_bundle_refuses_unpinned_and_dev_keys_without_opt_in() {
    use ix_proof_compression::aiur_backend::plonk::{
      native::{
        PlonkAccelerator, ScsBuilder, ScsFile, WireHint,
        scs_file::{PackedGate, SEL_L, SEL_M, SEL_O, SEL_R},
        setup,
      },
      scs::Table,
    };
    use ix_proof_compression::kzg::Srs;

    let tmp = std::env::temp_dir().join(format!(
      "ix-ffi-l3-test-{}-{}",
      std::process::id(),
      std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos()
    ));
    std::fs::create_dir_all(&tmp).unwrap();
    let srs = Srs::<Bn254>::unsafe_dev_setup(16, b"ffi-l3-dev-test");
    let builder = ScsBuilder::<Bn254> {
      publics: 2,
      wires: 5,
      pre: 1,
      gamma: 3,
      beta: 4,
      outputs: vec![],
      coeffs: vec![Bn254::FR_ONE, Bn254::FR_NEG_ONE],
      gates: vec![
        PackedGate {
          a: 0,
          b: 1,
          c: 2,
          sel: SEL_L | SEL_R | SEL_O,
          alpha_id: 0,
          beta_id: 0,
          omega_id: 1,
          qc: 0,
        },
        PackedGate {
          a: 3,
          b: 2,
          c: 4,
          sel: SEL_M | SEL_O,
          alpha_id: 0,
          beta_id: 0,
          omega_id: 1,
          qc: 0,
        },
      ],
      commits: vec![2],
      hints: vec![
        WireHint::Input,
        WireHint::Input,
        WireHint::Input,
        WireHint::Challenge,
        WireHint::Solve { gate: 1 },
      ],
      tables: vec![
        Table { name: "root".into(), cell_base: 0, rows: 1, width: 2 },
        Table { name: "witness".into(), cell_base: 2, rows: 1, width: 1 },
      ],
    };
    let scs = ScsFile::<Bn254>::parse(&builder.encode()).unwrap();
    let (_, vk_obj) =
      setup(&scs, &srs, &PlonkAccelerator::<Bn254>::cpu()).unwrap();
    let vk = vk_obj.to_bytes().unwrap();
    let vk_sha256: [u8; 32] = Sha256::digest(&vk).into();
    let anchors =
      Bn254::encode_plonk_anchors(&vk_obj.g1, &vk_obj.g2, &vk_obj.tau_g2);
    let pins = L3VerifierPins {
      curve: Curve::Bn254,
      setup: SetupClass::Development,
      root_vk_blake3: [0x11; 32],
      root_statement_prefix: [1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
      wrap_policy: WrapPolicy {
        artifact_blake3: "11".repeat(32),
        key_blake3: "22".repeat(32),
        layout_blake3: "33".repeat(32),
        claim_prefix: [1, 0],
      },
      terminal_vk_sha256: vk_sha256,
      terminal_vk: vk,
      anchors,
    };
    let bundle_bytes = serde_json::to_vec(&pins.to_bundle(None)).unwrap();
    let bundle_path = tmp.join("l3-verifier.json");
    std::fs::write(&bundle_path, &bundle_bytes).unwrap();
    let bundle_pin = blake3::hash(&bundle_bytes).to_hex().to_string();
    let env = L3ProofEnvelope {
      curve: Curve::Bn254,
      terminal_vk_sha256: vk_sha256,
      proof: vec![1, 2, 3, 4],
    }
    .encode()
    .unwrap();

    // Wrong pin refused.
    assert!(
      verify_l3_bundle_file(
        &env,
        b"claim",
        bundle_path.to_str().unwrap(),
        &"00".repeat(32),
        true
      )
      .is_err()
    );
    // Development bundle refused when allow_development = false.
    let err = verify_l3_bundle_file(
      &env,
      b"claim",
      bundle_path.to_str().unwrap(),
      &bundle_pin,
      false,
    )
    .unwrap_err();
    assert!(err.contains("development setup"), "unexpected error: {err}");
    let _ = std::fs::remove_dir_all(&tmp);
  }
}
