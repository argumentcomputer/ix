//! Pure Protocol `v7` + Option D2 (`WHIR-in-WHIR`, Option A `m_4 = 23`,
//! `F9 04` transparent `< 512,000 B` / `F9 05` ZOOK MSB ZK `< 560,000 B`)
//! bound `CertiWHIR` compression/verification FFI exports, Pure `v7` external
//! verifying-key validation (`rs_stark_key_validate_v7`), and fail-closed stubs
//! for retired Protocol `v6` (`IXSTARK6\0`) FFI symbols.
//!
//! All legacy unbound `v1` (`envelopeVersion = 1`) PCS-only stubs have been
//! removed: `rs_certiwhir_compress_v7`, `rs_certiwhir_compress_v7_diagnostic`,
//! and `rs_certiwhir_verify_v7` route exclusively through
//! `ix_prover::whir_d2::WhirD2Compressor::with_live_backend` (`Hop 3`
//! `PROG_VERIFY_BATCH_V7` + `Hop 4` `WhirVerAir`) and reject `v1` envelopes
//! fail-closed.

use ix_prover::{
  whir::{WhirDevice, WhirMode},
  whir_d2::{
    Digest64, Hop4Preset, WhirD2CompressConfig, WhirD2Compressor,
    WhirEnvelopeHeaderV2, fill_os_csprng_seed,
  },
};
use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use multi_stark::types::Val;
use stark_shrinker::v7::{
  V7_128_WIRE_HEADER, V7_128_ZK_WIRE_HEADER, check_cdhz25_params,
};
use stark_verifier::v7::{
  v7_claim_digest_64, v7_vk_b2m16_digest, v7_vk_from_bytes,
};

const RETIRED_V6_SHRINKER_ERR: &str =
  "Protocol v6 Endpoint 1 STARK shrinker (IXSTARK6) was retired in Ix 0.6.0; \
   use Pure Protocol v7 (F9 00 / F9 02)";

const RETIRED_V6_VK_ERR: &str =
  "Protocol v6 external verifying key validation (rs_stark_key_validate_v6) \
   was retired in Ix 0.6.0; use Pure Protocol v7 layout 8 (rs_stark_key_validate_v7)";

const GOLDILOCKS_P: u64 = 0xFFFF_FFFF_0000_0001;

const RETIRED_V6_PREFIXES: &[&[u8]] = &[
  b"IXSTARK6\0",
  b"IXAIUR2\0",
  b"IXAGGR2\0",
  &[0xF8, 0x00, 0x00, 0x06],
];

#[cfg(test)]
fn retired_v6_shrinker_result<T>() -> Result<T, String> {
  Err(RETIRED_V6_SHRINKER_ERR.into())
}

// ---------------------------------------------------------------------------
// Retired v6 FFI stubs (fail-closed; retained solely for link closure)
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_aiur(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  _hop1_artifact: LeanString<LeanBorrowed<'_>>,
  _hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  _inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  _inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  _inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  _is_zk: bool,
  _profile: u8,
  _has_device: bool,
  _device: u32,
  _wide_export_bin: LeanString<LeanBorrowed<'_>>,
  _wide_export_cache: LeanString<LeanBorrowed<'_>>,
  _spill_dir: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  _hop1_artifact: LeanString<LeanBorrowed<'_>>,
  _hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _wide_export_bin: LeanString<LeanBorrowed<'_>>,
  _wide_export_cache: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_inputs(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
  _hop1_artifact: LeanString<LeanBorrowed<'_>>,
  _hop1_layout_path: LeanString<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _wide_export_bin: LeanString<LeanBorrowed<'_>>,
  _wide_export_cache: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_aiur_pins(
  _outer_artifact: LeanString<LeanBorrowed<'_>>,
  _expected_outer_digest: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_shrink_aiur_tiling2(
  _bundle_dir: LeanString<LeanBorrowed<'_>>,
  _inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  _inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  _inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  _is_zk: bool,
  _profile: u8,
  _has_device: bool,
  _device: u32,
  _spill_dir: LeanString<LeanBorrowed<'_>>,
  _prover_cache_dir: LeanString<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_export_tiling2_pins(
  _bundle_dir: LeanString<LeanBorrowed<'_>>,
  _out_dir: LeanString<LeanBorrowed<'_>>,
  _has_device: bool,
  _device: u32,
  _prover_cache_dir: LeanString<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_tiling2_pinned(
  _outer_vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
  _expected_outer_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _meta_json: LeanString<LeanBorrowed<'_>>,
  _expected_outer_meta_digest: LeanByteArray<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_shrinker_verify_aiur_tiling2_pinned_inputs(
  _outer_vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
  _expected_outer_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _meta_json: LeanString<LeanBorrowed<'_>>,
  _expected_outer_meta_digest: LeanByteArray<LeanBorrowed<'_>>,
  _envelope: LeanByteArray<LeanBorrowed<'_>>,
  _expected_inner_vk_digest: LeanByteArray<LeanBorrowed<'_>>,
  _expected_claim_digest: LeanByteArray<LeanBorrowed<'_>>,
  _pins: LeanString<LeanBorrowed<'_>>,
  _dev_keys: bool,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_SHRINKER_ERR)
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_key_validate_v6(
  _vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  LeanIOResult::error_string(RETIRED_V6_VK_ERR)
}

// ---------------------------------------------------------------------------
// Pure Protocol v7 external verifying-key validator (`rs_stark_key_validate_v7`)
// ---------------------------------------------------------------------------

/// Validate a raw Pure Protocol `v7` (layout 8, `Fp^5`, `BLAKE2b-512`) external
/// verifying key on the host, enforcing strict `CDHZ25` contractive parameters
/// (rejecting retired `v6` layout `6`/`7` and `mla = 1`), full `System`
/// well-formedness & `vk_digest_64`, forbidden-`MEMSEG`, unsegmented-ROM, and
/// dynamic-VK lookup weight checks, and return its 64-byte `B2M16` digest.
pub(crate) fn validate_external_vk_v7(bytes: &[u8]) -> Result<[u8; 64], String> {
  if bytes.len() >= 2 {
    let ver = u16::from_le_bytes([bytes[0], bytes[1]]);
    if ver == 6 || ver == 7 {
      return Err(format!(
        "Protocol v6 (layout {ver}) verifying keys were retired in Ix 0.6.0; \
         Pure Protocol v7 requires layout 8 (Fp^5 + BLAKE2b-512)"
      ));
    }
  }
  let (system, params) = v7_vk_from_bytes(bytes)?;
  check_cdhz25_params(&params)?;
  if aiur::trace::stark::batch::has_forbidden_memseg(&system.circuits) {
    return Err(
      "external verifying key contains a forbidden MEMSEG = 16 lookup".into(),
    );
  }
  if aiur::trace::stark::batch::has_unsegmented_rom(&system.circuits) {
    return Err(
      "external verifying key contains an unsegmented ROM circuit \
       (unsupported by multi-shard in-circuit Aggregation::aggr_dynamic_link)"
        .into(),
    );
  }
  if aiur::trace::stark::batch::has_dynamic_vk_unsafe_weight(&system.circuits) {
    return Err(
      "external verifying key contains an unsafe CALL/ROM lookup weight shape \
       (excess per-row send sum, non-canonical pull, or multi-lane preprocessed pull)"
        .into(),
    );
  }
  Ok(v7_vk_b2m16_digest(bytes))
}

#[unsafe(no_mangle)]
extern "C" fn rs_stark_key_validate_v7(
  vk_bytes: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  match validate_external_vk_v7(vk_bytes.as_bytes()) {
    Ok(digest) => LeanIOResult::ok(LeanByteArray::from_bytes(&digest)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

// ---------------------------------------------------------------------------
// Bound Option D2 (`WHIR-in-WHIR`, `WhirEnvelopeHeaderV2`) FFI
// ---------------------------------------------------------------------------

fn read_u64_le(bytes: &[u8], pos: &mut usize) -> Result<u64, String> {
  let end = pos.checked_add(8).ok_or("offset overflow")?;
  if end > bytes.len() {
    return Err(format!("truncated bincode claims at offset {}", *pos));
  }
  let mut arr = [0u8; 8];
  arr.copy_from_slice(&bytes[*pos..end]);
  *pos = end;
  Ok(u64::from_le_bytes(arr))
}

/// Decode bincode `Vec<Vec<Val>>` claims bytes strictly (canonical Goldilocks
/// elements `< p`, exact EOF) and compute the canonical framed 64-byte claim
/// digest under `Blake2bDomain::V7Claim` (`"ix/v7/claim/dig\0"`), matching
/// `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64` and
/// `whir_prover::v7_claim_digest_64_from_claims`.
pub(crate) fn decode_bincode_claims(
  claims_bytes: &[u8],
) -> Result<(Vec<Vec<Val>>, [u8; 64]), String> {
  let mut pos = 0usize;
  let num_claims =
    usize::try_from(read_u64_le(claims_bytes, &mut pos)?).map_err(|_err| "claim count overflow")?;
  if num_claims > 65_536 {
    return Err(format!("claim count {num_claims} exceeds limit"));
  }
  let mut claims = Vec::with_capacity(num_claims);
  for _ in 0..num_claims {
    let row_len =
      usize::try_from(read_u64_le(claims_bytes, &mut pos)?).map_err(|_err| "claim len overflow")?;
    if row_len > 65_536 {
      return Err(format!("claim row length {row_len} exceeds limit"));
    }
    let mut row = Vec::with_capacity(row_len);
    for _ in 0..row_len {
      let w = read_u64_le(claims_bytes, &mut pos)?;
      if w >= GOLDILOCKS_P {
        return Err(format!("non-canonical Goldilocks claim word {w}"));
      }
      row.push(Val::new(w));
    }
    claims.push(row);
  }
  if pos != claims_bytes.len() {
    return Err(format!(
      "trailing {} bytes in bincode claims",
      claims_bytes.len() - pos
    ));
  }
  let digest = v7_claim_digest_64(&claims);
  Ok((claims, digest))
}

pub(crate) fn claim_digest_64_from_bincode(
  claims_bytes: &[u8],
) -> Result<[u8; 64], String> {
  Ok(decode_bincode_claims(claims_bytes)?.1)
}

fn bytes_to_digest64_words(bytes: &[u8; 64]) -> Digest64 {
  let mut out = [0u64; 8];
  for (k, slot) in out.iter_mut().enumerate() {
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&bytes[k * 8..(k + 1) * 8]);
    *slot = u64::from_le_bytes(arr);
  }
  out
}

fn fill_csprng_seed() -> Result<[u8; 32], String> {
  fill_os_csprng_seed()
}

/// Cryptographically verify an inner Pure Protocol `v7` (`F9 00` or raw /
/// `IXV7AG0\0` `V7BatchProof`) proof against `(inner_vk, inner_claims)` before
/// running Option D2 `Hop 3 -> Hop 4` compression. Refuses retired `v6`,
/// empty/forged, or non-canonical inner proofs fail-closed, returning the
/// canonical raw `V7BatchProof` bytes and its shard count (`1..=8`).
fn verify_inner_v7_proof_bytes(
  inner_vk: &[u8],
  inner_claims: &[u8],
  inner_proof: &[u8],
) -> Result<(Vec<u8>, usize), String> {
  if inner_proof.is_empty() {
    return Err("cannot compress empty Pure v7 proof".into());
  }
  if RETIRED_V6_PREFIXES.iter().any(|p| inner_proof.starts_with(p)) {
    return Err(RETIRED_V6_SHRINKER_ERR.into());
  }
  let (system, v7_params) = v7_vk_from_bytes(inner_vk)?;
  check_cdhz25_params(&v7_params)?;
  let (claims, claim_digest_64) = decode_bincode_claims(inner_claims)?;
  if claims.is_empty() {
    return Err("cannot compress Pure v7 proof with empty claims".into());
  }
  let (proof, raw_bytes) = if inner_proof.starts_with(&V7_128_WIRE_HEADER) {
    let (hdr, proof) = stark_shrinker::v7::decode_v7_envelope(inner_proof)?;
    if hdr.shrinker_vk_digest_64 != system.vk_digest_64 {
      return Err(
        "input Pure v7 envelope header vk_digest_64 disagrees with inner_vk"
          .into(),
      );
    }
    if hdr.claim_digest_64 != claim_digest_64 {
      return Err(
        "input Pure v7 envelope header claim_digest_64 disagrees with expected claims"
          .into(),
      );
    }
    if hdr.params != v7_params {
      return Err(
        "input Pure v7 envelope header FRI parameters disagree with inner_vk"
          .into(),
      );
    }
    let raw = inner_proof[stark_shrinker::v7::V7_HEADER_LEN..].to_vec();
    (proof, raw)
  } else if inner_proof.starts_with(&V7_128_ZK_WIRE_HEADER) {
    return Err(
      "Option D2 CertiWHIR compression requires a transparent layout-8 \
       Pure v7 inner proof (F9 00 or IXV7AG0); F9 02 v7-zk envelopes are \
       already hiding Pure v7 STARK proofs"
        .into(),
    );
  } else {
    let raw_body = inner_proof.strip_prefix(b"IXV7AG0\0").unwrap_or(inner_proof);
    let proof = aiur::trace::stark::decode_v7_batch_proof(raw_body)
      .map_err(|e| format!("invalid Pure v7 inner proof bytes: {e}"))?;
    if proof.to_bytes().map_err(|e| e.to_string())? != raw_body {
      return Err(
        "noncanonical or trailing bytes in Pure v7 inner proof".into(),
      );
    }
    (proof, raw_body.to_vec())
  };
  if proof.preamble.headers.is_empty()
    || proof.preamble.headers.len() != proof.proofs.len()
    || proof.pinned.len() != proof.preamble.headers.len()
  {
    return Err("invalid Pure v7 inner proof batch shard count".into());
  }
  let shard_count = proof.preamble.headers.len();
  if shard_count > 4096 {
    return Err(format!(
      "Pure v7 inner proof shard count {shard_count} exceeds 4096 cap"
    ));
  }
  let claim_slices: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
  system
    .verify_batch_statement(&claim_slices, &proof.preamble.messages, &proof)
    .map_err(|e| {
      format!("Pure v7 inner proof verification failed before compression: {e:?}")
    })?;
  Ok((raw_bytes, shard_count))
}

fn compress_v7_certiwhir_impl(
  inner_vk: &[u8],
  inner_claims: &[u8],
  inner_proof: &[u8],
  is_zk: bool,
  preset_code: u8,
  device: WhirDevice,
  require_pinned_vk: bool,
) -> Result<Vec<u8>, String> {
  let (raw_batch_bytes, shard_count) =
    verify_inner_v7_proof_bytes(inner_vk, inner_claims, inner_proof)?;
  let preset = Hop4Preset::from_code(preset_code).ok_or_else(|| {
    format!("invalid CertiWHIR preset code {preset_code} (expected 1=v7-J or 2=CDHZ25)")
  })?;
  let mode = if is_zk { WhirMode::Zk } else { WhirMode::Transparent };
  let zk_seed = if is_zk { Some(fill_csprng_seed()?) } else { None };
  let cfg = WhirD2CompressConfig {
    preset,
    mode,
    device,
    zk_seed,
    require_pinned_vk,
    enforce_size_cap: true,
    enforce_prod_geometry: true,
    panel_cols: None,
    hop3_tier_override: None,
  };
  let comp = WhirD2Compressor::with_live_backend(cfg);
  let out = comp
    .compress_batch_proof(inner_vk, inner_claims, &raw_batch_bytes, shard_count)
    .map_err(|e| e.to_string())?;
  Ok(out.envelope)
}

/// Release Option D2 (`WHIR-in-WHIR`, `WhirEnvelopeHeaderV2`) compression entrypoint:
/// verifies `inner_proof` cryptographically, enforces pinned `aggregation-v7{,-a,-c}-vk64`,
/// proves real `Hop 3` (`PROG_VERIFY_BATCH_V7`) + `Hop 4` (`WhirVerAir`), and self-verifies.
pub(crate) fn compress_v7_certiwhir(
  inner_vk: &[u8],
  inner_claims: &[u8],
  inner_proof: &[u8],
  is_zk: bool,
  preset_code: u8,
  device: WhirDevice,
) -> Result<Vec<u8>, String> {
  compress_v7_certiwhir_impl(
    inner_vk,
    inner_claims,
    inner_proof,
    is_zk,
    preset_code,
    device,
    true,
  )
}

/// Developer Option D2 (`WHIR-in-WHIR`) compression entrypoint permitting unpinned
/// dev keys while STILL verifying `inner_proof` cryptographically and running real
/// bound `Hop 3` + `Hop 4` proving (ZERO unbound `v1` PCS stubs).
pub(crate) fn compress_v7_certiwhir_diagnostic(
  inner_vk: &[u8],
  inner_claims: &[u8],
  inner_proof: &[u8],
  is_zk: bool,
  preset_code: u8,
  device: WhirDevice,
) -> Result<Vec<u8>, String> {
  compress_v7_certiwhir_impl(
    inner_vk,
    inner_claims,
    inner_proof,
    is_zk,
    preset_code,
    device,
    false,
  )
}

/// Verify a bound Option D2 `WhirEnvelopeHeaderV2` (`F9 04` `< 512,000 B` /
/// `F9 05` `< 560,000 B`) envelope against pinned `expected_inner_vk_digest_64`
/// and `inner_claims`, rejecting legacy `v1` stubs, retired `v6`, unpinned VKs,
/// oversized envelopes, and tampered proofs fail-closed.
pub(crate) fn verify_v7_certiwhir(
  expected_inner_vk_digest_64: &[u8],
  inner_claims: &[u8],
  envelope: &[u8],
) -> Result<String, String> {
  if RETIRED_V6_PREFIXES.iter().any(|p| envelope.starts_with(p)) {
    return Err(RETIRED_V6_SHRINKER_ERR.into());
  }
  if expected_inner_vk_digest_64.len() != 64 {
    return Err(format!(
      "expected 64-byte pinned inner VK digest, got {}",
      expected_inner_vk_digest_64.len()
    ));
  }
  let mut vk_arr = [0u8; 64];
  vk_arr.copy_from_slice(expected_inner_vk_digest_64);
  let expected_vk = bytes_to_digest64_words(&vk_arr);
  let claim_bytes = claim_digest_64_from_bincode(inner_claims)?;
  let expected_claim = bytes_to_digest64_words(&claim_bytes);
  let (hdr, _root0) = WhirD2Compressor::verify_production_envelope(
    &expected_vk,
    &expected_claim,
    envelope,
    true,
  )
  .map_err(|e| e.to_string())?;
  Ok(format_verified_summary(&hdr, envelope.len()))
}

fn format_verified_summary(hdr: &WhirEnvelopeHeaderV2, len: usize) -> String {
  let mode = if hdr.zk {
    "v7-whir-128-zk (F9 05)"
  } else {
    "v7-whir-128 (F9 04)"
  };
  format!(
    "Option D2 CertiWHIR v2 {mode} ({}, m={}, tier={}, {} B)",
    hdr.preset.name(),
    hdr.log_n,
    hdr.hop3_tier.name(),
    len
  )
}

#[unsafe(no_mangle)]
extern "C" fn rs_certiwhir_compress_v7(
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  preset_code: u8,
  has_device: bool,
  device: u32,
) -> LeanIOResult<LeanOwned> {
  let dev = if has_device {
    match i32::try_from(device) {
      Ok(id) => WhirDevice::Cuda(id),
      Err(_) => {
        return LeanIOResult::error_string("CertiWHIR CUDA device id overflow");
      },
    }
  } else {
    WhirDevice::Cpu
  };
  match compress_v7_certiwhir(
    inner_vk.as_bytes(),
    inner_claims.as_bytes(),
    inner_proof.as_bytes(),
    is_zk,
    preset_code,
    dev,
  ) {
    Ok(envelope) => LeanIOResult::ok(LeanByteArray::from_bytes(&envelope)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[unsafe(no_mangle)]
extern "C" fn rs_certiwhir_compress_v7_diagnostic(
  inner_vk: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  inner_proof: LeanByteArray<LeanBorrowed<'_>>,
  is_zk: bool,
  preset_code: u8,
  has_device: bool,
  device: u32,
) -> LeanIOResult<LeanOwned> {
  let dev = if has_device {
    match i32::try_from(device) {
      Ok(id) => WhirDevice::Cuda(id),
      Err(_) => {
        return LeanIOResult::error_string("CertiWHIR CUDA device id overflow");
      },
    }
  } else {
    WhirDevice::Cpu
  };
  match compress_v7_certiwhir_diagnostic(
    inner_vk.as_bytes(),
    inner_claims.as_bytes(),
    inner_proof.as_bytes(),
    is_zk,
    preset_code,
    dev,
  ) {
    Ok(envelope) => LeanIOResult::ok(LeanByteArray::from_bytes(&envelope)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[unsafe(no_mangle)]
extern "C" fn rs_certiwhir_verify_v7(
  expected_inner_vk_digest_64: LeanByteArray<LeanBorrowed<'_>>,
  inner_claims: LeanByteArray<LeanBorrowed<'_>>,
  envelope: LeanByteArray<LeanBorrowed<'_>>,
) -> LeanIOResult<LeanOwned> {
  match verify_v7_certiwhir(
    expected_inner_vk_digest_64.as_bytes(),
    inner_claims.as_bytes(),
    envelope.as_bytes(),
  ) {
    Ok(summary) => LeanIOResult::ok(LeanString::new(&summary)),
    Err(err) => LeanIOResult::error_string(&err),
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::trace::stark::{MEMSEG, V7Parameters};
  use ix_prover::whir_d2::{
    Hop3Tier, PinnedAggrV7Vk, WHIR_TRANSPARENT_HEADER, WHIR_ZK_HEADER,
  };
  use multi_stark::{
    expr::Expr,
    lookup::Lookup,
    p3_field::PrimeCharacteristicRing,
    p3_matrix::dense::RowMajorMatrix,
    system::{CircuitInputs, System},
    types::{GoldilocksBlake2b512V7Config, GoldilocksBlake3V6Config},
  };
  use stark_verifier::v7::v7_vk_to_bytes;

  const ROM_CHANNEL: u64 = 2;

  #[test]
  fn retired_v6_shrinker_ffi_fails_closed() {
    let err = retired_v6_shrinker_result::<()>().unwrap_err();
    assert!(err.contains("Protocol v6") && err.contains("retired"), "{err}");
    assert!(err.contains("IXSTARK6") && err.contains("Pure Protocol v7"), "{err}");
  }

  fn build_v7_vk(circuits: Vec<CircuitInputs<Val>>) -> Vec<u8> {
    let params = V7Parameters::INNER_ARITY16_DEFAULT;
    let config =
      GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri());
    let (system, _pk) = System::new(config, circuits);
    v7_vk_to_bytes(&system, params).expect("encode v7 vk")
  }

  fn sample_v7_vk_bytes() -> Vec<u8> {
    build_v7_vk(vec![CircuitInputs {
      main_width: 5,
      constraints: vec![
        Expr::main(1) * (Expr::main(1) - Expr::constant(Val::ONE)),
        Expr::main(0) * (Expr::constant(Val::ONE) - Expr::main(1)),
        Expr::IsTransition
          * Expr::main_next(1)
          * (Expr::main(1) - Expr::constant(Val::ONE)),
        Expr::IsTransition
          * Expr::main_next(1)
          * (Expr::main_next(2) - Expr::main(2) - Expr::constant(Val::ONE)),
      ],
      lookups: vec![
        Lookup::pull(
          Expr::main(0),
          vec![
            Val::from_u64(ROM_CHANNEL).into(),
            Val::from_u64(2).into(),
            Expr::main(2),
            Expr::main(3),
            Expr::main(4),
          ],
        ),
        Lookup::push(
          Expr::main(1),
          vec![
            Val::from_u64(MEMSEG).into(),
            Val::from_u64(2).into(),
            Expr::main(2),
          ],
        ),
        Lookup::pull(
          Expr::main(1),
          vec![
            Val::from_u64(MEMSEG).into(),
            Val::from_u64(2).into(),
            Expr::main(2) + Expr::constant(Val::ONE),
          ],
        ),
      ],
      ..Default::default()
    }])
  }

  fn sample_v6_vk_bytes() -> Vec<u8> {
    use aiur::trace::stark::Parameters;
    let cp = Parameters::DEFAULT.commitment();
    let fp = Parameters::DEFAULT.fri();
    let (system, _pk) = System::new(
      GoldilocksBlake3V6Config::new(cp, fp).with_stage_1_pinning(true),
      [CircuitInputs { main_width: 1, ..Default::default() }],
    );
    stark_key::to_bytes(&system, cp, fp)
  }

  #[test]
  fn validate_external_vk_v7_accepts_valid_and_rejects_v6_and_unsafe() {
    let valid_v7 = sample_v7_vk_bytes();
    let digest = validate_external_vk_v7(&valid_v7)
      .expect("valid Pure v7 external VK must pass");
    assert_eq!(digest, v7_vk_b2m16_digest(&valid_v7));

    // Retired v6 layout-7 VK must be rejected fail-closed.
    let v6_vk = sample_v6_vk_bytes();
    let err = validate_external_vk_v7(&v6_vk)
      .expect_err("retired Protocol v6 layout-7 VK must be rejected");
    assert!(err.contains("Protocol v6") && err.contains("retired"), "{err}");

    // Unsegmented ROM circuit must be rejected.
    let unseg_rom = build_v7_vk(vec![CircuitInputs {
      main_width: 3,
      lookups: vec![Lookup::pull(
        Expr::main(1),
        vec![
          Expr::constant(Val::from_u64(ROM_CHANNEL)),
          Expr::constant(Val::ONE),
          Expr::main(0),
          Expr::main(2),
        ],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v7(&unseg_rom)
      .expect_err("unsegmented ROM v7 VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");

    // Forbidden MEMSEG lookup in non-canonical circuit must be rejected.
    let bad_memseg = build_v7_vk(vec![CircuitInputs {
      main_width: 2,
      lookups: vec![Lookup::push(
        Expr::main(0),
        vec![Expr::constant(Val::from_u64(MEMSEG)), Expr::main(1)],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v7(&bad_memseg)
      .expect_err("forbidden MEMSEG v7 VK must be rejected");
    assert!(err.contains("MEMSEG"), "{err}");

    // Witness-valued preprocessed lookup (Compact-style) must be rejected.
    let mut prep = Val::zero_vec(8 * 4);
    for row in 0..8usize {
      prep[row * 4] = Val::ONE;
      prep[row * 4 + 2] = Val::from_u64(ROM_CHANNEL);
      prep[row * 4 + 3] = Val::from_usize(row);
    }
    let bad_prep = build_v7_vk(vec![CircuitInputs {
      main_width: 2,
      preprocessed: Some(RowMajorMatrix::new(prep, 4)),
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO) - Expr::preprocessed(0) * Expr::main(0),
        vec![Expr::preprocessed(2), Expr::preprocessed(3), Expr::main(1)],
      )],
      ..Default::default()
    }]);
    let err = validate_external_vk_v7(&bad_prep)
      .expect_err("witness-valued preprocessed v7 VK must be rejected");
    assert!(err.contains("unsegmented ROM"), "{err}");
  }

  fn encode_test_claims(words: &[u64]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&1u64.to_le_bytes());
    out.extend_from_slice(&(words.len() as u64).to_le_bytes());
    for &w in words {
      out.extend_from_slice(&w.to_le_bytes());
    }
    out
  }

  #[test]
  fn certiwhir_v2_rejects_v1_stubs_unpinned_vk_and_forged_envelopes() {
    let vk_pinned = PinnedAggrV7Vk::Hop25Tiling2V7A.digest64();
    let mut vk_pinned_bytes = [0u8; 64];
    for (k, &w) in vk_pinned.iter().enumerate() {
      vk_pinned_bytes[k * 8..(k + 1) * 8].copy_from_slice(&w.to_le_bytes());
    }
    let claims = encode_test_claims(&[1, 0, 11, 22, 33, 44, 55, 66, 77, 88]);
    let claim_bytes = claim_digest_64_from_bincode(&claims).expect("claim digest");
    let claim_d64 = bytes_to_digest64_words(&claim_bytes);

    // 1. Legacy v1 stubs (`envelopeVersion = 1`) MUST be rejected fail-closed.
    for hdr4 in [WHIR_TRANSPARENT_HEADER, WHIR_ZK_HEADER] {
      let mut v1 = vec![0u8; 256];
      v1[0..4].copy_from_slice(&hdr4);
      v1[4] = 5;
      v1[5] = 1;
      v1[6..8].copy_from_slice(&20u16.to_le_bytes());
      v1[8] = 28;
      v1[9] = 20;
      v1[10] = 1;
      v1[11] = 1; // legacy v1
      v1[12] = if hdr4 == WHIR_ZK_HEADER { 64 } else { 0 };
      v1[13..77].copy_from_slice(&vk_pinned_bytes);
      v1[77..141].copy_from_slice(&claim_bytes);
      let err = verify_v7_certiwhir(&vk_pinned_bytes, &claims, &v1)
        .expect_err("legacy v1 stub must be rejected fail-closed");
      assert!(err.contains("envelopeVersion") || err.contains("v1"), "{err}");
    }

    // 2. Unpinned VK rejected even for a syntactically valid v2 header.
    let unpinned_vk = [0x42u8; 64];
    let hdr_unpinned = WhirEnvelopeHeaderV2::new_prod(
      true,
      Hop4Preset::V7J,
      Hop3Tier::Shard1,
      bytes_to_digest64_words(&unpinned_vk),
      claim_d64,
    );
    let mut env_unpinned = hdr_unpinned.encode(true).unwrap().to_vec();
    env_unpinned.extend_from_slice(&[0u8; 32]);
    let err = verify_v7_certiwhir(&unpinned_vk, &claims, &env_unpinned)
      .expect_err("unpinned VK must be rejected");
    assert!(err.contains("not a frozen"), "{err}");

    // 3. Forged/empty inner body under pinned VK fails closed inside W2 verifier.
    let hdr_pinned = WhirEnvelopeHeaderV2::new_prod(
      true,
      Hop4Preset::Cdhz25,
      Hop3Tier::Shards5,
      vk_pinned,
      claim_d64,
    );
    let mut forged_v2 = hdr_pinned.encode(true).unwrap().to_vec();
    forged_v2.extend_from_slice(&WHIR_ZK_HEADER);
    forged_v2.extend_from_slice(&8u32.to_le_bytes());
    forged_v2.extend_from_slice(&[0xDE, 0xAD, 0xBE, 0xEF, 0x11, 0x22, 0x33, 0x44]);
    assert!(
      verify_v7_certiwhir(&vk_pinned_bytes, &claims, &forged_v2).is_err(),
      "forged v2 body must fail closed"
    );

    // 4. Retired v6 prefix fails closed.
    let v6_err = verify_v7_certiwhir(&vk_pinned_bytes, &claims, b"IXSTARK6\0dummy")
      .expect_err("retired v6 must be rejected");
    assert!(v6_err.contains("Protocol v6") && v6_err.contains("retired"), "{v6_err}");
  }

  #[test]
  fn certiwhir_compress_verifies_inner_proof_before_option_d2() {
    let valid_v7_vk = sample_v7_vk_bytes();
    let claims = encode_test_claims(&[1, 0, 11, 22, 33, 44, 55, 66, 77, 88]);

    // Both release `compress_v7_certiwhir` and dev `compress_v7_certiwhir_diagnostic`
    // MUST cryptographically verify `inner_proof` first, rejecting empty, retired v6,
    // and forged/dummy inner proofs!
    for bad_inner in [
      b"".as_slice(),
      b"IXAGGR2\0dummy".as_slice(),
      b"pure-v7-unverified-dummy-body".as_slice(),
    ] {
      assert!(
        compress_v7_certiwhir(
          &valid_v7_vk,
          &claims,
          bad_inner,
          true,
          Hop4Preset::V7J.code(),
          WhirDevice::Cpu,
        )
        .is_err(),
        "release compress must reject unverified inner_proof of len {}",
        bad_inner.len()
      );
      assert!(
        compress_v7_certiwhir_diagnostic(
          &valid_v7_vk,
          &claims,
          bad_inner,
          true,
          Hop4Preset::V7J.code(),
          WhirDevice::Cpu,
        )
        .is_err(),
        "diagnostic compress must reject unverified inner_proof of len {}",
        bad_inner.len()
      );
    }
  }

  #[test]
  fn ffi_claim_digest_64_matches_framed_v7_kats_and_domain_separation() {
    use multi_stark::p3_adapter::domain_blake2b::Blake2bDomain;

    let encode_rows = |rows: &[&[u64]]| -> Vec<u8> {
      let mut out = Vec::new();
      out.extend_from_slice(&(rows.len() as u64).to_le_bytes());
      for row in rows {
        out.extend_from_slice(&(row.len() as u64).to_le_bytes());
        for &w in *row {
          out.extend_from_slice(&w.to_le_bytes());
        }
      }
      out
    };
    let to_hex = |bs: &[u8; 64]| -> String {
      const HEX: &[u8; 16] = b"0123456789abcdef";
      let mut out = String::with_capacity(128);
      for &b in bs {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
      }
      out
    };

    let b_12_3 = encode_rows(&[&[1, 2], &[3]]);
    let b_1_23 = encode_rows(&[&[1], &[2, 3]]);
    let b_123 = encode_rows(&[&[1, 2, 3]]);
    let b_empty = encode_rows(&[]);
    let b_one_empty = encode_rows(&[&[]]);

    let d_12_3 = claim_digest_64_from_bincode(&b_12_3).unwrap();
    let d_1_23 = claim_digest_64_from_bincode(&b_1_23).unwrap();
    let d_123 = claim_digest_64_from_bincode(&b_123).unwrap();
    let d_empty = claim_digest_64_from_bincode(&b_empty).unwrap();
    let d_one_empty = claim_digest_64_from_bincode(&b_one_empty).unwrap();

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
    assert_ne!(d_12_3, d_1_23);
    assert_ne!(d_12_3, d_123);
    assert_ne!(d_1_23, d_123);
    assert_ne!(d_empty, d_one_empty);
    assert_eq!(d_12_3, Blake2bDomain::V7Claim.hash_bytes(&b_12_3));
    assert_ne!(d_12_3, Blake2bDomain::V7VerifyingKey.hash_bytes(&b_12_3));
  }
}
