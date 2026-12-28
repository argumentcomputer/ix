//! Pure Protocol `v7` + `CertiWHIR` (`F9 04` transparent / `F9 05` ZOOK MSB ZK,
//! `< 500 KiB`) compression/verification FFI exports, Pure `v7` external
//! verifying-key validation (`rs_stark_key_validate_v7`), and fail-closed stubs
//! for retired Protocol `v6` (`IXSTARK6\0`) FFI symbols.

use std::io::Read;

use ix_prover::whir::{
  Ext5, WHIR_DEFAULT_QUERY_POW_BITS, WHIR_MAX_PROOF_BYTES, WhirConfig,
  WhirDevice, WhirMode, WhirPreset, hop4_witness_for_root_claim,
  prove_whir_columns, verify_whir_columns,
};
use lean_ffi::object::{
  LeanBorrowed, LeanByteArray, LeanIOResult, LeanOwned, LeanString,
};
use multi_stark::{
  p3_adapter::domain_blake2b::Blake2bDomain,
  p3_field::{BasedVectorSpace, PrimeField64},
  types::Val,
};
use stark_shrinker::v7::{
  V7_128_WIRE_HEADER, V7_128_ZK_WIRE_HEADER,
  check_cdhz25_params,
};
use stark_verifier::v7::{
  hash_publics_v7, v7_vk_b2m16_digest, v7_vk_from_bytes,
};

const RETIRED_V6_SHRINKER_ERR: &str =
  "Protocol v6 Endpoint 1 STARK shrinker (IXSTARK6) was retired in Ix 0.6.0; \
   use Pure Protocol v7 (F9 00 / F9 02)";

const CERTIWHIR_UNBOUND_ERR: &str =
  "CertiWHIR (F9 04 / F9 05) is a standalone PCS proximity envelope without \
   Hop-4 aggregation-v7 STARK-verifier AIR/GKR circuit binding in Ix 0.6.0 \
   (planned for 0.7 Gauss) and is rejected fail-closed as a claim validity \
   proof; use Pure Protocol v7 STARK proofs (F9 00 / F9 02 / IXV7VM0 / \
   IXV7LF0 / IXV7AG0), or explicit diagnostic PCS-only commands \
   (`ix dev verify --diagnostic-pcs-only`, `ix dev compress --diagnostic-pcs-only`, \
   `ix-prover whir-check`)";

const RETIRED_V6_VK_ERR: &str =
  "Protocol v6 external verifying key validation (rs_stark_key_validate_v6) \
   was retired in Ix 0.6.0; use Pure Protocol v7 layout 8 (rs_stark_key_validate_v7)";

const GOLDILOCKS_P: u64 = 0xFFFF_FFFF_0000_0001;
const WHIR_HEADER_LEN: usize = 141;
const WHIR_ENVELOPE_VERSION: u8 = 1;
const WHIR_ZK_SALT_BYTES: u8 = 64;
const WHIR_PRESET_V7J: u8 = 1;
const WHIR_PRESET_CDHZ25: u8 = 2;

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
// Bound Pure Protocol v7 CertiWHIR (`F9 04` / `F9 05`, `< 500 KiB`) codec & FFI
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
/// elements `< p`, exact EOF) and compute the canonical 64-byte claim digest
/// matching `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64`.
pub(crate) fn decode_bincode_claims(
  claims_bytes: &[u8],
) -> Result<(Vec<Vec<Val>>, [u8; 64]), String> {
  let mut pos = 0usize;
  let num_claims =
    usize::try_from(read_u64_le(claims_bytes, &mut pos)?).map_err(|_| "claim count overflow")?;
  if num_claims > 65_536 {
    return Err(format!("claim count {num_claims} exceeds limit"));
  }
  let mut claims = Vec::with_capacity(num_claims);
  let mut flat = Vec::new();
  for _ in 0..num_claims {
    let row_len =
      usize::try_from(read_u64_le(claims_bytes, &mut pos)?).map_err(|_| "claim len overflow")?;
    if row_len > 65_536 {
      return Err(format!("claim row length {row_len} exceeds limit"));
    }
    let mut row = Vec::with_capacity(row_len);
    for _ in 0..row_len {
      let w = read_u64_le(claims_bytes, &mut pos)?;
      if w >= GOLDILOCKS_P {
        return Err(format!("non-canonical Goldilocks claim word {w}"));
      }
      let v = Val::new(w);
      row.push(v);
      flat.push(v);
    }
    claims.push(row);
  }
  if pos != claims_bytes.len() {
    return Err(format!(
      "trailing {} bytes in bincode claims",
      claims_bytes.len() - pos
    ));
  }
  Ok((claims, hash_publics_v7(&flat)))
}

pub(crate) fn claim_digest_64_from_bincode(
  claims_bytes: &[u8],
) -> Result<[u8; 64], String> {
  Ok(decode_bincode_claims(claims_bytes)?.1)
}

fn preset_from_code(code: u8) -> Result<WhirPreset, String> {
  match code {
    WHIR_PRESET_V7J => Ok(WhirPreset::V7J),
    WHIR_PRESET_CDHZ25 => Ok(WhirPreset::Cdhz25),
    other => Err(format!(
      "invalid CertiWHIR preset code {other} (expected 1=v7-J or 2=CDHZ25)"
    )),
  }
}

fn preset_to_code(preset: WhirPreset) -> u8 {
  match preset {
    WhirPreset::V7J => WHIR_PRESET_V7J,
    WhirPreset::Cdhz25 => WHIR_PRESET_CDHZ25,
  }
}

/// Deterministically derive the bound WHIR evaluation point (`log_n` `Ext5`
/// coordinates) bit-for-bit identically to Lean
/// `Ix.Cert.V7.deriveWhirEvalPointWords`.
pub(crate) fn derive_whir_eval_point(
  is_zk: bool,
  preset_code: u8,
  log_n: usize,
  num_cols: usize,
  inner_vk_digest_64: &[u8; 64],
  claim_digest_64: &[u8; 64],
) -> Vec<Ext5> {
  let mode_byte: u8 = if is_zk { 0x05 } else { 0x04 };
  let mut preimage = Vec::with_capacity(17 + 4 + 64 + 64 + 4);
  preimage.extend_from_slice(b"ix/v7/whir-evalpt");
  preimage.push(mode_byte);
  preimage.push(preset_code);
  preimage.push(log_n as u8);
  preimage.push(num_cols as u8);
  preimage.extend_from_slice(inner_vk_digest_64);
  preimage.extend_from_slice(claim_digest_64);
  let base_len = preimage.len();

  let mut pts = Vec::with_capacity(log_n);
  for i in 0..log_n {
    preimage.truncate(base_len);
    preimage.extend_from_slice(&(i as u32).to_le_bytes());
    let d = Blake2bDomain::Plain.hash_bytes(&preimage);
    let pt = Ext5::from_basis_coefficients_fn(|j| {
      let mut arr = [0u8; 8];
      arr.copy_from_slice(&d[j * 8..(j + 1) * 8]);
      Val::new(u64::from_le_bytes(arr) % GOLDILOCKS_P)
    });
    pts.push(pt);
  }
  pts
}

fn encode_whir_envelope(
  is_zk: bool,
  preset_code: u8,
  log_n: usize,
  query_pow_bits: usize,
  num_cols: usize,
  inner_vk_digest_64: &[u8; 64],
  claim_digest_64: &[u8; 64],
  targets: &[Ext5],
  whir_body: &[u8],
) -> Result<Vec<u8>, String> {
  if targets.len() != num_cols {
    return Err(format!(
      "CertiWHIR target count {} != num_cols {num_cols}",
      targets.len()
    ));
  }
  let total = WHIR_HEADER_LEN + num_cols * 40 + whir_body.len();
  if total >= WHIR_MAX_PROOF_BYTES {
    return Err(format!(
      "CertiWHIR envelope size {total} B violates strict <500 KiB ({WHIR_MAX_PROOF_BYTES} B) cap"
    ));
  }
  let mut out = Vec::with_capacity(total);
  out.extend_from_slice(&[0xF9, if is_zk { 0x05 } else { 0x04 }, 0x00, 0x06]);
  out.push(5u8); // extDegree = Fp^5
  out.push(preset_code);
  out.extend_from_slice(&(log_n as u16).to_le_bytes());
  out.push(query_pow_bits as u8);
  out.push(num_cols as u8);
  out.push(if is_zk { 0x01 } else { 0x00 }); // flags: bit 0 = fixedOuterShape
  out.push(WHIR_ENVELOPE_VERSION);
  out.push(if is_zk { WHIR_ZK_SALT_BYTES } else { 0u8 });
  out.extend_from_slice(inner_vk_digest_64);
  out.extend_from_slice(claim_digest_64);
  debug_assert_eq!(out.len(), WHIR_HEADER_LEN);
  for target in targets {
    for c in BasedVectorSpace::<Val>::as_basis_coefficients_slice(target) {
      out.extend_from_slice(&c.as_canonical_u64().to_le_bytes());
    }
  }
  out.extend_from_slice(whir_body);
  Ok(out)
}

fn fill_csprng_seed() -> Result<[u8; 32], String> {
  let mut seed = [0u8; 32];
  let mut f = std::fs::File::open("/dev/urandom")
    .map_err(|e| format!("failed to open /dev/urandom for CertiWHIR zk_seed: {e}"))?;
  f.read_exact(&mut seed)
    .map_err(|e| format!("failed to read 32-byte CertiWHIR zk_seed: {e}"))?;
  Ok(seed)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DecodedWhirEnvelope<'a> {
  pub is_zk: bool,
  pub preset_code: u8,
  pub log_n: usize,
  pub query_pow_bits: usize,
  pub num_cols: usize,
  pub inner_vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub targets: Vec<Ext5>,
  pub body: &'a [u8],
}

pub(crate) fn decode_whir_envelope(
  envelope: &[u8],
  enforce_prod_geometry: bool,
) -> Result<DecodedWhirEnvelope<'_>, String> {
  if RETIRED_V6_PREFIXES.iter().any(|p| envelope.starts_with(p)) {
    return Err(RETIRED_V6_SHRINKER_ERR.into());
  }
  if envelope.len() < WHIR_HEADER_LEN {
    return Err(format!(
      "CertiWHIR envelope truncated ({} < {WHIR_HEADER_LEN} B)",
      envelope.len()
    ));
  }
  if envelope.len() >= WHIR_MAX_PROOF_BYTES {
    return Err(format!(
      "CertiWHIR envelope size {} B violates strict <500 KiB ({WHIR_MAX_PROOF_BYTES} B) cap",
      envelope.len()
    ));
  }
  if envelope[0] != 0xF9 || (envelope[1] != 0x04 && envelope[1] != 0x05)
    || envelope[2] != 0x00 || envelope[3] != 0x06
  {
    return Err(format!(
      "CertiWHIR envelope bad prefix {:02X?}",
      &envelope[..4]
    ));
  }
  let is_zk = envelope[1] == 0x05;
  if envelope[4] != 5 {
    return Err(format!("CertiWHIR unsupported extDegree {}", envelope[4]));
  }
  let preset_code = envelope[5];
  let _ = preset_from_code(preset_code)?;
  let log_n = usize::from(u16::from_le_bytes([envelope[6], envelope[7]]));
  let query_pow_bits = usize::from(envelope[8]);
  let num_cols = usize::from(envelope[9]);
  if enforce_prod_geometry {
    if log_n != 20 || num_cols != 20 || query_pow_bits != WHIR_DEFAULT_QUERY_POW_BITS {
      return Err(format!(
        "CertiWHIR invalid production geometry (log_n={log_n}, num_cols={num_cols}, qpow={query_pow_bits})"
      ));
    }
  } else if log_n == 0 || log_n > 30 || num_cols == 0 || query_pow_bits >= 64 {
    return Err(format!(
      "CertiWHIR invalid geometry (log_n={log_n}, num_cols={num_cols}, qpow={query_pow_bits})"
    ));
  }
  let flags = envelope[10];
  if (flags & !0x01) != 0 {
    return Err(format!("CertiWHIR invalid flags 0x{flags:02x}"));
  }
  let fixed_outer = (flags & 0x01) != 0;
  if envelope[11] != WHIR_ENVELOPE_VERSION {
    return Err(format!(
      "CertiWHIR unsupported envelope version {}",
      envelope[11]
    ));
  }
  let salt_bytes = envelope[12];
  if is_zk && (!fixed_outer || salt_bytes != WHIR_ZK_SALT_BYTES) {
    return Err(format!(
      "CertiWHIR ZK envelope invalid fixed_outer={fixed_outer} salt_bytes={salt_bytes}"
    ));
  }
  if !is_zk && salt_bytes != 0 {
    return Err(format!(
      "CertiWHIR transparent envelope invalid salt_bytes={salt_bytes}"
    ));
  }
  let mut inner_vk_digest_64 = [0u8; 64];
  inner_vk_digest_64.copy_from_slice(&envelope[13..77]);
  let mut claim_digest_64 = [0u8; 64];
  claim_digest_64.copy_from_slice(&envelope[77..141]);
  let targets_bytes = num_cols * 40;
  let body_off = WHIR_HEADER_LEN + targets_bytes;
  if envelope.len() <= body_off {
    return Err("CertiWHIR envelope truncated before proof body".into());
  }
  let mut targets = Vec::with_capacity(num_cols);
  for c in 0..num_cols {
    let base = WHIR_HEADER_LEN + c * 40;
    let mut limbs = [Val::new(0); 5];
    for (j, slot) in limbs.iter_mut().enumerate() {
      let mut arr = [0u8; 8];
      arr.copy_from_slice(&envelope[base + j * 8..base + (j + 1) * 8]);
      let w = u64::from_le_bytes(arr);
      if w >= GOLDILOCKS_P {
        return Err(format!("CertiWHIR non-canonical target limb at col {c}[{j}]"));
      }
      *slot = Val::new(w);
    }
    targets.push(Ext5::from_basis_coefficients_fn(|j| limbs[j]));
  }
  Ok(DecodedWhirEnvelope {
    is_zk,
    preset_code,
    log_n,
    query_pow_bits,
    num_cols,
    inner_vk_digest_64,
    claim_digest_64,
    targets,
    body: &envelope[body_off..],
  })
}

/// **DIAGNOSTIC PCS-ONLY (NOT A CLAIM VALIDITY VERIFIER IN 0.6.0):**
/// Checks header metadata and `verify_whir_columns` PCS proximity over
/// envelope-supplied `targets` only. Does NOT verify an `aggregation-v7` STARK
/// proof or Hop-4 AIR/GKR verifier circuit.
pub(crate) fn verify_v7_certiwhir_pcs_diagnostic_with_config(
  cfg: &WhirConfig,
  enforce_prod_geometry: bool,
  expected_inner_vk_digest_64: &[u8],
  inner_claims: &[u8],
  envelope: &[u8],
) -> Result<String, String> {
  if expected_inner_vk_digest_64.len() != 64 {
    return Err(format!(
      "expected 64-byte pinned inner VK digest, got {}",
      expected_inner_vk_digest_64.len()
    ));
  }
  let dec = decode_whir_envelope(envelope, enforce_prod_geometry)?;
  if dec.inner_vk_digest_64.as_slice() != expected_inner_vk_digest_64 {
    return Err("CertiWHIR envelope inner_vk_digest_64 mismatch".into());
  }
  let expected_claim_digest = claim_digest_64_from_bincode(inner_claims)?;
  if dec.claim_digest_64 != expected_claim_digest {
    return Err("CertiWHIR envelope claim_digest_64 mismatch".into());
  }
  if dec.is_zk != cfg.mode.is_zk()
    || dec.log_n != cfg.params.log_n
    || dec.num_cols != cfg.params.num_cols
    || dec.query_pow_bits != cfg.params.query_pow_bits
  {
    return Err("CertiWHIR envelope geometry disagrees with WHIR config".into());
  }
  let eval_point = derive_whir_eval_point(
    dec.is_zk,
    dec.preset_code,
    dec.log_n,
    dec.num_cols,
    &dec.inner_vk_digest_64,
    &dec.claim_digest_64,
  );
  verify_whir_columns(cfg, dec.body, &eval_point, &dec.targets)?;
  let preset = preset_from_code(dec.preset_code)?;
  Ok(format!(
    "CertiWHIR PCS-only diagnostic {} ({}, {} B)",
    cfg.mode.label(),
    preset.name(),
    envelope.len()
  ))
}

/// Release claim-validity verifier entrypoint for `CertiWHIR` (`F9 04` / `F9 05`):
/// **FAILS CLOSED unconditionally in Ix 0.6.0**.
pub(crate) fn verify_v7_certiwhir(
  _expected_inner_vk_digest_64: &[u8],
  _inner_claims: &[u8],
  _envelope: &[u8],
) -> Result<String, String> {
  Err(CERTIWHIR_UNBOUND_ERR.into())
}

/// Cryptographically verify an inner Pure Protocol `v7` (`F9 00` or raw /
/// `IXV7AG0\0` `V7BatchProof`) proof against `(inner_vk, inner_claims)` before
/// emitting any diagnostic PCS envelope. Refuses retired `v6`, empty/forged, or
/// non-canonical inner proofs fail-closed.
fn verify_inner_v7_proof_bytes(
  inner_vk: &[u8],
  inner_claims: &[u8],
  inner_proof: &[u8],
) -> Result<([u8; 64], [u8; 64]), String> {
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
  let proof = if inner_proof.starts_with(&V7_128_WIRE_HEADER) {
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
    proof
  } else if inner_proof.starts_with(&V7_128_ZK_WIRE_HEADER) {
    return Err(
      "diagnostic CertiWHIR PCS compression requires a transparent layout-8 \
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
    proof
  };
  if proof.preamble.headers.is_empty()
    || proof.preamble.headers.len() != proof.proofs.len()
    || proof.pinned.len() != proof.preamble.headers.len()
  {
    return Err("invalid Pure v7 inner proof batch shard count".into());
  }
  if proof.preamble.headers.len() > 4096 {
    return Err(format!(
      "Pure v7 inner proof shard count {} exceeds 4096 cap",
      proof.preamble.headers.len()
    ));
  }
  let claim_slices: Vec<&[Val]> = claims.iter().map(Vec::as_slice).collect();
  system
    .verify_batch_statement(&claim_slices, &proof.preamble.messages, &proof)
    .map_err(|e| {
      format!("Pure v7 inner proof verification failed before compression: {e:?}")
    })?;
  Ok((v7_vk_b2m16_digest(inner_vk), claim_digest_64))
}

/// Emit a standalone PCS-only `CertiWHIR` envelope for an already-verified
/// `(inner_vk_digest_64, claim_digest_64)` pair (diagnostic / unit-test helper).
fn emit_whir_pcs_envelope_diagnostic(
  cfg: &WhirConfig,
  preset_code: u8,
  enforce_prod_geometry: bool,
  inner_vk_digest_64: &[u8; 64],
  inner_claims: &[u8],
  claim_digest_64: &[u8; 64],
) -> Result<Vec<u8>, String> {
  let zk_seed = if cfg.mode.is_zk() {
    Some(fill_csprng_seed()?)
  } else {
    None
  };
  let witness = hop4_witness_for_root_claim(
    cfg.params.log_n,
    cfg.params.num_cols,
    inner_vk_digest_64,
    claim_digest_64,
  );
  let eval_point = derive_whir_eval_point(
    cfg.mode.is_zk(),
    preset_code,
    cfg.params.log_n,
    cfg.params.num_cols,
    inner_vk_digest_64,
    claim_digest_64,
  );
  let proven = prove_whir_columns(
    cfg,
    &witness.cols,
    &eval_point,
    zk_seed.as_ref().map(|s| s.as_slice()),
  )?;
  let envelope = encode_whir_envelope(
    cfg.mode.is_zk(),
    preset_code,
    cfg.params.log_n,
    cfg.params.query_pow_bits,
    cfg.params.num_cols,
    inner_vk_digest_64,
    claim_digest_64,
    &proven.targets,
    &proven.proof,
  )?;
  let _ = verify_v7_certiwhir_pcs_diagnostic_with_config(
    cfg,
    enforce_prod_geometry,
    inner_vk_digest_64,
    inner_claims,
    &envelope,
  )?;
  Ok(envelope)
}

/// Release `CertiWHIR` (`F9 04` / `F9 05`) compression entrypoint:
/// **FAILS CLOSED unconditionally in Ix 0.6.0**.
pub(crate) fn compress_v7_certiwhir(
  _inner_vk: &[u8],
  _inner_claims: &[u8],
  _inner_proof: &[u8],
  _is_zk: bool,
  _preset_code: u8,
  _device: WhirDevice,
) -> Result<Vec<u8>, String> {
  Err(CERTIWHIR_UNBOUND_ERR.into())
}

/// **DIAGNOSTIC PCS-ONLY (NOT A CLAIM PROOF IN 0.6.0):** Cryptographically
/// verifies `inner_proof` against `(inner_vk, inner_claims)` FIRST via
/// `verify_inner_v7_proof_bytes`, then emits a standalone `< 500 KiB`
/// `CertiWHIR` (`F9 04` / `F9 05`) PCS proximity envelope.
pub(crate) fn compress_v7_certiwhir_diagnostic(
  inner_vk: &[u8],
  inner_claims: &[u8],
  inner_proof: &[u8],
  is_zk: bool,
  preset_code: u8,
  device: WhirDevice,
) -> Result<Vec<u8>, String> {
  let (inner_vk_digest_64, claim_digest_64) =
    verify_inner_v7_proof_bytes(inner_vk, inner_claims, inner_proof)?;
  let preset = preset_from_code(preset_code)?;
  let mode = if is_zk { WhirMode::Zk } else { WhirMode::Transparent };
  let cfg = WhirConfig::from_preset(preset, mode, WHIR_DEFAULT_QUERY_POW_BITS)
    .with_device(device);
  emit_whir_pcs_envelope_diagnostic(
    &cfg,
    preset_to_code(preset),
    true,
    &inner_vk_digest_64,
    inner_claims,
    &claim_digest_64,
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
  use ix_prover::whir::WhirParams;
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
  fn certiwhir_pcs_diagnostic_roundtrip_and_tamper_rejection() {
    let vk_digest = [0x42u8; 64];
    let claims = encode_test_claims(&[1, 0, 11, 22, 33, 44, 55, 66, 77, 88]);
    let other_claims = encode_test_claims(&[1, 0, 11, 22, 33, 44, 55, 66, 77, 89]);
    let claim_digest = claim_digest_64_from_bincode(&claims).expect("claim digest");

    for mode in [WhirMode::Transparent, WhirMode::Zk] {
      let mut params = WhirParams::small_test(4);
      params.num_cols = 20;
      let cfg = WhirConfig::custom(mode, params);
      let env = emit_whir_pcs_envelope_diagnostic(
        &cfg,
        WHIR_PRESET_V7J,
        false,
        &vk_digest,
        &claims,
        &claim_digest,
      )
      .expect("emit diagnostic CertiWHIR small test");

      let expected_prefix = [0xF9, if mode.is_zk() { 0x05 } else { 0x04 }, 0x00, 0x06];
      assert_eq!(&env[..4], &expected_prefix);
      assert!(env.len() < WHIR_MAX_PROOF_BYTES);

      // Diagnostic PCS-only check accepts valid PCS envelope.
      let summary = verify_v7_certiwhir_pcs_diagnostic_with_config(
        &cfg,
        false,
        &vk_digest,
        &claims,
        &env,
      )
      .expect("valid diagnostic CertiWHIR PCS envelope must verify");
      assert!(summary.contains("PCS-only diagnostic"), "{summary}");

      // Forged/mismatched VK digest rejects.
      let mut forged_vk = vk_digest;
      forged_vk[0] ^= 1;
      assert!(
        verify_v7_certiwhir_pcs_diagnostic_with_config(
          &cfg,
          false,
          &forged_vk,
          &claims,
          &env
        )
        .is_err(),
        "mismatched VK digest must be rejected"
      );

      // Mismatched claim rejects.
      assert!(
        verify_v7_certiwhir_pcs_diagnostic_with_config(
          &cfg,
          false,
          &vk_digest,
          &other_claims,
          &env
        )
        .is_err(),
        "mismatched claim must be rejected"
      );

      // 1-bit tamper in header vkDigest, targets, and proof body all reject.
      for &flip_idx in &[13usize, WHIR_HEADER_LEN, env.len() - 1] {
        let mut tampered = env.clone();
        tampered[flip_idx] ^= 1;
        assert!(
          verify_v7_certiwhir_pcs_diagnostic_with_config(
            &cfg,
            false,
            &vk_digest,
            &claims,
            &tampered
          )
          .is_err(),
          "1-bit tamper at offset {flip_idx} must be rejected"
        );
      }

      // Release `verify_v7_certiwhir` MUST fail closed on EVERY F9 04/F9 05 envelope
      // (even a PCS-valid forged envelope for an arbitrary claim)!
      let rel_err = verify_v7_certiwhir(&vk_digest, &claims, &env)
        .expect_err("release verify_v7_certiwhir must reject standalone F9 04/F9 05");
      assert!(
        rel_err.contains("PCS proximity") && rel_err.contains("Hop-4"),
        "{rel_err}"
      );
    }
  }

  #[test]
  fn certiwhir_release_compress_fails_closed_and_diagnostic_verifies_inner_proof() {
    let valid_v7_vk = sample_v7_vk_bytes();
    let claims = encode_test_claims(&[1, 0, 11, 22, 33, 44, 55, 66, 77, 88]);

    // 1. Default release `compress_v7_certiwhir` fails closed unconditionally.
    for is_zk in [false, true] {
      let err = compress_v7_certiwhir(
        &valid_v7_vk,
        &claims,
        b"dummy-inner-proof",
        is_zk,
        WHIR_PRESET_V7J,
        WhirDevice::Cpu,
      )
      .expect_err("default release compress_v7_certiwhir must fail closed");
      assert!(err.contains("PCS proximity") && err.contains("Hop-4"), "{err}");
    }

    // 2. Even diagnostic `compress_v7_certiwhir_diagnostic` MUST verify `inner_proof`
    //    cryptographically first, rejecting empty, retired v6, and forged/dummy inner proofs!
    for bad_inner in [
      b"".as_slice(),
      b"IXAGGR2\0dummy".as_slice(),
      b"pure-v7-unverified-dummy-body".as_slice(),
    ] {
      assert!(
        compress_v7_certiwhir_diagnostic(
          &valid_v7_vk,
          &claims,
          bad_inner,
          true,
          WHIR_PRESET_V7J,
          WhirDevice::Cpu,
        )
        .is_err(),
        "diagnostic compress must reject unverified inner_proof of len {}",
        bad_inner.len()
      );
    }
  }
}
