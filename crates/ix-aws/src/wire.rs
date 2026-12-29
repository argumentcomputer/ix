//! Canonical binary `IxON v6` & `64 B` `B2M16` codecs matching
//! `IxDE/IxDE/AgentM/Wire.lean`, `IxDE/IxDE/AgentM/Meter.lean`,
//! `IxDE/IxDE/AgentM/Grant.lean` (`GuardrailReceiptV2`),
//! `IxDE/IxDE/AgentM/Boundary.lean` (`deriveClientToken`), and
//! `IxDE/IxDE/Infra/Spec.lean` (`E9 1F..23`) **byte-for-byte**.
//!
//! **ZERO JSON** anywhere in `IxDE` wire formats, persistence, or CLI output.

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::error::{IxAwsError, Result};

/// Bank `0xE9` lead byte.
pub const TAG_E9_LEAD: u8 = 0xE9;
/// `E9 1F` (`infraFleetSpec`) sub-tag byte.
pub const TAG_E9_INFRA_FLEET_SPEC: u8 = 0x1F;
/// `E9 20` (`infraStorageSpec`) sub-tag byte.
pub const TAG_E9_INFRA_STORAGE_SPEC: u8 = 0x20;
/// `E9 21` (`infraCostPolicy`) sub-tag byte.
pub const TAG_E9_INFRA_COST_POLICY: u8 = 0x21;
/// `E9 22` (`infraReceipt`) sub-tag byte.
pub const TAG_E9_INFRA_RECEIPT: u8 = 0x22;
/// `E9 23` (`infraWalEntry`) sub-tag byte.
pub const TAG_E9_INFRA_WAL_ENTRY: u8 = 0x23;

/// AWS `ClientToken` idempotency window (~8 hours = `28800` seconds).
pub const AWS_CLIENT_TOKEN_TTL_SEC: u64 = 28_800;

/// Drift threshold in basis points (`500` bps = 5.00%) matching `IxDE.Infra.Spec`.
pub const COST_DRIFT_FLAG_BPS: u64 = 500;

// ---------------------------------------------------------------------------
// Canonical binary primitives (EXACT match with `IxDE.AgentM.Wire`)
// ---------------------------------------------------------------------------

/// Encode the canonical 4-byte `0xE9` header `[0xE9, kind, ver.major, ver.minor]`.
#[inline]
#[must_use]
pub const fn e9_header(kind: u8, ver: IxVersion) -> [u8; 4] {
  [TAG_E9_LEAD, kind, ver.major, ver.minor]
}

/// Validate and strip a 4-byte `0xE9` header, failing closed on wrong tag,
/// `0xFF.*` dev versions, and unsupported `IxVersion` epochs.
pub fn strip_e9_header(expected_kind: u8, bytes: &[u8]) -> Result<&[u8]> {
  if bytes.len() < 4 {
    return Err(IxAwsError::Wire("wire: truncated 4-byte E9 header".into()));
  }
  if bytes[0] != TAG_E9_LEAD || bytes[1] != expected_kind {
    return Err(IxAwsError::Wire(format!(
      "wire: expected tag E9 {expected_kind:#04x}, got {:#04x} {:#04x}",
      bytes[0], bytes[1]
    )));
  }
  let ver = IxVersion::read_at(bytes, 2)
    .and_then(IxVersion::validate_production)
    .map_err(|e| IxAwsError::Wire(format!("wire: invalid IxVersion: {e}")))?;
  let _ = ver;
  Ok(&bytes[4..])
}

/// Canonical binary writer mirroring `IxDE.AgentM.Wire` (`u64` LE length prefixes).
#[derive(Clone, Debug, Default)]
pub struct WireEncoder {
  buf: Vec<u8>,
}

impl WireEncoder {
  #[must_use]
  pub fn new() -> Self {
    Self { buf: Vec::new() }
  }

  #[must_use]
  pub fn with_capacity(cap: usize) -> Self {
    Self { buf: Vec::with_capacity(cap) }
  }

  pub fn put_e9_header(&mut self, kind: u8, ver: IxVersion) {
    self.buf.extend_from_slice(&e9_header(kind, ver));
  }

  pub fn put_u8(&mut self, b: u8) {
    self.buf.push(b);
  }

  pub fn put_bool(&mut self, b: bool) {
    self.buf.push(u8::from(b));
  }

  pub fn put_u16_le(&mut self, w: u16) {
    self.buf.extend_from_slice(&w.to_le_bytes());
  }

  pub fn put_u32_le(&mut self, w: u32) {
    self.buf.extend_from_slice(&w.to_le_bytes());
  }

  pub fn put_u64_le(&mut self, w: u64) {
    self.buf.extend_from_slice(&w.to_le_bytes());
  }

  /// Sign-magnitude canonical encoding matching `IxDE.AgentM.Wire.encInt`.
  pub fn put_int(&mut self, z: i64) {
    if z < 0 {
      self.put_u8(1);
      self.put_u64_le(z.unsigned_abs());
    } else {
      self.put_u8(0);
      self.put_u64_le(z.cast_unsigned());
    }
  }

  /// Matches `IxDE.AgentM.Wire.encBytes` (`u64` LE length + raw bytes).
  pub fn put_bytes(&mut self, bytes: &[u8]) {
    self.put_u64_le(bytes.len() as u64);
    self.buf.extend_from_slice(bytes);
  }

  /// Matches `IxDE.AgentM.Wire.encString` (`u64` LE byte length + UTF-8).
  pub fn put_string(&mut self, s: &str) {
    self.put_bytes(s.as_bytes());
  }

  /// Matches `IxDE.AgentM.Wire.encAddr64` (exact 64 raw bytes).
  pub fn put_addr64(&mut self, addr: &Address) {
    self.buf.extend_from_slice(addr.as_bytes());
  }

  /// Matches `IxDE.AgentM.Wire.encList` (`u64` LE element count + items).
  pub fn put_list<T, F>(&mut self, items: &[T], mut f: F)
  where
    F: FnMut(&mut Self, &T),
  {
    self.put_u64_le(items.len() as u64);
    for item in items {
      f(self, item);
    }
  }

  /// Matches `IxDE.AgentM.Wire.encOpt` (`0` for `None`, `1 || item` for `Some`).
  pub fn put_opt<T, F>(&mut self, opt: Option<&T>, mut f: F)
  where
    F: FnMut(&mut Self, &T),
  {
    match opt {
      None => self.put_u8(0),
      Some(v) => {
        self.put_u8(1);
        f(self, v);
      },
    }
  }

  pub fn put_raw(&mut self, bytes: &[u8]) {
    self.buf.extend_from_slice(bytes);
  }

  #[must_use]
  pub fn into_bytes(self) -> Vec<u8> {
    self.buf
  }
}

/// Fail-closed canonical binary decoder mirroring `IxDE.AgentM.Wire`.
pub struct WireDecoder<'a> {
  bytes: &'a [u8],
  pos: usize,
}

impl<'a> WireDecoder<'a> {
  #[must_use]
  pub const fn new(bytes: &'a [u8]) -> Self {
    Self { bytes, pos: 0 }
  }

  fn take(&mut self, n: usize) -> Result<&'a [u8]> {
    let end = self
      .pos
      .checked_add(n)
      .ok_or_else(|| IxAwsError::Wire("length overflow".into()))?;
    if end > self.bytes.len() {
      return Err(IxAwsError::Wire(format!(
        "truncated binary payload: need {n} bytes at offset {}, total {}",
        self.pos,
        self.bytes.len()
      )));
    }
    let slice = &self.bytes[self.pos..end];
    self.pos = end;
    Ok(slice)
  }

  pub fn get_u8(&mut self) -> Result<u8> {
    Ok(self.take(1)?[0])
  }

  pub fn get_bool(&mut self) -> Result<bool> {
    match self.get_u8()? {
      0 => Ok(false),
      1 => Ok(true),
      other => Err(IxAwsError::Wire(format!("invalid bool byte {other:#04x}"))),
    }
  }

  pub fn get_u16_le(&mut self) -> Result<u16> {
    let b = self.take(2)?;
    Ok(u16::from_le_bytes([b[0], b[1]]))
  }

  pub fn get_u32_le(&mut self) -> Result<u32> {
    let b = self.take(4)?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
  }

  pub fn get_u64_le(&mut self) -> Result<u64> {
    let b = self.take(8)?;
    Ok(u64::from_le_bytes([
      b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
    ]))
  }

  pub fn get_int(&mut self) -> Result<i64> {
    let sign = self.get_u8()?;
    let mag = self.get_u64_le()?;
    match sign {
      0 => i64::try_from(mag)
        .map_err(|_| IxAwsError::Wire(format!("positive int overflow: {mag}"))),
      1 => {
        if mag == (i64::MIN).unsigned_abs() {
          Ok(i64::MIN)
        } else {
          let pos = i64::try_from(mag).map_err(|_| {
            IxAwsError::Wire(format!("negative int overflow: -{mag}"))
          })?;
          Ok(-pos)
        }
      },
      other => Err(IxAwsError::Wire(format!("invalid int sign byte {other:#04x}"))),
    }
  }

  pub fn get_bytes(&mut self) -> Result<Vec<u8>> {
    let len_u64 = self.get_u64_le()?;
    let len = usize::try_from(len_u64)
      .map_err(|_| IxAwsError::Wire(format!("byte length overflow: {len_u64}")))?;
    Ok(self.take(len)?.to_vec())
  }

  pub fn get_string(&mut self) -> Result<String> {
    let raw = self.get_bytes()?;
    String::from_utf8(raw)
      .map_err(|e| IxAwsError::Wire(format!("invalid UTF-8 string: {e}")))
  }

  pub fn get_addr64(&mut self) -> Result<Address> {
    let raw = self.take(Address::SIZE)?;
    Address::from_slice(raw)
      .map_err(|e| IxAwsError::Wire(format!("invalid 64-byte B2M16 addr: {e}")))
  }

  pub fn get_list<T, F>(&mut self, mut f: F) -> Result<Vec<T>>
  where
    F: FnMut(&mut Self) -> Result<T>,
  {
    let count_u64 = self.get_u64_le()?;
    let count = usize::try_from(count_u64)
      .map_err(|_| IxAwsError::Wire(format!("list length overflow: {count_u64}")))?;
    // Prevent OOM DoS on adversarial truncated inputs by capping preallocation.
    let remaining = self.bytes.len().saturating_sub(self.pos);
    if count > remaining {
      return Err(IxAwsError::Wire(format!(
        "list count {count} exceeds remaining {remaining} bytes"
      )));
    }
    let mut out = Vec::with_capacity(count.min(4096));
    for _ in 0..count {
      out.push(f(self)?);
    }
    Ok(out)
  }

  pub fn get_opt<T, F>(&mut self, mut f: F) -> Result<Option<T>>
  where
    F: FnMut(&mut Self) -> Result<T>,
  {
    match self.get_u8()? {
      0 => Ok(None),
      1 => Ok(Some(f(self)?)),
      other => Err(IxAwsError::Wire(format!("invalid Option tag {other:#04x}"))),
    }
  }

  /// Require zero trailing bytes, matching `IxDE.AgentM.Wire.requireNoTrailing`.
  pub fn finish(self, label: &str) -> Result<()> {
    if self.pos != self.bytes.len() {
      return Err(IxAwsError::Wire(format!(
        "{label}: {} unexpected trailing bytes",
        self.bytes.len() - self.pos
      )));
    }
    Ok(())
  }
}

// ---------------------------------------------------------------------------
// Deterministic Hex Formatting & `deriveClientToken` & Ordered R8 Log Chain
// ---------------------------------------------------------------------------

/// Lowercase hex encoding for arbitrary bytes.
#[must_use]
pub fn hex_lower(bytes: &[u8]) -> String {
  const HEX: &[u8; 16] = b"0123456789abcdef";
  let mut out = String::with_capacity(bytes.len() * 2);
  for &b in bytes {
    out.push(HEX[(b >> 4) as usize] as char);
    out.push(HEX[(b & 0x0F) as usize] as char);
  }
  out
}

/// Exact 64-character lowercase hex string from the first 32 bytes of a `64 B`
/// `B2M16` `Address`, matching `IxDE.AgentM.Wire.hex64OfAddr` byte-for-byte.
#[must_use]
pub fn hex64_of_addr(addr: &Address) -> String {
  hex_lower(&addr.as_bytes()[..32])
}

/// Exact 128-character lowercase hex string of a `64 B` `B2M16` `Address`.
#[must_use]
pub fn hex128_of_addr(addr: &Address) -> String {
  addr.hex()
}

/// Deterministically derive a 64-character lowercase hex AWS `ClientToken` from
/// `("IXIT" || sessionAddr || seq || opIdx || specAddr)` via `64 B` `B2M16`.
///
/// Byte-for-byte identical to `IxDE.AgentM.Boundary.deriveClientToken`.
#[must_use]
pub fn derive_client_token(
  session_addr: &Address,
  seq: u64,
  op_idx: u64,
  spec_addr: &Address,
) -> String {
  let mut enc = WireEncoder::with_capacity(4 + 64 + 8 + 8 + 64);
  enc.put_raw(b"IXIT");
  enc.put_addr64(session_addr);
  enc.put_u64_le(seq);
  enc.put_u64_le(op_idx);
  enc.put_addr64(spec_addr);
  let digest = Address::hash(&enc.into_bytes());
  hex64_of_addr(&digest)
}

/// Domain-separated genesis hash for an ordered `B2M16` event chain (Rule R8).
/// Matches `IxDE.AgentM.Wire.chainHashInit`.
#[must_use]
pub fn chain_hash_init(domain: &str) -> Address {
  let mut buf = Vec::with_capacity(14 + domain.len());
  buf.extend_from_slice(b"IXDE-CHAIN-V6:");
  buf.extend_from_slice(domain.as_bytes());
  Address::hash(&buf)
}

/// Append one ordered entry's `64 B` `B2M16` digest and ordinal index into a
/// running chain hash. Matches `IxDE.AgentM.Wire.chainHashStep`.
#[must_use]
pub fn chain_hash_step(prev: &Address, index: u64, entry_addr: &Address) -> Address {
  let mut enc = WireEncoder::with_capacity(10 + 64 + 8 + 64);
  enc.put_raw(b"IXDE-STEP:");
  enc.put_addr64(prev);
  enc.put_u64_le(index);
  enc.put_addr64(entry_addr);
  Address::hash(&enc.into_bytes())
}

/// Fold an ordered slice of entry digests into an order-preserving `B2M16` chain.
/// Matches `IxDE.AgentM.Wire.chainHashList`.
#[must_use]
pub fn chain_hash_list(domain: &str, entries: &[Address]) -> Address {
  let mut acc = chain_hash_init(domain);
  for (idx, addr) in entries.iter().enumerate() {
    acc = chain_hash_step(&acc, idx as u64, addr);
  }
  acc
}

// ---------------------------------------------------------------------------
// `E9 1F..23` Specs, Receipts, & WAL Entries (mirroring `IxDE.Infra.Spec`)
// ---------------------------------------------------------------------------

/// `Crossplane`-style mandatory deletion policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum DeletionPolicy {
  #[default]
  Delete,
  Orphan,
}

impl DeletionPolicy {
  #[must_use]
  pub const fn to_u8(self) -> u8 {
    match self {
      Self::Delete => 0,
      Self::Orphan => 1,
    }
  }

  pub fn from_u8(b: u8) -> Result<Self> {
    match b {
      0 => Ok(Self::Delete),
      1 => Ok(Self::Orphan),
      other => Err(IxAwsError::Wire(format!(
        "invalid DeletionPolicy tag {other:#04x}"
      ))),
    }
  }

  #[must_use]
  pub const fn as_tag_str(self) -> &'static str {
    match self {
      Self::Delete => "delete",
      Self::Orphan => "orphan",
    }
  }
}

/// Compute host access mode. Public port-22 SSH is modeled so Cedar policy can
/// statically forbid it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum AccessMode {
  #[default]
  Ssm,
  Tailscale(Address),
  SshPublicPort22,
}

impl AccessMode {
  pub fn encode_into(&self, enc: &mut WireEncoder) {
    match self {
      Self::Ssm => enc.put_u8(0),
      Self::Tailscale(cert) => {
        enc.put_u8(1);
        enc.put_addr64(cert);
      },
      Self::SshPublicPort22 => enc.put_u8(2),
    }
  }

  pub fn decode_from(dec: &mut WireDecoder<'_>) -> Result<Self> {
    match dec.get_u8()? {
      0 => Ok(Self::Ssm),
      1 => Ok(Self::Tailscale(dec.get_addr64()?)),
      2 => Ok(Self::SshPublicPort22),
      other => Err(IxAwsError::Wire(format!(
        "invalid AccessMode tag {other:#04x}"
      ))),
    }
  }
}

/// EBS volume specification embedded in `InfraFleetSpec`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EbsVolumeSpec {
  pub size_gib: u64,
  pub encrypted: bool,
  pub kms_key_id: Option<String>,
  pub hourly_cents: u64,
  pub deletion_policy: DeletionPolicy,
}

impl EbsVolumeSpec {
  pub fn encode_into(&self, enc: &mut WireEncoder) {
    enc.put_u64_le(self.size_gib);
    enc.put_bool(self.encrypted);
    enc.put_opt(self.kms_key_id.as_ref(), |e, s| e.put_string(s));
    enc.put_u64_le(self.hourly_cents);
    enc.put_u8(self.deletion_policy.to_u8());
  }

  pub fn decode_from(dec: &mut WireDecoder<'_>) -> Result<Self> {
    let size_gib = dec.get_u64_le()?;
    let encrypted = dec.get_bool()?;
    let kms_key_id = dec.get_opt(WireDecoder::get_string)?;
    let hourly_cents = dec.get_u64_le()?;
    let deletion_policy = DeletionPolicy::from_u8(dec.get_u8()?)?;
    Ok(Self { size_gib, encrypted, kms_key_id, hourly_cents, deletion_policy })
  }
}

/// `E9 1F` (`infraFleetSpec`): canonical compute fleet specification.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InfraFleetSpec {
  pub name: String,
  pub region: String,
  pub instance_family: String,
  pub instance_count: u64,
  pub is_spot: bool,
  /// Mandatory finite lease TTL in seconds (`0` = infinite, forbidden by Cedar!).
  pub lease_ttl_seconds: u64,
  pub access_mode: AccessMode,
  pub imds_v2_required: bool,
  pub ebs: EbsVolumeSpec,
  pub deletion_policy: DeletionPolicy,
  pub orphan_approved: bool,
  pub lease_id: String,
}

impl InfraFleetSpec {
  #[must_use]
  pub fn encode_with_version(&self, ver: IxVersion) -> Vec<u8> {
    let mut enc = WireEncoder::new();
    enc.put_e9_header(TAG_E9_INFRA_FLEET_SPEC, ver);
    enc.put_string(&self.name);
    enc.put_string(&self.region);
    enc.put_string(&self.instance_family);
    enc.put_u64_le(self.instance_count);
    enc.put_bool(self.is_spot);
    enc.put_u64_le(self.lease_ttl_seconds);
    self.access_mode.encode_into(&mut enc);
    enc.put_bool(self.imds_v2_required);
    self.ebs.encode_into(&mut enc);
    enc.put_u8(self.deletion_policy.to_u8());
    enc.put_bool(self.orphan_approved);
    enc.put_string(&self.lease_id);
    enc.into_bytes()
  }

  #[must_use]
  pub fn encode(&self) -> Vec<u8> {
    self.encode_with_version(IxVersion::CURRENT)
  }

  pub fn decode(bytes: &[u8]) -> Result<Self> {
    let body = strip_e9_header(TAG_E9_INFRA_FLEET_SPEC, bytes)?;
    let mut dec = WireDecoder::new(body);
    let name = dec.get_string()?;
    let region = dec.get_string()?;
    let instance_family = dec.get_string()?;
    let instance_count = dec.get_u64_le()?;
    let is_spot = dec.get_bool()?;
    let lease_ttl_seconds = dec.get_u64_le()?;
    let access_mode = AccessMode::decode_from(&mut dec)?;
    let imds_v2_required = dec.get_bool()?;
    let ebs = EbsVolumeSpec::decode_from(&mut dec)?;
    let deletion_policy = DeletionPolicy::from_u8(dec.get_u8()?)?;
    let orphan_approved = dec.get_bool()?;
    let lease_id = dec.get_string()?;
    dec.finish("infraFleetSpec")?;
    Ok(Self {
      name,
      region,
      instance_family,
      instance_count,
      is_spot,
      lease_ttl_seconds,
      access_mode,
      imds_v2_required,
      ebs,
      deletion_policy,
      orphan_approved,
      lease_id,
    })
  }

  #[must_use]
  pub fn address(&self) -> Address {
    Address::hash(&self.encode())
  }
}

/// `E9 20` (`infraStorageSpec`): S3 `IxStore v10` CAS & private SHA-256 Git storage spec.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InfraStorageSpec {
  pub bucket_name: String,
  pub region: String,
  pub prefix_path: String,
  pub object_lock_enabled: bool,
  pub is_mutable_git_ref_prefix: bool,
  pub cache_ttl_days: u64,
  pub encrypted: bool,
  pub require_conditional_writes: bool,
  pub deletion_policy: DeletionPolicy,
  pub orphan_approved: bool,
}

impl InfraStorageSpec {
  #[must_use]
  pub fn encode_with_version(&self, ver: IxVersion) -> Vec<u8> {
    let mut enc = WireEncoder::new();
    enc.put_e9_header(TAG_E9_INFRA_STORAGE_SPEC, ver);
    enc.put_string(&self.bucket_name);
    enc.put_string(&self.region);
    enc.put_string(&self.prefix_path);
    enc.put_bool(self.object_lock_enabled);
    enc.put_bool(self.is_mutable_git_ref_prefix);
    enc.put_u64_le(self.cache_ttl_days);
    enc.put_bool(self.encrypted);
    enc.put_bool(self.require_conditional_writes);
    enc.put_u8(self.deletion_policy.to_u8());
    enc.put_bool(self.orphan_approved);
    enc.into_bytes()
  }

  #[must_use]
  pub fn encode(&self) -> Vec<u8> {
    self.encode_with_version(IxVersion::CURRENT)
  }

  pub fn decode(bytes: &[u8]) -> Result<Self> {
    let body = strip_e9_header(TAG_E9_INFRA_STORAGE_SPEC, bytes)?;
    let mut dec = WireDecoder::new(body);
    let bucket_name = dec.get_string()?;
    let region = dec.get_string()?;
    let prefix_path = dec.get_string()?;
    let object_lock_enabled = dec.get_bool()?;
    let is_mutable_git_ref_prefix = dec.get_bool()?;
    let cache_ttl_days = dec.get_u64_le()?;
    let encrypted = dec.get_bool()?;
    let require_conditional_writes = dec.get_bool()?;
    let deletion_policy = DeletionPolicy::from_u8(dec.get_u8()?)?;
    let orphan_approved = dec.get_bool()?;
    dec.finish("infraStorageSpec")?;
    Ok(Self {
      bucket_name,
      region,
      prefix_path,
      object_lock_enabled,
      is_mutable_git_ref_prefix,
      cache_ttl_days,
      encrypted,
      require_conditional_writes,
      deletion_policy,
      orphan_approved,
    })
  }

  #[must_use]
  pub fn address(&self) -> Address {
    Address::hash(&self.encode())
  }
}

/// Pinned per-SKU price entry in integer cents/hour.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SkuPriceEntry {
  pub region: String,
  pub instance_family: String,
  pub on_demand_cents_hour: u64,
  pub spot_max_cents_hour: u64,
  pub ebs_cents_gib_month: u64,
}

impl SkuPriceEntry {
  pub fn encode_into(&self, enc: &mut WireEncoder) {
    enc.put_string(&self.region);
    enc.put_string(&self.instance_family);
    enc.put_u64_le(self.on_demand_cents_hour);
    enc.put_u64_le(self.spot_max_cents_hour);
    enc.put_u64_le(self.ebs_cents_gib_month);
  }

  pub fn decode_from(dec: &mut WireDecoder<'_>) -> Result<Self> {
    let region = dec.get_string()?;
    let instance_family = dec.get_string()?;
    let on_demand_cents_hour = dec.get_u64_le()?;
    let spot_max_cents_hour = dec.get_u64_le()?;
    let ebs_cents_gib_month = dec.get_u64_le()?;
    Ok(Self {
      region,
      instance_family,
      on_demand_cents_hour,
      spot_max_cents_hour,
      ebs_cents_gib_month,
    })
  }
}

/// Signed AWS Price List SKU snapshot pinned into `InfraCostPolicy` (`E9 21`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SkuSnapshot {
  pub snapshot_id: Address,
  pub captured_epoch_sec: u64,
  pub entries: Vec<SkuPriceEntry>,
  /// Safety multiplier in basis points (`10000` = 1.00x, `10500` = 1.05x).
  pub safety_multiplier_bps: u64,
}

impl SkuSnapshot {
  #[must_use]
  pub fn lookup(&self, region: &str, family: &str) -> Option<&SkuPriceEntry> {
    self
      .entries
      .iter()
      .find(|e| e.region == region && e.instance_family == family)
  }

  pub fn encode_into(&self, enc: &mut WireEncoder) {
    enc.put_addr64(&self.snapshot_id);
    enc.put_u64_le(self.captured_epoch_sec);
    enc.put_list(&self.entries, |e, item| item.encode_into(e));
    enc.put_u64_le(self.safety_multiplier_bps);
  }

  pub fn decode_from(dec: &mut WireDecoder<'_>) -> Result<Self> {
    let snapshot_id = dec.get_addr64()?;
    let captured_epoch_sec = dec.get_u64_le()?;
    let entries = dec.get_list(SkuPriceEntry::decode_from)?;
    let safety_multiplier_bps = dec.get_u64_le()?;
    Ok(Self { snapshot_id, captured_epoch_sec, entries, safety_multiplier_bps })
  }
}

/// `E9 21` (`infraCostPolicy`): hard cost cap, pinned SKU pricing, and security invariants.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InfraCostPolicy {
  pub sku_snapshot: SkuSnapshot,
  pub max_spend_cents: u64,
  pub max_lease_seconds: u64,
  pub allowed_regions: Vec<String>,
  pub allowed_families: Vec<String>,
  pub require_encrypted_ebs: bool,
  pub forbid_public_ssh: bool,
  pub require_imds_v2: bool,
  pub require_finite_lease: bool,
  pub idle_reap_minutes: u64,
}

impl InfraCostPolicy {
  #[must_use]
  pub fn encode_with_version(&self, ver: IxVersion) -> Vec<u8> {
    let mut enc = WireEncoder::new();
    enc.put_e9_header(TAG_E9_INFRA_COST_POLICY, ver);
    self.sku_snapshot.encode_into(&mut enc);
    enc.put_u64_le(self.max_spend_cents);
    enc.put_u64_le(self.max_lease_seconds);
    enc.put_list(&self.allowed_regions, |e, s| e.put_string(s));
    enc.put_list(&self.allowed_families, |e, s| e.put_string(s));
    enc.put_bool(self.require_encrypted_ebs);
    enc.put_bool(self.forbid_public_ssh);
    enc.put_bool(self.require_imds_v2);
    enc.put_bool(self.require_finite_lease);
    enc.put_u64_le(self.idle_reap_minutes);
    enc.into_bytes()
  }

  #[must_use]
  pub fn encode(&self) -> Vec<u8> {
    self.encode_with_version(IxVersion::CURRENT)
  }

  pub fn decode(bytes: &[u8]) -> Result<Self> {
    let body = strip_e9_header(TAG_E9_INFRA_COST_POLICY, bytes)?;
    let mut dec = WireDecoder::new(body);
    let sku_snapshot = SkuSnapshot::decode_from(&mut dec)?;
    let max_spend_cents = dec.get_u64_le()?;
    let max_lease_seconds = dec.get_u64_le()?;
    let allowed_regions = dec.get_list(WireDecoder::get_string)?;
    let allowed_families = dec.get_list(WireDecoder::get_string)?;
    let require_encrypted_ebs = dec.get_bool()?;
    let forbid_public_ssh = dec.get_bool()?;
    let require_imds_v2 = dec.get_bool()?;
    let require_finite_lease = dec.get_bool()?;
    let idle_reap_minutes = dec.get_u64_le()?;
    dec.finish("infraCostPolicy")?;
    Ok(Self {
      sku_snapshot,
      max_spend_cents,
      max_lease_seconds,
      allowed_regions,
      allowed_families,
      require_encrypted_ebs,
      forbid_public_ssh,
      require_imds_v2,
      require_finite_lease,
      idle_reap_minutes,
    })
  }

  #[must_use]
  pub fn address(&self) -> Address {
    Address::hash(&self.encode())
  }
}

/// `E9 22` (`infraReceipt`): detached live-inventory & CostExplorer/CUR 2.0 drift receipt.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InfraReceipt {
  pub receipt_id: Address,
  pub spec_addr: Address,
  pub lease_id: String,
  pub estimated_cents: u64,
  pub observed_cents: u64,
  pub drift_bps: u64,
  pub drift_flagged: bool,
  pub active_instance_ids: Vec<String>,
}

impl InfraReceipt {
  /// Compute basis-point drift (`|observed - estimated| * 10000 / max(1, estimated)`)
  /// and flag if drift exceeds 5% (`500` bps). Matches `IxDE.Infra.InfraReceipt.compute`
  /// byte-for-byte.
  #[must_use]
  pub fn compute(
    spec_addr: Address,
    lease_id: String,
    estimated_cents: u64,
    observed_cents: u64,
    active_instance_ids: Vec<String>,
  ) -> Self {
    let diff = u128::from(observed_cents.abs_diff(estimated_cents));
    let denom = u128::from(estimated_cents.max(1));
    // Matches Lean `UInt64.ofNat ((diff * 10000) / denom)` (mod 2^64).
    let bps = ((diff * 10_000) / denom) as u64;
    let drift_flagged = bps > COST_DRIFT_FLAG_BPS;

    let mut seed = WireEncoder::new();
    seed.put_addr64(&spec_addr);
    seed.put_string(&lease_id);
    seed.put_u64_le(estimated_cents);
    seed.put_u64_le(observed_cents);
    seed.put_list(&active_instance_ids, |e, s| e.put_string(s));
    let receipt_id = Address::hash(&seed.into_bytes());

    Self {
      receipt_id,
      spec_addr,
      lease_id,
      estimated_cents,
      observed_cents,
      drift_bps: bps,
      drift_flagged,
      active_instance_ids,
    }
  }

  #[must_use]
  pub fn encode_with_version(&self, ver: IxVersion) -> Vec<u8> {
    let mut enc = WireEncoder::new();
    enc.put_e9_header(TAG_E9_INFRA_RECEIPT, ver);
    enc.put_addr64(&self.receipt_id);
    enc.put_addr64(&self.spec_addr);
    enc.put_string(&self.lease_id);
    enc.put_u64_le(self.estimated_cents);
    enc.put_u64_le(self.observed_cents);
    enc.put_u64_le(self.drift_bps);
    enc.put_bool(self.drift_flagged);
    enc.put_list(&self.active_instance_ids, |e, s| e.put_string(s));
    enc.into_bytes()
  }

  #[must_use]
  pub fn encode(&self) -> Vec<u8> {
    self.encode_with_version(IxVersion::CURRENT)
  }

  pub fn decode(bytes: &[u8]) -> Result<Self> {
    let body = strip_e9_header(TAG_E9_INFRA_RECEIPT, bytes)?;
    let mut dec = WireDecoder::new(body);
    let receipt_id = dec.get_addr64()?;
    let spec_addr = dec.get_addr64()?;
    let lease_id = dec.get_string()?;
    let estimated_cents = dec.get_u64_le()?;
    let observed_cents = dec.get_u64_le()?;
    let drift_bps = dec.get_u64_le()?;
    let drift_flagged = dec.get_bool()?;
    let active_instance_ids = dec.get_list(WireDecoder::get_string)?;
    dec.finish("infraReceipt")?;
    Ok(Self {
      receipt_id,
      spec_addr,
      lease_id,
      estimated_cents,
      observed_cents,
      drift_bps,
      drift_flagged,
      active_instance_ids,
    })
  }

  #[must_use]
  pub fn address(&self) -> Address {
    Address::hash(&self.encode())
  }
}

/// Phase of an `E9 23` `InfraWalEntry` record.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub enum InfraWalPhase {
  #[default]
  Prepared,
  Dispatched,
  Adopted(String),
  OutcomeUnknown,
  RolledBack,
  Terminated,
}

impl InfraWalPhase {
  pub fn encode_into(&self, enc: &mut WireEncoder) {
    match self {
      Self::Prepared => enc.put_u8(0),
      Self::Dispatched => enc.put_u8(1),
      Self::Adopted(iid) => {
        enc.put_u8(2);
        enc.put_string(iid);
      },
      Self::OutcomeUnknown => enc.put_u8(3),
      Self::RolledBack => enc.put_u8(4),
      Self::Terminated => enc.put_u8(5),
    }
  }

  pub fn decode_from(dec: &mut WireDecoder<'_>) -> Result<Self> {
    match dec.get_u8()? {
      0 => Ok(Self::Prepared),
      1 => Ok(Self::Dispatched),
      2 => Ok(Self::Adopted(dec.get_string()?)),
      3 => Ok(Self::OutcomeUnknown),
      4 => Ok(Self::RolledBack),
      5 => Ok(Self::Terminated),
      other => Err(IxAwsError::Wire(format!(
        "invalid InfraWalPhase tag {other:#04x}"
      ))),
    }
  }
}

/// `E9 23` (`infraWalEntry`): crash-safe write-ahead record binding deterministic
/// `ClientToken`, `tag:ixde:LeaseId`, creation timestamp (for AWS's 8-hour
/// `ClientToken` expiry), and `InstanceId`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InfraWalEntry {
  pub plan_addr: Address,
  pub step_idx: u64,
  pub client_token: String,
  pub lease_id: String,
  pub spec_addr: Address,
  pub instance_id: Option<String>,
  pub created_epoch_sec: u64,
  pub phase: InfraWalPhase,
}

impl InfraWalEntry {
  #[must_use]
  pub fn encode_with_version(&self, ver: IxVersion) -> Vec<u8> {
    let mut enc = WireEncoder::new();
    enc.put_e9_header(TAG_E9_INFRA_WAL_ENTRY, ver);
    enc.put_addr64(&self.plan_addr);
    enc.put_u64_le(self.step_idx);
    enc.put_string(&self.client_token);
    enc.put_string(&self.lease_id);
    enc.put_addr64(&self.spec_addr);
    enc.put_opt(self.instance_id.as_ref(), |e, s| e.put_string(s));
    enc.put_u64_le(self.created_epoch_sec);
    self.phase.encode_into(&mut enc);
    enc.into_bytes()
  }

  #[must_use]
  pub fn encode(&self) -> Vec<u8> {
    self.encode_with_version(IxVersion::CURRENT)
  }

  pub fn decode(bytes: &[u8]) -> Result<Self> {
    let body = strip_e9_header(TAG_E9_INFRA_WAL_ENTRY, bytes)?;
    let mut dec = WireDecoder::new(body);
    let plan_addr = dec.get_addr64()?;
    let step_idx = dec.get_u64_le()?;
    let client_token = dec.get_string()?;
    let lease_id = dec.get_string()?;
    let spec_addr = dec.get_addr64()?;
    let instance_id = dec.get_opt(WireDecoder::get_string)?;
    let created_epoch_sec = dec.get_u64_le()?;
    let phase = InfraWalPhase::decode_from(&mut dec)?;
    dec.finish("infraWalEntry")?;
    Ok(Self {
      plan_addr,
      step_idx,
      client_token,
      lease_id,
      spec_addr,
      instance_id,
      created_epoch_sec,
      phase,
    })
  }

  #[must_use]
  pub fn address(&self) -> Address {
    Address::hash(&self.encode())
  }

  /// True iff `now_epoch_sec >= created_epoch_sec + 28800` (AWS 8-hour `ClientToken` expiry).
  #[must_use]
  pub fn is_client_token_expired(&self, now_epoch_sec: u64) -> bool {
    u128::from(now_epoch_sec)
      >= u128::from(self.created_epoch_sec) + u128::from(AWS_CLIENT_TOKEN_TTL_SEC)
  }
}

// ---------------------------------------------------------------------------
// 12-D `Meter`, Disjoint `BudgetAccount`, & Reserved `Stop` Lane
// (Mirroring `IxDE/IxDE/AgentM/Meter.lean`)
// ---------------------------------------------------------------------------

/// 12-dimensional restart-safe resource meter (96-byte canonical binary codec).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Meter {
  pub local_ops: u64,
  pub kernel_ticks: u64,
  pub checked_bytes: u64,
  pub projection_cpu_millis: u64,
  pub projection_wall_millis: u64,
  pub projection_peak_rss_bytes: u64,
  pub input_tokens: u64,
  pub output_tokens: u64,
  pub cloud_cents: u64,
  pub external_reserved: u64,
  pub external_settled: u64,
  pub spawned_child_grants: u64,
}

impl Meter {
  pub const ZERO: Self = Self {
    local_ops: 0,
    kernel_ticks: 0,
    checked_bytes: 0,
    projection_cpu_millis: 0,
    projection_wall_millis: 0,
    projection_peak_rss_bytes: 0,
    input_tokens: 0,
    output_tokens: 0,
    cloud_cents: 0,
    external_reserved: 0,
    external_settled: 0,
    spawned_child_grants: 0,
  };

  #[must_use]
  pub const fn cloud_only(cloud_cents: u64, external_reserved: u64) -> Self {
    Self { cloud_cents, external_reserved, ..Self::ZERO }
  }

  #[must_use]
  pub const fn le(&self, other: &Self) -> bool {
    self.local_ops <= other.local_ops
      && self.kernel_ticks <= other.kernel_ticks
      && self.checked_bytes <= other.checked_bytes
      && self.projection_cpu_millis <= other.projection_cpu_millis
      && self.projection_wall_millis <= other.projection_wall_millis
      && self.projection_peak_rss_bytes <= other.projection_peak_rss_bytes
      && self.input_tokens <= other.input_tokens
      && self.output_tokens <= other.output_tokens
      && self.cloud_cents <= other.cloud_cents
      && self.external_reserved <= other.external_reserved
      && self.external_settled <= other.external_settled
      && self.spawned_child_grants <= other.spawned_child_grants
  }

  #[must_use]
  pub fn checked_add(&self, other: &Self) -> Option<Self> {
    Some(Self {
      local_ops: self.local_ops.checked_add(other.local_ops)?,
      kernel_ticks: self.kernel_ticks.checked_add(other.kernel_ticks)?,
      checked_bytes: self.checked_bytes.checked_add(other.checked_bytes)?,
      projection_cpu_millis: self
        .projection_cpu_millis
        .checked_add(other.projection_cpu_millis)?,
      projection_wall_millis: self
        .projection_wall_millis
        .checked_add(other.projection_wall_millis)?,
      projection_peak_rss_bytes: self
        .projection_peak_rss_bytes
        .checked_add(other.projection_peak_rss_bytes)?,
      input_tokens: self.input_tokens.checked_add(other.input_tokens)?,
      output_tokens: self.output_tokens.checked_add(other.output_tokens)?,
      cloud_cents: self.cloud_cents.checked_add(other.cloud_cents)?,
      external_reserved: self
        .external_reserved
        .checked_add(other.external_reserved)?,
      external_settled: self.external_settled.checked_add(other.external_settled)?,
      spawned_child_grants: self
        .spawned_child_grants
        .checked_add(other.spawned_child_grants)?,
    })
  }

  #[must_use]
  pub fn checked_sub(&self, other: &Self) -> Option<Self> {
    Some(Self {
      local_ops: self.local_ops.checked_sub(other.local_ops)?,
      kernel_ticks: self.kernel_ticks.checked_sub(other.kernel_ticks)?,
      checked_bytes: self.checked_bytes.checked_sub(other.checked_bytes)?,
      projection_cpu_millis: self
        .projection_cpu_millis
        .checked_sub(other.projection_cpu_millis)?,
      projection_wall_millis: self
        .projection_wall_millis
        .checked_sub(other.projection_wall_millis)?,
      projection_peak_rss_bytes: self
        .projection_peak_rss_bytes
        .checked_sub(other.projection_peak_rss_bytes)?,
      input_tokens: self.input_tokens.checked_sub(other.input_tokens)?,
      output_tokens: self.output_tokens.checked_sub(other.output_tokens)?,
      cloud_cents: self.cloud_cents.checked_sub(other.cloud_cents)?,
      external_reserved: self
        .external_reserved
        .checked_sub(other.external_reserved)?,
      external_settled: self.external_settled.checked_sub(other.external_settled)?,
      spawned_child_grants: self
        .spawned_child_grants
        .checked_sub(other.spawned_child_grants)?,
    })
  }

  #[inline]
  const fn axis_sum_le(a: u64, b: u64, c: u64, g: u64) -> bool {
    (a as u128) + (b as u128) + (c as u128) <= (g as u128)
  }

  /// Overflow-free `a + b + c <= g` across all 12 axes (matches `Meter.sum3LeB`).
  #[must_use]
  pub const fn sum3_le(a: &Self, b: &Self, c: &Self, g: &Self) -> bool {
    Self::axis_sum_le(a.local_ops, b.local_ops, c.local_ops, g.local_ops)
      && Self::axis_sum_le(
        a.kernel_ticks,
        b.kernel_ticks,
        c.kernel_ticks,
        g.kernel_ticks,
      )
      && Self::axis_sum_le(
        a.checked_bytes,
        b.checked_bytes,
        c.checked_bytes,
        g.checked_bytes,
      )
      && Self::axis_sum_le(
        a.projection_cpu_millis,
        b.projection_cpu_millis,
        c.projection_cpu_millis,
        g.projection_cpu_millis,
      )
      && Self::axis_sum_le(
        a.projection_wall_millis,
        b.projection_wall_millis,
        c.projection_wall_millis,
        g.projection_wall_millis,
      )
      && Self::axis_sum_le(
        a.projection_peak_rss_bytes,
        b.projection_peak_rss_bytes,
        c.projection_peak_rss_bytes,
        g.projection_peak_rss_bytes,
      )
      && Self::axis_sum_le(
        a.input_tokens,
        b.input_tokens,
        c.input_tokens,
        g.input_tokens,
      )
      && Self::axis_sum_le(
        a.output_tokens,
        b.output_tokens,
        c.output_tokens,
        g.output_tokens,
      )
      && Self::axis_sum_le(
        a.cloud_cents,
        b.cloud_cents,
        c.cloud_cents,
        g.cloud_cents,
      )
      && Self::axis_sum_le(
        a.external_reserved,
        b.external_reserved,
        c.external_reserved,
        g.external_reserved,
      )
      && Self::axis_sum_le(
        a.external_settled,
        b.external_settled,
        c.external_settled,
        g.external_settled,
      )
      && Self::axis_sum_le(
        a.spawned_child_grants,
        b.spawned_child_grants,
        c.spawned_child_grants,
        g.spawned_child_grants,
      )
  }

  /// Canonical 96-byte binary encoding matching `IxDE.AgentM.Meter.encodeBytes`.
  #[must_use]
  pub fn encode_bytes(&self) -> Vec<u8> {
    let mut enc = WireEncoder::with_capacity(96);
    self.encode_into(&mut enc);
    enc.into_bytes()
  }

  pub fn encode_into(&self, enc: &mut WireEncoder) {
    enc.put_u64_le(self.local_ops);
    enc.put_u64_le(self.kernel_ticks);
    enc.put_u64_le(self.checked_bytes);
    enc.put_u64_le(self.projection_cpu_millis);
    enc.put_u64_le(self.projection_wall_millis);
    enc.put_u64_le(self.projection_peak_rss_bytes);
    enc.put_u64_le(self.input_tokens);
    enc.put_u64_le(self.output_tokens);
    enc.put_u64_le(self.cloud_cents);
    enc.put_u64_le(self.external_reserved);
    enc.put_u64_le(self.external_settled);
    enc.put_u64_le(self.spawned_child_grants);
  }

  pub fn decode_from(dec: &mut WireDecoder<'_>) -> Result<Self> {
    Ok(Self {
      local_ops: dec.get_u64_le()?,
      kernel_ticks: dec.get_u64_le()?,
      checked_bytes: dec.get_u64_le()?,
      projection_cpu_millis: dec.get_u64_le()?,
      projection_wall_millis: dec.get_u64_le()?,
      projection_peak_rss_bytes: dec.get_u64_le()?,
      input_tokens: dec.get_u64_le()?,
      output_tokens: dec.get_u64_le()?,
      cloud_cents: dec.get_u64_le()?,
      external_reserved: dec.get_u64_le()?,
      external_settled: dec.get_u64_le()?,
      spawned_child_grants: dec.get_u64_le()?,
    })
  }

  pub fn decode_bytes(bytes: &[u8]) -> Result<Self> {
    let mut dec = WireDecoder::new(bytes);
    let m = Self::decode_from(&mut dec)?;
    dec.finish("Meter")?;
    Ok(m)
  }
}

/// Runtime control classification separating ordinary work from the reserved `Stop` lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlOp {
  OrdinaryWork(Meter),
  Stop,
  RecordFailure,
  SettlePending,
  EmergencyTerminateInfra,
}

impl ControlOp {
  #[must_use]
  pub const fn is_stop_lane(self) -> bool {
    !matches!(self, Self::OrdinaryWork(_))
  }
}

/// Disjoint 12-D budget account enforcing `charged + reserved + delegated <= grant`
/// with a strictly isolated reserved `Stop` lane.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BudgetAccount {
  pub grant: Meter,
  pub charged: Meter,
  pub reserved: Meter,
  pub delegated: Meter,
  pub stopped: bool,
  pub max_inbox_depth: usize,
  pub stop_lane_events: u64,
}

impl BudgetAccount {
  #[must_use]
  pub const fn init(grant: Meter, max_inbox_depth: usize) -> Self {
    Self {
      grant,
      charged: Meter::ZERO,
      reserved: Meter::ZERO,
      delegated: Meter::ZERO,
      stopped: false,
      max_inbox_depth,
      stop_lane_events: 0,
    }
  }

  #[must_use]
  pub const fn is_well_formed(&self) -> bool {
    Meter::sum3_le(&self.charged, &self.reserved, &self.delegated, &self.grant)
  }

  #[must_use]
  pub const fn remaining_cloud_cents(&self) -> u64 {
    let used = (self.charged.cloud_cents as u128)
      + (self.reserved.cloud_cents as u128)
      + (self.delegated.cloud_cents as u128);
    let grant = self.grant.cloud_cents as u128;
    if used >= grant { 0 } else { (grant - used) as u64 }
  }

  #[must_use]
  pub fn can_reserve(&self, delta: &Meter) -> bool {
    let Some(res_next) = self.reserved.checked_add(delta) else {
      return false;
    };
    Meter::sum3_le(&self.charged, &res_next, &self.delegated, &self.grant)
  }

  #[must_use]
  pub fn reserve(&self, delta: &Meter) -> Option<Self> {
    let res_next = self.reserved.checked_add(delta)?;
    if Meter::sum3_le(&self.charged, &res_next, &self.delegated, &self.grant) {
      let mut next = self.clone();
      next.reserved = res_next;
      Some(next)
    } else {
      None
    }
  }

  #[must_use]
  pub fn settle(&self, reserved_amt: &Meter, actual: &Meter) -> Option<Self> {
    if !actual.le(reserved_amt) {
      return None;
    }
    let res_next = self.reserved.checked_sub(reserved_amt)?;
    let chg_next = self.charged.checked_add(actual)?;
    if Meter::sum3_le(&chg_next, &res_next, &self.delegated, &self.grant) {
      let mut next = self.clone();
      next.charged = chg_next;
      next.reserved = res_next;
      Some(next)
    } else {
      None
    }
  }

  #[must_use]
  pub fn release_reservation(&self, reserved_amt: &Meter) -> Option<Self> {
    let res_next = self.reserved.checked_sub(reserved_amt)?;
    if Meter::sum3_le(&self.charged, &res_next, &self.delegated, &self.grant) {
      let mut next = self.clone();
      next.reserved = res_next;
      Some(next)
    } else {
      None
    }
  }

  #[must_use]
  pub fn delegate(&self, child_grant: &Meter) -> Option<Self> {
    let del_next = self.delegated.checked_add(child_grant)?;
    if Meter::sum3_le(&self.charged, &self.reserved, &del_next, &self.grant) {
      let mut next = self.clone();
      next.delegated = del_next;
      Some(next)
    } else {
      None
    }
  }

  #[must_use]
  pub fn reclaim_delegated(
    &self,
    child_delegated: &Meter,
    child_actual: &Meter,
  ) -> Option<Self> {
    if !child_actual.le(child_delegated) {
      return None;
    }
    let del_next = self.delegated.checked_sub(child_delegated)?;
    let chg_next = self.charged.checked_add(child_actual)?;
    if Meter::sum3_le(&chg_next, &self.reserved, &del_next, &self.grant) {
      let mut next = self.clone();
      next.charged = chg_next;
      next.delegated = del_next;
      Some(next)
    } else {
      None
    }
  }

  /// Admission gate matching `IxDE.AgentM.BudgetAccount.admitControlOp`:
  /// reserved `Stop` lane operations ALWAYS succeed, even at 0 budget or inbox flood!
  #[must_use]
  pub fn admit_control_op(&self, inbox_depth: usize, op: ControlOp) -> bool {
    match op {
      ControlOp::Stop
      | ControlOp::RecordFailure
      | ControlOp::SettlePending
      | ControlOp::EmergencyTerminateInfra => true,
      ControlOp::OrdinaryWork(cost) => {
        !self.stopped
          && inbox_depth <= self.max_inbox_depth
          && self.can_reserve(&cost)
      },
    }
  }

  #[must_use]
  pub fn apply_stop(&self) -> Self {
    let mut next = self.clone();
    next.stopped = true;
    next.stop_lane_events = next.stop_lane_events.saturating_add(1);
    next
  }
}

// ---------------------------------------------------------------------------
// `GuardrailReceiptV2` (`"IXGR\x02"`, `u64` spend cap)
// (Mirroring `IxDE/IxDE/AgentM/Grant.lean`)
// ---------------------------------------------------------------------------

/// Extended `GuardrailGate` `IXGR` v2 receipt binding (`u64` cents — lifting the
/// `u16 <= $655.35` ceiling for multi-day GPU fleets).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GuardrailReceiptV2 {
  pub intent_hash: Address,
  pub tool_id: u16,
  pub spend_cents: u64,
  pub max_spend_cents: u64,
  pub policy_flags: u8,
  pub weight_blob_root: Address,
  pub min_margin: i64,
  pub observed_margin: i64,
  pub args_digest: Address,
}

impl GuardrailReceiptV2 {
  /// Magic `"IXGR"` + version byte `0x02`.
  pub const MAGIC_V2: [u8; 5] = [0x49, 0x58, 0x47, 0x52, 0x02];

  #[must_use]
  pub fn encode(&self) -> Vec<u8> {
    let mut enc = WireEncoder::with_capacity(5 + 64 + 2 + 8 + 8 + 1 + 64 + 9 + 9 + 64);
    enc.put_raw(&Self::MAGIC_V2);
    enc.put_addr64(&self.intent_hash);
    enc.put_u16_le(self.tool_id);
    enc.put_u64_le(self.spend_cents);
    enc.put_u64_le(self.max_spend_cents);
    enc.put_u8(self.policy_flags);
    enc.put_addr64(&self.weight_blob_root);
    enc.put_int(self.min_margin);
    enc.put_int(self.observed_margin);
    enc.put_addr64(&self.args_digest);
    enc.into_bytes()
  }

  pub fn decode(bytes: &[u8]) -> Result<Self> {
    if bytes.len() < 5 || bytes[..5] != Self::MAGIC_V2 {
      return Err(IxAwsError::Wire(
        "GuardrailReceiptV2: invalid IXGR v2 magic".into(),
      ));
    }
    let mut dec = WireDecoder::new(&bytes[5..]);
    let intent_hash = dec.get_addr64()?;
    let tool_id = dec.get_u16_le()?;
    let spend_cents = dec.get_u64_le()?;
    let max_spend_cents = dec.get_u64_le()?;
    let policy_flags = dec.get_u8()?;
    let weight_blob_root = dec.get_addr64()?;
    let min_margin = dec.get_int()?;
    let observed_margin = dec.get_int()?;
    let args_digest = dec.get_addr64()?;
    dec.finish("GuardrailReceiptV2")?;
    Ok(Self {
      intent_hash,
      tool_id,
      spend_cents,
      max_spend_cents,
      policy_flags,
      weight_blob_root,
      min_margin,
      observed_margin,
      args_digest,
    })
  }

  #[must_use]
  pub fn digest(&self) -> Address {
    Address::hash(&self.encode())
  }

  #[must_use]
  pub fn check(&self, expected_intent: &Address) -> bool {
    self.intent_hash == *expected_intent
      && self.spend_cents <= self.max_spend_cents
      && self.policy_flags == 1
      && self.min_margin <= self.observed_margin
  }

  #[must_use]
  pub const fn fits_u16_compat(&self) -> bool {
    self.spend_cents < 65_536 && self.max_spend_cents < 65_536
  }
}

// ---------------------------------------------------------------------------
// `Propellor`-Style `RevertableSpec` & Reverse `undo` Saga
// ---------------------------------------------------------------------------

/// Paired forward `setup` and compensating `undo` step respecting `DeletionPolicy`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevertableSpec<SetupOp, UndoOp> {
  pub spec_id: String,
  pub requires: Vec<String>,
  pub before: Vec<String>,
  pub deletion_policy: DeletionPolicy,
  pub setup: SetupOp,
  pub undo: UndoOp,
}

/// Compute the reverse compensating `undo` saga (`.delete` runs `undo`; `.orphan` skips!).
#[must_use]
pub fn rollback_saga<SetupOp, UndoOp: Clone>(
  completed: &[RevertableSpec<SetupOp, UndoOp>],
) -> Vec<UndoOp> {
  completed
    .iter()
    .rev()
    .filter_map(|s| match s.deletion_policy {
      DeletionPolicy::Delete => Some(s.undo.clone()),
      DeletionPolicy::Orphan => None,
    })
    .collect()
}
