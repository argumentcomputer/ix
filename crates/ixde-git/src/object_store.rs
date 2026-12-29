//! Embedded `refs/ix/store/v1.0/objects` (`2+2+124` sharded `64 B` `B2M16` CAS)
//! implementing **Class-Based 3B Git-Diet** (`--inline-proofs=anchored|all|none`)
//! and canonical **`152 B` `E9 03` `IXPT v1.0`** pointers to `IxStore v10` (`DualStore`).

use std::collections::BTreeMap;
use std::str::FromStr;
use std::time::Duration;

use ix_common::address::Address;
use ix_common::store::DualStore;
use ix_common::version::IxVersion;

use crate::b2m16_stream::{
  B2M16_CHUNK_SIZE_U32, GeneratedOutboard, VerifiedB2m16Outboard,
  generate_outboard, slice_chunk,
};
use crate::error::{IxGitError, Result};
use crate::oid::GitOid;
use crate::repo::{IxGitRepo, TreeMap};
use crate::wire::{TAG_GIT_POINTER, is_certiwhir_proof};

/// Canonical Git ref holding the `2+2+124` sharded `64 B` `B2M16` object store tree.
pub const OBJECTS_REF: &str = "refs/ix/store/v1.0/objects";

/// Maximum payload byte length stored inline for metadata, op-logs, `PreIxon` decls,
/// and small receipts (including `513 B` margin, `128 B` `GuardrailGate`, `428 B` `Ix-Bisect`): **`64 KiB`**.
pub const INLINE_METADATA_MAX_BYTES: usize = 65_536;

/// Maximum payload byte length stored inline for durable milestone `CertiWHIR`
/// (`F9 04` / `F9 05`) proofs under `Anchored` or `All` policy: **`600 KiB`**.
pub const INLINE_MILESTONE_PROOF_MAX_BYTES: usize = 614_400;

/// Exact base byte size of a canonical `E9 03` `IXPT v1.0` pointer with zero hints: **`152 B`**.
///
/// Layout (`152 B` base):
/// - `0..4`: `[0xE9, 0x03, major, minor]` (`Ix.TagRegistry.ObjectTag.gitPointer` + `IxVersion`)
/// - `4`: `object_kind` (`u8`)
/// - `5`: `object_class` (`u8`)
/// - `6..8`: reserved (`[0x00, 0x00]`)
/// - `8..72`: `b2m16_root` (`64 B` `B2M16` `Address`)
/// - `72..136`: `outboard_addr` (`64 B` `B2M16` `Address` of the `E9 08` outboard)
/// - `136..144`: `byte_len` (`u64` LE)
/// - `144..148`: `chunk_size` (`u32` LE, `16_384`)
/// - `148..152`: `hint_count` (`u32` LE)
/// - optional repeated `hint_count` times: `hint_len` (`u32` LE) + UTF-8 bytes
pub const IXPT_V10_BASE_LEN: usize = 152;

/// Maximum optimistic CAS union retry attempts for `refs/ix/store/v1.0/objects`.
pub const MAX_OBJECT_PUT_ATTEMPTS: usize = 64;

/// Suffix appended to the 124-hex leaf filename for `IXPT v1.0` pointer entries.
const IXPTR_SUFFIX: &str = ".ixptr";

/// Class-Based 3B Git-Diet inlining knob (`--inline-proofs=anchored|all|none`, default: `Anchored`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum InlineProofsPolicy {
  /// Default Class-Based 3B Git-Diet:
  /// - Inline metadata / op-logs / `PreIxon` decls / small receipts `<= 64 KiB` (incl. `513 B` margin).
  /// - Inline durable milestone `CertiWHIR` (`F9 04`/`F9 05`) proofs `<= 600 KiB` attached to
  ///   PR `ReviewRecord`, proof-gated issue `Close`, or `refs/ix/ns/epochs`.
  /// - `152 B` `E9 03` `IXPT v1.0` pointer for all ephemeral agent-turn proofs, all heavy blobs
  ///   `> 600 KiB`, and all build/elab caches.
  #[default]
  Anchored,
  /// Inline all proofs `<= 600 KiB` (anchored and ephemeral) plus metadata `<= 64 KiB`;
  /// heavy blobs `> 600 KiB` and all build/elab caches still use `152 B` `IXPT v1.0` pointers.
  All,
  /// Strict minimal Git-Diet: inline ONLY metadata / op-logs / small receipts `<= 64 KiB`;
  /// ALL proofs (including anchored milestone proofs), heavy blobs, and caches use `152 B` pointers.
  None,
}

impl InlineProofsPolicy {
  /// Canonical CLI flag value (`"anchored"`, `"all"`, or `"none"`).
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Anchored => "anchored",
      Self::All => "all",
      Self::None => "none",
    }
  }
}

impl FromStr for InlineProofsPolicy {
  type Err = IxGitError;

  fn from_str(s: &str) -> Result<Self> {
    match s {
      "anchored" => Ok(Self::Anchored),
      "all" => Ok(Self::All),
      "none" => Ok(Self::None),
      other => Err(IxGitError::InvalidIdentifier {
        kind: "inline-proofs policy",
        value: other.to_owned(),
        reason: "expected `anchored`, `all`, or `none`".to_owned(),
      }),
    }
  }
}

/// Semantic Git-Diet class deciding inline vs. `152 B` `E9 03` `IXPT v1.0` pointer placement.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObjectClass {
  /// Metadata, op-logs, `PreIxon` decls, claims (`<= 64 KiB` inline; `> 64 KiB` pointer).
  #[default]
  Metadata = 0,
  /// Small receipts (`513 B` margin, `128 B` `GuardrailGate`, `428 B` `Ix-Bisect`, `F8 03`; `<= 64 KiB` inline).
  SmallReceipt = 1,
  /// Durable milestone `CertiWHIR` (`F9 04`/`F9 05`) proof anchored to PR `ReviewRecord`,
  /// proof-gated issue `Close`, or `refs/ix/ns/epochs`.
  AnchoredMilestoneProof = 2,
  /// Ephemeral agent-turn / lane proof (pointer under `Anchored` & `None`; inline `<= 600 KiB` under `All`).
  EphemeralProof = 3,
  /// Heavy artifact (`.ixe`, `.ixs`, `.ix.cert`, `TensorBlobV1`, etc.) — always `152 B` pointer.
  HeavyBlob = 4,
  /// Build / elaboration / `IxCC.Incremental` / `LoadedImportEnv` cache — ALWAYS `152 B` pointer!
  BuildCache = 5,
}

impl ObjectClass {
  pub const fn try_from_u8(v: u8) -> std::result::Result<Self, u8> {
    match v {
      0 => Ok(Self::Metadata),
      1 => Ok(Self::SmallReceipt),
      2 => Ok(Self::AnchoredMilestoneProof),
      3 => Ok(Self::EphemeralProof),
      4 => Ok(Self::HeavyBlob),
      5 => Ok(Self::BuildCache),
      other => Err(other),
    }
  }

  #[must_use]
  pub const fn as_u8(self) -> u8 {
    self as u8
  }
}

/// Evaluates the **Class-Based 3B Git-Diet** decision rule.
///
/// Returns `true` iff `bytes` should be stored inline in `refs/ix/store/v1.0/objects`,
/// or `false` iff it MUST be stored as a `152 B` `E9 03` `IXPT v1.0` pointer to `IxStore v10`.
#[must_use]
pub fn should_inline_object(
  policy: InlineProofsPolicy,
  class: ObjectClass,
  bytes: &[u8],
) -> bool {
  let len = bytes.len();
  // Hard universal ceiling: anything > 600 KiB NEVER enters Git inline.
  if len > INLINE_MILESTONE_PROOF_MAX_BYTES {
    return false;
  }
  match class {
    // Build/elab caches and heavy blobs ALWAYS stay out of Git as 152 B IXPT pointers.
    ObjectClass::BuildCache | ObjectClass::HeavyBlob => false,
    // Metadata, op-logs, PreIxon decls, and small receipts inline iff <= 64 KiB.
    ObjectClass::Metadata | ObjectClass::SmallReceipt => {
      len <= INLINE_METADATA_MAX_BYTES
    },
    // Durable milestone CertiWHIR proofs (F9 04 / F9 05, <= 600 KiB):
    ObjectClass::AnchoredMilestoneProof => match policy {
      InlineProofsPolicy::Anchored => {
        if len <= INLINE_METADATA_MAX_BYTES {
          true
        } else {
          is_certiwhir_proof(bytes) && len <= INLINE_MILESTONE_PROOF_MAX_BYTES
        }
      },
      InlineProofsPolicy::All => len <= INLINE_MILESTONE_PROOF_MAX_BYTES,
      InlineProofsPolicy::None => false,
    },
    // Ephemeral agent-turn proofs: pointer under Anchored & None; inline <= 600 KiB under All.
    ObjectClass::EphemeralProof => match policy {
      InlineProofsPolicy::Anchored | InlineProofsPolicy::None => false,
      InlineProofsPolicy::All => len <= INLINE_MILESTONE_PROOF_MAX_BYTES,
    },
  }
}

/// Tag identifying the stored object kind inside `IXPT v1.0`.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObjectKind {
  #[default]
  Raw = 0,
  Constant = 1,
  Blob = 2,
  Claim = 3,
  AssumptionTree = 4,
  Proof = 5,
  Env = 6,
  PreIxon = 7,
  Cache = 8,
}

impl ObjectKind {
  pub const fn try_from_u8(value: u8) -> std::result::Result<Self, u8> {
    match value {
      0 => Ok(Self::Raw),
      1 => Ok(Self::Constant),
      2 => Ok(Self::Blob),
      3 => Ok(Self::Claim),
      4 => Ok(Self::AssumptionTree),
      5 => Ok(Self::Proof),
      6 => Ok(Self::Env),
      7 => Ok(Self::PreIxon),
      8 => Ok(Self::Cache),
      other => Err(other),
    }
  }

  #[must_use]
  pub const fn as_u8(self) -> u8 {
    self as u8
  }
}

/// Canonical **`152 B` `E9 03` `IXPT v1.0`** pointer record stored at
/// `<b0>/<b1>/<124-hex>.ixptr` under `refs/ix/store/v1.0/objects`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IxPtrV10 {
  /// Wire version (`IxVersion::CURRENT = [0x00, 0x06]`).
  pub version: IxVersion,
  /// Semantic object kind tag.
  pub object_kind: ObjectKind,
  /// Class-Based 3B Git-Diet class tag.
  pub object_class: ObjectClass,
  /// Exact `64 B` `B2M16` root address matching the tree path address.
  pub b2m16_root: Address,
  /// Exact `64 B` `B2M16` address of the pre-order `E9 08` outboard bytes.
  pub outboard_addr: Address,
  /// Exact uncompressed payload length in bytes.
  pub byte_len: u64,
  /// `B2M16` leaf chunk size (`16_384`).
  pub chunk_size: u32,
  /// Optional untrusted peer/mirror fetch hints (empty for exact `152 B` record).
  pub fetch_hints: Vec<String>,
}

impl IxPtrV10 {
  /// Constructs a validated `E9 03` `IXPT v1.0` pointer from a generated `B2M16` outboard.
  pub fn from_outboard(
    outboard: &GeneratedOutboard,
    object_kind: ObjectKind,
    object_class: ObjectClass,
    fetch_hints: Vec<String>,
  ) -> Result<Self> {
    let rec = Self {
      version: IxVersion::CURRENT,
      object_kind,
      object_class,
      b2m16_root: outboard.b2m16_root,
      outboard_addr: outboard.outboard_addr,
      byte_len: outboard.byte_len,
      chunk_size: B2M16_CHUNK_SIZE_U32,
      fetch_hints,
    };
    rec.validate()?;
    Ok(rec)
  }

  /// Validates all structural invariants of this `IXPT v1.0` record.
  pub fn validate(&self) -> Result<()> {
    self.version.validate_production().map_err(|e| {
      IxGitError::InvalidPointer { reason: e.to_string() }
    })?;
    if self.chunk_size != B2M16_CHUNK_SIZE_U32 {
      return Err(IxGitError::InvalidPointer {
        reason: format!(
          "unsupported IXPT v1.0 chunk_size {} (expected {})",
          self.chunk_size, B2M16_CHUNK_SIZE_U32
        ),
      });
    }
    Ok(())
  }

  /// Encodes this pointer into canonical `E9 03` `IXPT v1.0` binary format
  /// (exact **`152 B`** when `fetch_hints` is empty).
  pub fn encode(&self) -> Result<Vec<u8>> {
    self.validate()?;
    let hints_len: usize = self.fetch_hints.iter().map(|h| 4 + h.len()).sum();
    let mut out = Vec::with_capacity(IXPT_V10_BASE_LEN + hints_len);
    out.extend_from_slice(&TAG_GIT_POINTER);
    out.extend_from_slice(&self.version.to_bytes());
    out.push(self.object_kind.as_u8());
    out.push(self.object_class.as_u8());
    out.extend_from_slice(&[0u8, 0u8]);
    out.extend_from_slice(self.b2m16_root.as_bytes());
    out.extend_from_slice(self.outboard_addr.as_bytes());
    out.extend_from_slice(&self.byte_len.to_le_bytes());
    out.extend_from_slice(&self.chunk_size.to_le_bytes());
    let hint_count = u32::try_from(self.fetch_hints.len()).map_err(|e| {
      IxGitError::InvalidPointer {
        reason: format!("too many fetch_hints in IXPT v1.0 record: {e}"),
      }
    })?;
    out.extend_from_slice(&hint_count.to_le_bytes());
    for hint in &self.fetch_hints {
      let len =
        u32::try_from(hint.len()).map_err(|e| IxGitError::InvalidPointer {
          reason: format!("fetch_hint exceeds u32::MAX bytes: {e}"),
        })?;
      out.extend_from_slice(&len.to_le_bytes());
      out.extend_from_slice(hint.as_bytes());
    }
    debug_assert!(
      !self.fetch_hints.is_empty() || out.len() == IXPT_V10_BASE_LEN
    );
    Ok(out)
  }

  /// Decodes canonical `E9 03` `IXPT v1.0` bytes, failing closed on any bad
  /// tag, dev/mismatched `IxVersion`, unknown kind/class, non-zero reserved
  /// bytes, wrong chunk_size, truncation, invalid UTF-8, or trailing bytes.
  pub fn decode(bytes: &[u8]) -> Result<Self> {
    let err =
      |reason: &str| IxGitError::InvalidPointer { reason: reason.to_owned() };
    if bytes.len() < IXPT_V10_BASE_LEN {
      return Err(err("truncated IXPT v1.0 header (< 152 bytes)"));
    }
    if bytes[0..2] != TAG_GIT_POINTER {
      return Err(IxGitError::InvalidPointer {
        reason: format!(
          "invalid IXPT v1.0 tag [{:#04x}, {:#04x}] (expected [0xE9, 0x03])",
          bytes[0], bytes[1]
        ),
      });
    }
    let version = IxVersion::read_at(bytes, 2)
      .and_then(IxVersion::validate_production)
      .map_err(|e| IxGitError::InvalidPointer { reason: e.to_string() })?;
    let object_kind = ObjectKind::try_from_u8(bytes[4]).map_err(|bad| {
      IxGitError::InvalidPointer {
        reason: format!("unknown IXPT v1.0 object_kind {bad}"),
      }
    })?;
    let object_class = ObjectClass::try_from_u8(bytes[5]).map_err(|bad| {
      IxGitError::InvalidPointer {
        reason: format!("unknown IXPT v1.0 object_class {bad}"),
      }
    })?;
    if bytes[6] != 0 || bytes[7] != 0 {
      return Err(err("non-zero reserved bytes in IXPT v1.0 header"));
    }
    let b2m16_root = Address::from_slice(&bytes[8..72]).map_err(|e| {
      IxGitError::InvalidPointer { reason: format!("invalid b2m16_root: {e}") }
    })?;
    let outboard_addr = Address::from_slice(&bytes[72..136]).map_err(|e| {
      IxGitError::InvalidPointer {
        reason: format!("invalid outboard_addr: {e}"),
      }
    })?;
    let byte_len =
      u64::from_le_bytes(bytes[136..144].try_into().expect("8-byte byte_len"));
    let chunk_size = u32::from_le_bytes(
      bytes[144..148].try_into().expect("4-byte chunk_size"),
    );
    let hint_count = u32::from_le_bytes(
      bytes[148..152].try_into().expect("4-byte hint_count"),
    ) as usize;

    let mut pos = IXPT_V10_BASE_LEN;
    let mut fetch_hints = Vec::with_capacity(hint_count.min(64));
    for _ in 0..hint_count {
      if pos + 4 > bytes.len() {
        return Err(err("truncated fetch_hint length"));
      }
      let hlen = u32::from_le_bytes(
        bytes[pos..pos + 4].try_into().expect("4-byte hint len"),
      ) as usize;
      pos += 4;
      if pos.checked_add(hlen).is_none_or(|end| end > bytes.len()) {
        return Err(err("truncated fetch_hint payload"));
      }
      let hint = std::str::from_utf8(&bytes[pos..pos + hlen])
        .map_err(|e| IxGitError::InvalidPointer {
          reason: format!("non-UTF-8 fetch_hint: {e}"),
        })?
        .to_owned();
      pos += hlen;
      fetch_hints.push(hint);
    }
    if pos != bytes.len() {
      return Err(err("trailing bytes after IXPT v1.0 record"));
    }

    let rec = Self {
      version,
      object_kind,
      object_class,
      b2m16_root,
      outboard_addr,
      byte_len,
      chunk_size,
      fetch_hints,
    };
    rec.validate()?;
    Ok(rec)
  }
}

/// Entry stored under `refs/ix/store/v1.0/objects` for a `64 B` `B2M16` address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoredObject {
  /// Raw payload verified to hash to its `64 B` `B2M16` tree address.
  Inline(Vec<u8>),
  /// Canonical `152 B` `E9 03` `IXPT v1.0` pointer referencing external `B2M16` chunks in `IxStore v10`.
  Pointer(IxPtrV10),
}

/// Input item for [`IxGitRepo::object_put_batch`].
#[derive(Clone, Debug)]
pub struct ObjectPutItem {
  pub bytes: Vec<u8>,
  pub kind: ObjectKind,
  pub class: ObjectClass,
  pub fetch_hints: Vec<String>,
}

impl ObjectPutItem {
  #[must_use]
  pub fn raw(bytes: Vec<u8>) -> Self {
    Self {
      bytes,
      kind: ObjectKind::Raw,
      class: ObjectClass::Metadata,
      fetch_hints: Vec::new(),
    }
  }

  #[must_use]
  pub fn classified(
    bytes: Vec<u8>,
    kind: ObjectKind,
    class: ObjectClass,
    fetch_hints: Vec<String>,
  ) -> Self {
    Self { bytes, kind, class, fetch_hints }
  }
}

/// Outcome returned per item inserted into `refs/ix/store/v1.0/objects`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PutObjectOutcome {
  /// Stored inline at `<b0>/<b1>/<124-hex>`.
  Inline { address: Address, blob_oid: GitOid },
  /// Stored as a canonical `152 B` `E9 03` `IXPT v1.0` `.ixptr` record at
  /// `<b0>/<b1>/<124-hex>.ixptr`; raw bytes were NOT written into the Git ODB.
  Pointer {
    address: Address,
    pointer_blob_oid: GitOid,
    record: Box<IxPtrV10>,
    outboard: Box<GeneratedOutboard>,
  },
}

impl PutObjectOutcome {
  #[must_use]
  pub const fn address(&self) -> Address {
    match self {
      Self::Inline { address, .. } | Self::Pointer { address, .. } => *address,
    }
  }

  #[must_use]
  pub const fn is_pointer(&self) -> bool {
    matches!(self, Self::Pointer { .. })
  }
}

/// Trait implemented by chunk/outboard providers (such as [`DualStoreHydrator`]
/// over `IxStore v10`) to hydrate `IXPT v1.0` pointers with `16 KiB` `B2M16` verification.
pub trait ObjectHydrator: Send + Sync {
  /// Fetches the pre-order `E9 08` `B2M16` outboard bytes for `ptr`.
  fn fetch_outboard(&self, ptr: &IxPtrV10) -> Result<Vec<u8>>;

  /// Fetches chunk `chunk_index` (`<= 16_384` bytes) for `ptr`.
  fn fetch_chunk(&self, ptr: &IxPtrV10, chunk_index: u64) -> Result<Vec<u8>>;

  /// Hydrates `ptr` chunk-by-chunk, invoking `on_verified_chunk` **strictly after**
  /// fail-closed `16 KiB` `B2M16` verification succeeds.
  fn hydrate_stream<F>(
    &self,
    ptr: &IxPtrV10,
    mut on_verified_chunk: F,
  ) -> Result<()>
  where
    Self: Sized,
    F: FnMut(u64, &[u8]) -> Result<()>,
  {
    let outboard_bytes = self.fetch_outboard(ptr)?;
    let verified = VerifiedB2m16Outboard::verify_new(
      ptr.b2m16_root,
      &ptr.outboard_addr,
      ptr.byte_len,
      outboard_bytes,
    )?;
    let total_chunks = verified.num_chunks();
    let mut stream = verified.into_stream_verifier();
    for chunk_idx in 0..total_chunks {
      let chunk = self.fetch_chunk(ptr, chunk_idx)?;
      stream.verify_next_chunk(&chunk)?;
      on_verified_chunk(chunk_idx, &chunk)?;
    }
    stream.finish()
  }

  /// Hydrates `ptr` completely into memory after verifying the `E9 08` outboard
  /// and every `16 KiB` `B2M16` chunk.
  fn hydrate_verified(&self, ptr: &IxPtrV10) -> Result<Vec<u8>>
  where
    Self: Sized,
  {
    let cap = usize::try_from(ptr.byte_len).map_err(|e| {
      IxGitError::InvalidPointer {
        reason: format!("pointer byte_len {} exceeds usize: {e}", ptr.byte_len),
      }
    })?;
    let mut out = Vec::with_capacity(cap);
    self.hydrate_stream(ptr, |_idx, chunk| {
      out.extend_from_slice(chunk);
      Ok(())
    })?;
    Ok(out)
  }
}

/// Object-safe hydration helper usable with `&dyn ObjectHydrator`.
pub fn hydrate_pointer_verified(
  ptr: &IxPtrV10,
  hydrator: &dyn ObjectHydrator,
) -> Result<Vec<u8>> {
  let outboard_bytes = hydrator.fetch_outboard(ptr)?;
  let verified = VerifiedB2m16Outboard::verify_new(
    ptr.b2m16_root,
    &ptr.outboard_addr,
    ptr.byte_len,
    outboard_bytes,
  )?;
  let total_chunks = verified.num_chunks();
  let cap =
    usize::try_from(ptr.byte_len).map_err(|e| IxGitError::InvalidPointer {
      reason: format!("pointer byte_len {} exceeds usize: {e}", ptr.byte_len),
    })?;
  let mut out = Vec::with_capacity(cap);
  let mut stream = verified.into_stream_verifier();
  for chunk_idx in 0..total_chunks {
    let chunk = hydrator.fetch_chunk(ptr, chunk_idx)?;
    stream.verify_next_chunk(&chunk)?;
    out.extend_from_slice(&chunk);
  }
  stream.finish()?;
  Ok(out)
}

/// Direct `IxStore v10` (`ix_common::store::DualStore`) hydrator backing `IXPT v1.0` pointers.
#[derive(Clone, Debug)]
pub struct DualStoreHydrator {
  store: DualStore,
}

impl DualStoreHydrator {
  #[must_use]
  pub const fn new(store: DualStore) -> Self {
    Self { store }
  }

  #[must_use]
  pub const fn store(&self) -> &DualStore {
    &self.store
  }

  /// Persists raw payload bytes and their `E9 08` outboard into `IxStore v10`.
  pub fn persist_payload_and_outboard(
    &self,
    bytes: &[u8],
    outboard: &GeneratedOutboard,
  ) -> Result<()> {
    self.store.write_v10_at(&outboard.b2m16_root, bytes)?;
    self
      .store
      .write_v10_at(&outboard.outboard_addr, &outboard.outboard_bytes)?;
    Ok(())
  }
}

impl ObjectHydrator for DualStoreHydrator {
  fn fetch_outboard(&self, ptr: &IxPtrV10) -> Result<Vec<u8>> {
    Ok(self.store.read_v10(&ptr.outboard_addr)?)
  }

  fn fetch_chunk(&self, ptr: &IxPtrV10, chunk_index: u64) -> Result<Vec<u8>> {
    let payload = self.store.read_v10(&ptr.b2m16_root)?;
    let chunk = slice_chunk(&payload, chunk_index).ok_or_else(|| {
      IxGitError::B2m16VerificationFailed {
        address: ptr.b2m16_root,
        chunk_index,
        reason: "chunk index out of range in IxStore v10 object".to_owned(),
      }
    })?;
    Ok(chunk.to_vec())
  }
}

/// High-level store contract bridging `IxStore v10` and `refs/ix/store/v1.0/objects`.
pub trait ClosureStore: Send + Sync {
  fn get_verified(&self, addr: &Address) -> Result<Vec<u8>>;
  fn has_object(&self, addr: &Address) -> Result<bool>;
  fn put_object(
    &self,
    bytes: &[u8],
    kind: ObjectKind,
    class: ObjectClass,
  ) -> Result<Address>;
  fn missing_closure(&self, roots: &[Address]) -> Result<Vec<Address>>;
  fn publish_closure(&self, roots: &[Address]) -> Result<usize>;
}

enum PreparedEntry {
  Inline { bytes: Vec<u8>, blob_oid: GitOid },
  Pointer { record: IxPtrV10, pointer_blob_oid: GitOid },
}

fn shard_parts(addr: &Address) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
  let hex = addr.hex();
  debug_assert_eq!(hex.len(), Address::HEX_LEN);
  let b = hex.as_bytes();
  let aa = b[0..2].to_vec();
  let bb = b[2..4].to_vec();
  let rest_inline = b[4..].to_vec();
  let mut rest_ptr = Vec::with_capacity(124 + IXPTR_SUFFIX.len());
  rest_ptr.extend_from_slice(&b[4..]);
  rest_ptr.extend_from_slice(IXPTR_SUFFIX.as_bytes());
  (aa, bb, rest_inline, rest_ptr)
}

impl IxGitRepo {
  /// Inserts a single payload into `refs/ix/store/v1.0/objects` applying the
  /// repo's active Class-Based 3B Git-Diet policy (`--inline-proofs`).
  pub fn object_put(
    &self,
    bytes: &[u8],
    kind: ObjectKind,
    class: ObjectClass,
    fetch_hints: Vec<String>,
  ) -> Result<PutObjectOutcome> {
    let mut outcomes = self.object_put_batch(&[ObjectPutItem::classified(
      bytes.to_vec(),
      kind,
      class,
      fetch_hints,
    )])?;
    Ok(outcomes.pop().expect("single item produces single outcome"))
  }

  /// Inserts a single payload using Class-Based 3B policy AND automatically
  /// persists raw payload + `E9 08` outboard into `IxStore v10` whenever an
  /// `IXPT v1.0` pointer is emitted!
  pub fn object_put_with_store(
    &self,
    bytes: &[u8],
    kind: ObjectKind,
    class: ObjectClass,
    fetch_hints: Vec<String>,
    store: &DualStoreHydrator,
  ) -> Result<PutObjectOutcome> {
    let outcome = self.object_put(bytes, kind, class, fetch_hints)?;
    if let PutObjectOutcome::Pointer { ref outboard, .. } = outcome {
      store.persist_payload_and_outboard(bytes, outboard)?;
    }
    Ok(outcome)
  }

  /// Atomically unions a batch of objects into `refs/ix/store/v1.0/objects`
  /// applying Class-Based 3B Git-Diet rules with up to 64 CAS retries.
  pub fn object_put_batch(
    &self,
    items: &[ObjectPutItem],
  ) -> Result<Vec<PutObjectOutcome>> {
    let _guard = self.lock_maintenance_shared()?;
    if items.is_empty() {
      return Ok(Vec::new());
    }

    let policy = self.inline_proofs_policy();
    let mut outcomes = Vec::with_capacity(items.len());
    let mut pending: BTreeMap<Address, PreparedEntry> = BTreeMap::new();

    for item in items {
      let addr = Address::hash(&item.bytes);
      let inline = should_inline_object(policy, item.class, &item.bytes);
      if inline {
        let blob_oid = match pending.get(&addr) {
          Some(PreparedEntry::Inline { bytes, blob_oid }) => {
            if bytes != &item.bytes {
              return Err(IxGitError::IntegrityMismatch {
                address: addr,
                expected: addr.hex(),
                actual: "B2M16 collision in put batch".to_owned(),
              });
            }
            *blob_oid
          },
          Some(PreparedEntry::Pointer { .. }) => {
            return Err(IxGitError::CorruptRepository {
              reason: format!(
                "address {} mixed inline and pointer in same batch",
                addr.hex()
              ),
            });
          },
          None => {
            let oid = self.write_blob(&item.bytes)?;
            pending.insert(
              addr,
              PreparedEntry::Inline {
                bytes: item.bytes.clone(),
                blob_oid: oid,
              },
            );
            oid
          },
        };
        outcomes.push(PutObjectOutcome::Inline { address: addr, blob_oid });
      } else {
        let outboard = generate_outboard(&item.bytes);
        debug_assert_eq!(outboard.b2m16_root, addr);
        let record = IxPtrV10::from_outboard(
          &outboard,
          item.kind,
          item.class,
          item.fetch_hints.clone(),
        )?;
        let ptr_bytes = record.encode()?;
        let pointer_blob_oid = match pending.get(&addr) {
          Some(PreparedEntry::Pointer { record: prev, pointer_blob_oid }) => {
            if prev.outboard_addr != record.outboard_addr
              || prev.byte_len != record.byte_len
            {
              return Err(IxGitError::CorruptRepository {
                reason: format!(
                  "conflicting IXPT v1.0 metadata for {} in batch",
                  addr.hex()
                ),
              });
            }
            *pointer_blob_oid
          },
          Some(PreparedEntry::Inline { .. }) => {
            return Err(IxGitError::CorruptRepository {
              reason: format!(
                "address {} mixed inline and pointer in same batch",
                addr.hex()
              ),
            });
          },
          None => {
            let oid = self.write_blob(&ptr_bytes)?;
            pending.insert(
              addr,
              PreparedEntry::Pointer {
                record: record.clone(),
                pointer_blob_oid: oid,
              },
            );
            oid
          },
        };
        outcomes.push(PutObjectOutcome::Pointer {
          address: addr,
          pointer_blob_oid,
          record: Box::new(record),
          outboard: Box::new(outboard),
        });
      }
    }

    self.commit_pending_objects(&pending)?;
    Ok(outcomes)
  }

  /// Publishes pre-built [`IxPtrV10`] records directly into `refs/ix/store/v1.0/objects`.
  pub fn object_put_pointers(
    &self,
    pointers: &[IxPtrV10],
  ) -> Result<Vec<GitOid>> {
    let _guard = self.lock_maintenance_shared()?;
    if pointers.is_empty() {
      return Ok(Vec::new());
    }
    let mut oids = Vec::with_capacity(pointers.len());
    let mut pending: BTreeMap<Address, PreparedEntry> = BTreeMap::new();
    for ptr in pointers {
      let encoded = ptr.encode()?;
      let oid = self.write_blob(&encoded)?;
      oids.push(oid);
      pending.entry(ptr.b2m16_root).or_insert_with(|| PreparedEntry::Pointer {
        record: ptr.clone(),
        pointer_blob_oid: oid,
      });
    }
    self.commit_pending_objects(&pending)?;
    Ok(oids)
  }

  fn commit_pending_objects(
    &self,
    pending: &BTreeMap<Address, PreparedEntry>,
  ) -> Result<()> {
    for attempt in 0..MAX_OBJECT_PUT_ATTEMPTS {
      let tip = self.read_ref(OBJECTS_REF)?;
      let Some(root_tree) = self.build_object_union(tip, pending)? else {
        return Ok(());
      };
      let parents: Vec<GitOid> = tip.into_iter().collect();
      let commit_oid = self.write_commit(
        root_tree,
        &parents,
        &format!("objects/v1.0: put {} object(s)", pending.len()),
      )?;
      match self.cas_ref(OBJECTS_REF, tip, commit_oid) {
        Ok(()) => return Ok(()),
        Err(IxGitError::RefConflict { .. }) => {
          if self.all_pending_reachable(pending)? {
            return Ok(());
          }
          let backoff_ms = ((attempt as u64 + 1) * 2).min(25);
          std::thread::sleep(Duration::from_millis(backoff_ms));
        },
        Err(other) => return Err(other),
      }
    }
    Err(IxGitError::Contention { attempts: MAX_OBJECT_PUT_ATTEMPTS })
  }

  fn subtree_or_empty(&self, parent: &TreeMap, name: &[u8]) -> Result<TreeMap> {
    match parent.get(name) {
      Some((mode, oid)) => {
        if *mode != gix::objs::tree::EntryKind::Tree.into() {
          return Err(IxGitError::CorruptRepository {
            reason: format!(
              "object store shard `{}` is not a tree",
              String::from_utf8_lossy(name)
            ),
          });
        }
        self.read_tree(*oid)
      },
      None => Ok(TreeMap::new()),
    }
  }

  fn build_object_union(
    &self,
    tip: Option<GitOid>,
    pending: &BTreeMap<Address, PreparedEntry>,
  ) -> Result<Option<GitOid>> {
    let mut root = match tip {
      Some(commit_oid) => {
        let info = self.read_commit(commit_oid)?;
        self.read_tree(info.tree)?
      },
      None => TreeMap::new(),
    };

    let mut mids: BTreeMap<Vec<u8>, TreeMap> = BTreeMap::new();
    let mut leaves: BTreeMap<(Vec<u8>, Vec<u8>), TreeMap> = BTreeMap::new();
    let mut changed = false;

    for (addr, entry) in pending {
      let (aa, bb, rest_inline, rest_ptr) = shard_parts(addr);
      if !mids.contains_key(&aa) {
        mids.insert(aa.clone(), self.subtree_or_empty(&root, &aa)?);
      }
      let key = (aa.clone(), bb.clone());
      if !leaves.contains_key(&key) {
        let mid = &mids[&aa];
        leaves.insert(key.clone(), self.subtree_or_empty(mid, &bb)?);
      }
      let leaf = leaves.get_mut(&key).expect("leaf inserted");

      match entry {
        PreparedEntry::Inline { bytes, blob_oid } => {
          if leaf.contains_key(&rest_ptr) {
            return Err(IxGitError::CorruptRepository {
              reason: format!(
                "object {} has conflicting .ixptr entry for inline put",
                addr.hex()
              ),
            });
          }
          if let Some((mode, existing_oid)) = leaf.get(&rest_inline) {
            if *mode != gix::objs::tree::EntryKind::Blob.into() {
              return Err(IxGitError::CorruptRepository {
                reason: format!(
                  "object {} tree entry is not a blob",
                  addr.hex()
                ),
              });
            }
            let existing_bytes =
              self.read_and_verify_inline(addr, *existing_oid)?;
            if existing_bytes != *bytes {
              return Err(IxGitError::IntegrityMismatch {
                address: *addr,
                expected: addr.hex(),
                actual: "existing inline blob differs".to_owned(),
              });
            }
            continue;
          }
          leaf.insert(
            rest_inline,
            (gix::objs::tree::EntryKind::Blob.into(), *blob_oid),
          );
          changed = true;
        },
        PreparedEntry::Pointer { record, pointer_blob_oid } => {
          if leaf.contains_key(&rest_inline) {
            return Err(IxGitError::CorruptRepository {
              reason: format!(
                "object {} has conflicting inline entry for pointer put",
                addr.hex()
              ),
            });
          }
          if let Some((mode, existing_oid)) = leaf.get(&rest_ptr) {
            if *mode != gix::objs::tree::EntryKind::Blob.into() {
              return Err(IxGitError::CorruptRepository {
                reason: format!(
                  "pointer {} tree entry is not a blob",
                  addr.hex()
                ),
              });
            }
            let existing_ptr =
              self.read_and_verify_pointer(addr, *existing_oid)?;
            if existing_ptr.outboard_addr != record.outboard_addr
              || existing_ptr.byte_len != record.byte_len
            {
              return Err(IxGitError::IntegrityMismatch {
                address: *addr,
                expected: record.outboard_addr.hex(),
                actual: existing_ptr.outboard_addr.hex(),
              });
            }
            continue;
          }
          leaf.insert(
            rest_ptr,
            (gix::objs::tree::EntryKind::Blob.into(), *pointer_blob_oid),
          );
          changed = true;
        },
      }
    }

    if !changed {
      return Ok(None);
    }

    for ((aa, bb), leaf) in &leaves {
      let leaf_oid = self.write_tree(leaf)?;
      let mid = mids.get_mut(aa).expect("mid loaded with leaf");
      mid.insert(
        bb.clone(),
        (gix::objs::tree::EntryKind::Tree.into(), leaf_oid),
      );
    }
    for (aa, mid) in &mids {
      let mid_oid = self.write_tree(mid)?;
      root
        .insert(aa.clone(), (gix::objs::tree::EntryKind::Tree.into(), mid_oid));
    }
    let root_oid = self.write_tree(&root)?;
    Ok(Some(root_oid))
  }

  fn all_pending_reachable(
    &self,
    pending: &BTreeMap<Address, PreparedEntry>,
  ) -> Result<bool> {
    let Some(tip) = self.read_ref(OBJECTS_REF)? else {
      return Ok(false);
    };
    let root_tree = self.read_commit(tip)?.tree;
    for (addr, entry) in pending {
      match self.lookup_at_tree(root_tree, addr)? {
        None => return Ok(false),
        Some(RawLeafEntry::Inline(oid)) => match entry {
          PreparedEntry::Inline { bytes, .. } => {
            let actual = self.read_and_verify_inline(addr, oid)?;
            if actual != *bytes {
              return Err(IxGitError::IntegrityMismatch {
                address: *addr,
                expected: addr.hex(),
                actual: "content differs".to_owned(),
              });
            }
          },
          PreparedEntry::Pointer { .. } => {
            return Err(IxGitError::CorruptRepository {
              reason: format!(
                "conflicting inline/pointer entry for {}",
                addr.hex()
              ),
            });
          },
        },
        Some(RawLeafEntry::Pointer(oid)) => match entry {
          PreparedEntry::Pointer { record, .. } => {
            let existing = self.read_and_verify_pointer(addr, oid)?;
            if existing.outboard_addr != record.outboard_addr
              || existing.byte_len != record.byte_len
            {
              return Err(IxGitError::IntegrityMismatch {
                address: *addr,
                expected: record.outboard_addr.hex(),
                actual: existing.outboard_addr.hex(),
              });
            }
          },
          PreparedEntry::Inline { .. } => {
            return Err(IxGitError::CorruptRepository {
              reason: format!(
                "conflicting inline/pointer entry for {}",
                addr.hex()
              ),
            });
          },
        },
      }
    }
    Ok(true)
  }

  fn lookup_at_tree(
    &self,
    root_tree: GitOid,
    addr: &Address,
  ) -> Result<Option<RawLeafEntry>> {
    let (aa, bb, rest_inline, rest_ptr) = shard_parts(addr);
    let root = self.read_tree(root_tree)?;
    let Some((mid_mode, mid_oid)) = root.get(&aa) else {
      return Ok(None);
    };
    if *mid_mode != gix::objs::tree::EntryKind::Tree.into() {
      return Err(IxGitError::CorruptRepository {
        reason: format!("first shard for {} is not a tree", addr.hex()),
      });
    }
    let mid = self.read_tree(*mid_oid)?;
    let Some((leaf_mode, leaf_oid)) = mid.get(&bb) else {
      return Ok(None);
    };
    if *leaf_mode != gix::objs::tree::EntryKind::Tree.into() {
      return Err(IxGitError::CorruptRepository {
        reason: format!("second shard for {} is not a tree", addr.hex()),
      });
    }
    let leaf = self.read_tree(*leaf_oid)?;
    let inline_hit = leaf.get(&rest_inline);
    let ptr_hit = leaf.get(&rest_ptr);
    match (inline_hit, ptr_hit) {
      (Some(_), Some(_)) => Err(IxGitError::CorruptRepository {
        reason: format!(
          "object {} has both inline and .ixptr entries",
          addr.hex()
        ),
      }),
      (Some((mode, oid)), None) => {
        if *mode != gix::objs::tree::EntryKind::Blob.into() {
          return Err(IxGitError::CorruptRepository {
            reason: format!("inline entry for {} is not a blob", addr.hex()),
          });
        }
        Ok(Some(RawLeafEntry::Inline(*oid)))
      },
      (None, Some((mode, oid))) => {
        if *mode != gix::objs::tree::EntryKind::Blob.into() {
          return Err(IxGitError::CorruptRepository {
            reason: format!("pointer entry for {} is not a blob", addr.hex()),
          });
        }
        Ok(Some(RawLeafEntry::Pointer(*oid)))
      },
      (None, None) => Ok(None),
    }
  }

  fn read_and_verify_inline(
    &self,
    addr: &Address,
    blob_oid: GitOid,
  ) -> Result<Vec<u8>> {
    let size = self.blob_size(blob_oid)?;
    if size > INLINE_MILESTONE_PROOF_MAX_BYTES as u64 {
      return Err(IxGitError::CorruptRepository {
        reason: format!(
          "inline blob {} has {} bytes exceeding {} hard ceiling",
          addr.hex(),
          size,
          INLINE_MILESTONE_PROOF_MAX_BYTES
        ),
      });
    }
    let bytes = self.read_blob(blob_oid)?;
    let actual = Address::hash(&bytes);
    if &actual != addr {
      return Err(IxGitError::IntegrityMismatch {
        address: *addr,
        expected: addr.hex(),
        actual: actual.hex(),
      });
    }
    Ok(bytes)
  }

  fn read_and_verify_pointer(
    &self,
    addr: &Address,
    blob_oid: GitOid,
  ) -> Result<IxPtrV10> {
    let bytes = self.read_blob(blob_oid)?;
    let record = IxPtrV10::decode(&bytes)?;
    if &record.b2m16_root != addr {
      return Err(IxGitError::IntegrityMismatch {
        address: *addr,
        expected: addr.hex(),
        actual: record.b2m16_root.hex(),
      });
    }
    Ok(record)
  }

  /// Looks up `addr` in `refs/ix/store/v1.0/objects`, verifying `B2M16(blob) == addr`
  /// for inline blobs or decoding & binding the canonical `152 B` `E9 03` `IXPT v1.0` pointer.
  pub fn object_get_entry(&self, addr: &Address) -> Result<Option<StoredObject>> {
    let _guard = self.lock_maintenance_shared()?;
    let Some(tip) = self.read_ref(OBJECTS_REF)? else {
      return Ok(None);
    };
    let root_tree = self.read_commit(tip)?.tree;
    match self.lookup_at_tree(root_tree, addr)? {
      None => Ok(None),
      Some(RawLeafEntry::Inline(oid)) => {
        Ok(Some(StoredObject::Inline(self.read_and_verify_inline(addr, oid)?)))
      },
      Some(RawLeafEntry::Pointer(oid)) => Ok(Some(StoredObject::Pointer(
        self.read_and_verify_pointer(addr, oid)?,
      ))),
    }
  }

  /// Reads and verifies an inline object from `refs/ix/store/v1.0/objects`.
  pub fn object_get_inline(&self, addr: &Address) -> Result<Vec<u8>> {
    match self.object_get_entry(addr)? {
      Some(StoredObject::Inline(bytes)) => Ok(bytes),
      Some(StoredObject::Pointer(_)) => Err(IxGitError::InvalidPointer {
        reason: format!(
          "object {} is stored as IXPT v1.0 .ixptr; supply an ObjectHydrator",
          addr.hex()
        ),
      }),
      None => Err(IxGitError::ObjectNotFound(*addr)),
    }
  }

  /// Reads and cryptographically verifies an object, hydrating `IXPT v1.0`
  /// pointers through `hydrator` with `16 KiB` `B2M16` chunk verification.
  pub fn object_get_verified(
    &self,
    addr: &Address,
    hydrator: Option<&dyn ObjectHydrator>,
  ) -> Result<Vec<u8>> {
    match self.object_get_entry(addr)? {
      Some(StoredObject::Inline(bytes)) => Ok(bytes),
      Some(StoredObject::Pointer(ptr)) => {
        let Some(hydrator) = hydrator else {
          return Err(IxGitError::InvalidPointer {
            reason: format!(
              "object {} is an IXPT v1.0 pointer and requires an ObjectHydrator",
              addr.hex()
            ),
          });
        };
        hydrate_pointer_verified(&ptr, hydrator)
      },
      None => Err(IxGitError::ObjectNotFound(*addr)),
    }
  }

  /// Returns `true` if `addr` is present (inline or `.ixptr`) and passes integrity verification.
  pub fn object_has(&self, addr: &Address) -> Result<bool> {
    Ok(self.object_get_entry(addr)?.is_some())
  }

  /// Returns the raw Git blob OID and whether it is a `.ixptr` pointer for `addr`.
  pub fn object_git_blob_info(
    &self,
    addr: &Address,
  ) -> Result<Option<(GitOid, bool)>> {
    let _guard = self.lock_maintenance_shared()?;
    let Some(tip) = self.read_ref(OBJECTS_REF)? else {
      return Ok(None);
    };
    let root_tree = self.read_commit(tip)?.tree;
    match self.lookup_at_tree(root_tree, addr)? {
      None => Ok(None),
      Some(RawLeafEntry::Inline(oid)) => Ok(Some((oid, false))),
      Some(RawLeafEntry::Pointer(oid)) => Ok(Some((oid, true))),
    }
  }

  /// Returns the subset of `addrs` currently absent from `refs/ix/store/v1.0/objects`.
  pub fn missing_objects(&self, addrs: &[Address]) -> Result<Vec<Address>> {
    let _guard = self.lock_maintenance_shared()?;
    let Some(tip) = self.read_ref(OBJECTS_REF)? else {
      return Ok(addrs.to_vec());
    };
    let root_tree = self.read_commit(tip)?.tree;
    let mut missing = Vec::new();
    for addr in addrs {
      if self.lookup_at_tree(root_tree, addr)?.is_none() {
        missing.push(*addr);
      }
    }
    Ok(missing)
  }
}

enum RawLeafEntry {
  Inline(GitOid),
  Pointer(GitOid),
}
