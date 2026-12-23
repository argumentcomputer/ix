//! Deterministic `v0.5 -> v0.6` migration manifest (`E9 11`, `IxVersion [0x00, 0x06]`).
//!
//! Mirrors `Ix/Migrate/V05ToV10.lean` byte-for-byte:
//! ```text
//! [0xE9, 0x11, 0x00, 0x06]
//! source_env_root : [u8; 32]      (v0.5 BLAKE3 root)
//! target_env_root : [u8; 64]      (v1.0 B2M16 / MerkleV1 root)
//! entry_count     : TagN(0)
//! entries         : entry_count * (old_addr[32], new_addr[64], kind:u8)
//! ```
//! Entries are strictly sorted by `(old_addr, kind)` with zero duplicates, so
//! identical migrations always emit bit-identical `E9 11` manifests.

use std::collections::BTreeMap;

use ix_common::address::{Address, AddressV1};
use ix_common::version::IxVersion;

use crate::claim_v1::{ClaimContextV1, ClaimV1, CompileClaimV1, CompilePolicyV1};
use crate::comm::{Comm, CommV1};
use crate::merkle::{merkle_root_canonical, merkle_root_canonical_v1};
use crate::proof::{Claim, ClaimContext};
use crate::tag::TagN;
use crate::tag_registry::{ObjectTag, encode_header};

/// Object category recorded in an `E9 11` migration manifest entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MigratedKind {
  Const = 0,
  Blob = 1,
  Comm = 2,
  Claim = 3,
  Name = 4,
}

impl MigratedKind {
  pub const fn from_u8(v: u8) -> Option<Self> {
    match v {
      0 => Some(Self::Const),
      1 => Some(Self::Blob),
      2 => Some(Self::Comm),
      3 => Some(Self::Claim),
      4 => Some(Self::Name),
      _ => None,
    }
  }
}

/// One deterministic mapping from a `v0.5` 32-byte address to its `v1.0` 64-byte address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationEntry {
  pub old_addr: Address,
  pub new_addr: AddressV1,
  pub kind: MigratedKind,
}

/// Canonical `E9 11` `MigrationManifest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationManifest {
  pub version: IxVersion,
  pub source_env_root: Address,
  pub target_env_root: AddressV1,
  pub entries: Vec<MigrationEntry>,
}

impl MigrationManifest {
  /// Build a canonical sorted manifest, rejecting duplicate `(old_addr, kind)` keys.
  pub fn build(
    source_env_root: Address,
    target_env_root: AddressV1,
    mut entries: Vec<MigrationEntry>,
  ) -> Result<Self, String> {
    entries.sort_by(|a, b| {
      a.old_addr
        .cmp(&b.old_addr)
        .then_with(|| a.kind.cmp(&b.kind))
        .then_with(|| a.new_addr.cmp(&b.new_addr))
    });
    for w in entries.windows(2) {
      if w[0].old_addr == w[1].old_addr && w[0].kind == w[1].kind {
        return Err(format!(
          "MigrationManifest: duplicate entry for {} ({:?})",
          w[0].old_addr.hex(),
          w[0].kind
        ));
      }
    }
    Ok(Self {
      version: IxVersion::CURRENT,
      source_env_root,
      target_env_root,
      entries,
    })
  }

  /// Build directly from `(old_addr, new_addr, kind)` entries, computing both
  /// canonical Merkle roots (`Merkle` v0.5 and `MerkleV1` 128B-join v1.0).
  pub fn from_entries(entries: Vec<MigrationEntry>) -> Result<Self, String> {
    let old_addrs: Vec<Address> = entries.iter().map(|e| e.old_addr.clone()).collect();
    let new_addrs: Vec<AddressV1> = entries.iter().map(|e| e.new_addr).collect();
    let source_env_root = merkle_root_canonical(&old_addrs)
      .unwrap_or_else(|| Address::from_slice(&[0u8; 32]).unwrap());
    let target_env_root = merkle_root_canonical_v1(&new_addrs).unwrap_or(AddressV1::ZERO);
    Self::build(source_env_root, target_env_root, entries)
  }

  /// Encode to canonical `E9 11` wire bytes.
  pub fn encode(&self) -> Result<Vec<u8>, String> {
    for w in self.entries.windows(2) {
      let ord = w[0]
        .old_addr
        .cmp(&w[1].old_addr)
        .then_with(|| w[0].kind.cmp(&w[1].kind));
      if ord != std::cmp::Ordering::Less {
        return Err("MigrationManifest::encode: entries must be strictly sorted".into());
      }
    }
    let mut out = encode_header(ObjectTag::MigrationManifest, self.version);
    out.extend_from_slice(self.source_env_root.as_bytes());
    out.extend_from_slice(self.target_env_root.as_bytes());
    TagN::put(0, 0, self.entries.len() as u64, &mut out);
    for e in &self.entries {
      out.extend_from_slice(e.old_addr.as_bytes());
      out.extend_from_slice(e.new_addr.as_bytes());
      out.push(e.kind as u8);
    }
    Ok(out)
  }

  /// Decode and strictly validate an `E9 11` `MigrationManifest`.
  pub fn decode(bytes: &[u8], max_minor: Option<u8>) -> Result<Self, String> {
    if bytes.len() < 4 {
      return Err("MigrationManifest: truncated header".into());
    }
    if bytes[0] != 0xE9 || bytes[1] != 0x11 {
      return Err(format!(
        "MigrationManifest: wrong tag [{:#04x}, {:#04x}]",
        bytes[0], bytes[1]
      ));
    }
    let ver = IxVersion::read_at(bytes, 2).map_err(|e| format!("MigrationManifest: {e}"))?;
    let ver = match max_minor {
      Some(m) => ver.validate_supported(m),
      None => ver.validate_production(),
    }
    .map_err(|e| format!("MigrationManifest: {e}"))?;
    let mut cur = &bytes[4..];
    if cur.len() < 32 + 64 {
      return Err("MigrationManifest: truncated roots".into());
    }
    let source_env_root = Address::from_slice(&cur[..32]).unwrap();
    let target_env_root = AddressV1::from_slice(&cur[32..96]).unwrap();
    cur = &cur[96..];
    let count = TagN::get(0, &mut cur)?.value;
    let entry_width = 32usize + 64 + 1;
    let needed = usize::try_from(count)
      .ok()
      .and_then(|c| c.checked_mul(entry_width))
      .ok_or("MigrationManifest: entry count overflow")?;
    if cur.len() != needed {
      return Err(format!(
        "MigrationManifest: expected {needed} entry bytes, got {}",
        cur.len()
      ));
    }
    let mut entries = Vec::with_capacity(usize::try_from(count).unwrap());
    let mut prev: Option<(Address, MigratedKind)> = None;
    for _ in 0..count {
      let old_addr = Address::from_slice(&cur[..32]).unwrap();
      let new_addr = AddressV1::from_slice(&cur[32..96]).unwrap();
      let kind_byte = cur[96];
      cur = &cur[entry_width..];
      let kind = MigratedKind::from_u8(kind_byte)
        .ok_or_else(|| format!("MigrationManifest: invalid kind {kind_byte}"))?;
      if let Some((ref p_addr, p_kind)) = prev {
        let ord = p_addr.cmp(&old_addr).then_with(|| p_kind.cmp(&kind));
        if ord != std::cmp::Ordering::Less {
          return Err("MigrationManifest: entries not strictly sorted".into());
        }
      }
      prev = Some((old_addr.clone(), kind));
      entries.push(MigrationEntry { old_addr, new_addr, kind });
    }
    Ok(Self { version: ver, source_env_root, target_env_root, entries })
  }

  /// Compute the `B2M16` content address of this canonical manifest.
  pub fn address(&self) -> Result<AddressV1, String> {
    Ok(AddressV1::hash(&self.encode()?))
  }
}

/// Migrate a `v0.5` `Comm` using an explicit `old -> new` address map.
pub fn migrate_comm_v05_to_v10(
  comm: &Comm,
  map: &BTreeMap<Address, AddressV1>,
) -> Result<CommV1, String> {
  let secret = *map
    .get(&comm.secret)
    .ok_or_else(|| format!("migrate_comm: unmapped secret {}", comm.secret.hex()))?;
  let payload = *map
    .get(&comm.payload)
    .ok_or_else(|| format!("migrate_comm: unmapped payload {}", comm.payload.hex()))?;
  Ok(CommV1::new(secret, payload))
}

fn map_addr(a: &Address, map: &BTreeMap<Address, AddressV1>) -> Result<AddressV1, String> {
  map
    .get(a)
    .copied()
    .ok_or_else(|| format!("migrate_claim: unmapped address {}", a.hex()))
}

fn map_opt_addr(
  a: &Option<Address>,
  map: &BTreeMap<Address, AddressV1>,
) -> Result<Option<AddressV1>, String> {
  a.as_ref().map(|x| map_addr(x, map)).transpose()
}

fn map_ctx(
  ctx: &ClaimContext,
  map: &BTreeMap<Address, AddressV1>,
) -> Result<ClaimContextV1, String> {
  Ok(ClaimContextV1 {
    spec: map_addr(&ctx.spec, map)?,
    binding: map_addr(&ctx.binding, map)?,
    axioms: map_opt_addr(&ctx.axioms, map)?,
    binding_assumed: ctx.binding_assumed,
    literal_class: ctx.literal_class,
  })
}

/// Migrate a `v0.5` `Claim` (non-`Reveal`) strictly via an explicit `old -> new` map.
pub fn migrate_claim_v05_to_v10(
  claim: &Claim,
  map: &BTreeMap<Address, AddressV1>,
) -> Result<ClaimV1, String> {
  match claim {
    Claim::Eval { ctx, input, output, assumptions } => Ok(ClaimV1::Eval {
      ctx: map_ctx(ctx, map)?,
      input: map_addr(input, map)?,
      output: map_addr(output, map)?,
      assumptions: map_opt_addr(assumptions, map)?,
    }),
    Claim::Check { ctx, const_addr, assumptions } => Ok(ClaimV1::Check {
      ctx: map_ctx(ctx, map)?,
      const_addr: map_addr(const_addr, map)?,
      assumptions: map_opt_addr(assumptions, map)?,
    }),
    Claim::CheckEnv { ctx, root, assumptions } => Ok(ClaimV1::CheckEnv {
      ctx: map_ctx(ctx, map)?,
      root: map_addr(root, map)?,
      assumptions: map_opt_addr(assumptions, map)?,
    }),
    Claim::Contains { tree, const_addr } => Ok(ClaimV1::Contains {
      tree: map_addr(tree, map)?,
      const_addr: map_addr(const_addr, map)?,
    }),
    Claim::Catalog { members } => Ok(ClaimV1::Catalog { members: map_addr(members, map)? }),
    Claim::Binding { spec, binding } => Ok(ClaimV1::Binding {
      spec: map_addr(spec, map)?,
      binding: map_addr(binding, map)?,
    }),
    Claim::Reveal { .. } => Err("migrate_claim: Reveal migration requires explicit v1 info".into()),
  }
}

/// Helper to construct a `CompileClaimV1` during migration.
pub fn migrate_compile_claim(
  env: &Address,
  role_table: &Option<Address>,
  target: &Address,
  policy: CompilePolicyV1,
  abi_arity: u64,
  elf_hash: &Address,
  map: &BTreeMap<Address, AddressV1>,
) -> Result<ClaimV1, String> {
  Ok(ClaimV1::Compile(CompileClaimV1 {
    env: map_addr(env, map)?,
    role_table: map_opt_addr(role_table, map)?,
    target: map_addr(target, map)?,
    policy,
    abi_arity,
    elf_hash: map_addr(elf_hash, map)?,
  }))
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn manifest_roundtrip_512_decls_and_reject_unsorted() {
    let mut entries = Vec::with_capacity(512);
    for i in (0..512u32).rev() {
      let payload = format!("decl-{i:04}");
      entries.push(MigrationEntry {
        old_addr: Address::hash(payload.as_bytes()),
        new_addr: AddressV1::hash(payload.as_bytes()),
        kind: MigratedKind::Const,
      });
    }
    let m1 = MigrationManifest::from_entries(entries.clone()).unwrap();
    let m2 = MigrationManifest::from_entries(entries.into_iter().rev().collect()).unwrap();
    let b1 = m1.encode().unwrap();
    let b2 = m2.encode().unwrap();
    assert_eq!(b1, b2, "manifest must be deterministic regardless of input order");
    assert_eq!(&b1[..4], &[0xE9, 0x11, 0x00, 0x06]);
    let decoded = MigrationManifest::decode(&b1, Some(IxVersion::MINOR_CURRENT)).unwrap();
    assert_eq!(decoded, m1);

    // Trailing byte rejected.
    let mut ext = b1.clone();
    ext.push(0);
    assert!(MigrationManifest::decode(&ext, None).is_err());

    // Dev version rejected.
    let mut dev = b1.clone();
    dev[2] = 0xFF;
    assert!(MigrationManifest::decode(&dev, None).is_err());

    // Unsorted entries rejected on encode.
    let mut unsorted = m1.clone();
    unsorted.entries.swap(0, 1);
    assert!(unsorted.encode().is_err());
  }
}
