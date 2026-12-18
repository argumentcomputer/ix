//! Serialization for Ixon types.
//!
//! This module provides serialization/deserialization for all Ixon types
//! using the TagN integer code (`tag::TagN`) for every integer field.

#![allow(clippy::cast_possible_truncation)]
#![allow(clippy::map_err_ignore)]
#![allow(clippy::needless_pass_by_value)]

use std::sync::Arc;

use ix_common::address::Address;
use ix_common::env::{DefinitionSafety, QuotKind, ReducibilityHints};

use super::constant::{
  Axiom, BinderBlock, BinderNode, Constant, ConstantInfo, Constructor,
  ConstructorProj, DefKind, Definition, DefinitionProj, Inductive,
  InductiveProj, MutConst, Quotient, Recursor, RecursorProj, RecursorRule,
};
use super::expr::Expr;
use super::metadata::IxonByteSerde;
use super::modes::{AllMode, DefAsserts, FieldMode, FieldModes, LetMode};
use super::tag::TagN;
use super::univ::{MAX_UNIV_NODES, Univ, get_univ_within, put_univ};

// ============================================================================
// Primitive helpers
// ============================================================================

/// Cap capacity for Vec allocation during deserialization.
/// Prevents OOM from malicious/malformed input claiming huge sizes.
/// Each item requires at least 1 byte, so capacity can never exceed buffer length.
#[inline]
fn capped_capacity(count: u64, buf: &[u8]) -> usize {
  (count as usize).min(buf.len())
}

/// A §4 entry is stored under its name's hash; the §5 rows and the metadata
/// name it by that address, so a mismatch would rename them.
fn check_name_address(
  addr: &Address,
  name: &Name,
  ctx: &str,
) -> Result<(), String> {
  let computed = Address::from_blake3_hash(*name.get_hash());
  if computed != *addr {
    return Err(format!(
      "{ctx}: §4 name stored under {} hashes to {}",
      addr.hex(),
      computed.hex()
    ));
  }
  Ok(())
}

/// A §4 entry is an address and at least one byte of name component, so a
/// count the remaining buffer cannot hold is corruption: refuse it before
/// allocating for it.
fn check_name_count(count: u64, buf: &[u8], ctx: &str) -> Result<(), String> {
  if count > (buf.len() / 33) as u64 {
    return Err(format!("{ctx}: name count {count} exceeds remaining buffer"));
  }
  Ok(())
}

fn put_u8(x: u8, buf: &mut Vec<u8>) {
  buf.push(x);
}

pub(crate) fn get_u8(buf: &mut &[u8]) -> Result<u8, String> {
  match buf.split_first() {
    Some((&x, rest)) => {
      *buf = rest;
      Ok(x)
    },
    None => Err("get_u8: EOF".to_string()),
  }
}

fn put_bool(x: bool, buf: &mut Vec<u8>) {
  buf.push(if x { 1 } else { 0 });
}

fn get_bool(buf: &mut &[u8]) -> Result<bool, String> {
  match get_u8(buf)? {
    0 => Ok(false),
    1 => Ok(true),
    x => Err(format!("get_bool: invalid {x}")),
  }
}

fn put_u64(x: u64, buf: &mut Vec<u8>) {
  TagN::put(0, 0, x, buf);
}

fn get_u64(buf: &mut &[u8]) -> Result<u64, String> {
  Ok(TagN::get(0, buf)?.value)
}

fn put_bytes(bytes: &[u8], buf: &mut Vec<u8>) {
  buf.extend_from_slice(bytes);
}

fn put_address(a: &Address, buf: &mut Vec<u8>) {
  put_bytes(a.as_bytes(), buf);
}

/// Write an `Option<Address>` as `[0x00]` (None) or `[0x01][addr:32]`
/// (Some). Mirrors the Claim-side encoding in `proof.rs`.
fn put_opt_addr(opt: &Option<Address>, buf: &mut Vec<u8>) {
  match opt {
    None => buf.push(0x00),
    Some(addr) => {
      buf.push(0x01);
      buf.extend_from_slice(addr.as_bytes());
    },
  }
}

fn get_opt_addr(buf: &mut &[u8]) -> Result<Option<Address>, String> {
  match get_u8(buf)? {
    0x00 => Ok(None),
    0x01 => Ok(Some(get_address(buf)?)),
    b => Err(format!("get_opt_addr: invalid tag 0x{:02X}", b)),
  }
}

/// Read the `.ixe` header shared by every Env reader:
/// `TagN(0xE, VERSION)`, the 32-byte consts merkle root, the bundle
/// `main` pointer, the strictly ascending assumptions list and, in the
/// role-bound envelope, the role binding.
/// Centralized so the four readers (`get`, `get_anon`, `get_anon_mmap`,
/// `parse_lazy_index`) cannot drift. `ctx` labels errors with the
/// calling reader.
struct EnvHeader {
  stored_root: Address,
  main: Option<Address>,
  assumptions: Vec<Address>,
  role_binding: Option<RoleBinding>,
}

fn read_env_header(buf: &mut &[u8], ctx: &str) -> Result<EnvHeader, String> {
  let tag = TagN::get(4, buf)?;
  if tag.flag != Env::FLAG {
    return Err(format!(
      "{ctx}: expected flag 0x{:X}, got 0x{:X}",
      Env::FLAG,
      tag.flag
    ));
  }
  if tag.value != Env::LEGACY_ENV_VERSION
    && tag.value != Env::BINDING_ENV_VERSION
  {
    return Err(format!(
      "{ctx}: unsupported .ixe envelope version {} (expected 4 or 5)",
      tag.value
    ));
  }
  let stored_root = get_address(buf)?;
  // A pre-bundle-format `.ixe` has the §1 blob count here, so this
  // byte is that count's TagN head — flag the likely cause when it
  // isn't a valid opt tag. (.ixe files are regenerated artifacts.)
  let main = get_opt_addr(buf).map_err(|e| {
    format!(
      "{ctx}: {e} in bundle header — possibly a pre-bundle-format .ixe; \
       recompile it"
    )
  })?;
  let n = get_u64(buf)? as usize;
  // Each assumption is 32 bytes; a count the remaining buffer cannot
  // hold is corruption (or a stale format) — reject before allocating.
  if n > buf.len() / 32 {
    return Err(format!(
      "{ctx}: assumption count {n} exceeds remaining buffer — corrupt or \
       pre-bundle-format .ixe"
    ));
  }
  let mut assumptions: Vec<Address> = Vec::with_capacity(n);
  for i in 0..n {
    let addr = get_address(buf)?;
    if let Some(prev) = assumptions.last()
      && *prev >= addr
    {
      return Err(format!(
        "{ctx}: assumptions not strictly ascending at idx {i} ({} then {})",
        prev.hex(),
        addr.hex()
      ));
    }
    assumptions.push(addr);
  }
  let role_binding = if tag.value == Env::BINDING_ENV_VERSION {
    let address = get_address(buf)?;
    let length = usize::try_from(get_u64(buf)?)
      .map_err(|_| format!("{ctx}: role binding length exceeds memory size"))?;
    let (bytes, remaining) = buf
      .split_at_checked(length)
      .ok_or_else(|| format!("{ctx}: truncated role binding section"))?;
    RoleBinding::check_bytes(&address, bytes)?;
    let binding = RoleBinding { address, bytes: Arc::from(bytes) };
    *buf = remaining;
    Some(binding)
  } else {
    None
  };
  Ok(EnvHeader { stored_root, main, assumptions, role_binding })
}

/// Read the §1 blob section, verifying `Address::hash(bytes) == addr`
/// per entry. Without the check a swapped blob would silently change a
/// Nat/String literal's value under an otherwise-valid file (the consts
/// merkle root covers only const addresses).
fn read_blob_section(
  buf: &mut &[u8],
  ctx: &str,
) -> Result<Vec<(Address, Vec<u8>)>, String> {
  let num_blobs = get_u64(buf)? as usize;
  // Each blob entry needs at least addr (32) + a length byte.
  if num_blobs > buf.len() / 33 {
    return Err(format!(
      "{ctx}: blob count {num_blobs} exceeds remaining buffer"
    ));
  }
  let mut blobs = Vec::with_capacity(num_blobs);
  for i in 0..num_blobs {
    let addr = get_address(buf)?;
    let len = get_u64(buf)? as usize;
    if buf.len() < len {
      return Err(format!(
        "{ctx}: need {} bytes for blob, have {}",
        len,
        buf.len()
      ));
    }
    let (bytes, rest) = buf.split_at(len);
    *buf = rest;
    let computed = Address::hash(bytes);
    if computed != addr {
      return Err(format!(
        "{ctx}: blob at idx {i} bytes hash to {} but stored under {}",
        computed.hex(),
        addr.hex()
      ));
    }
    blobs.push((addr, bytes.to_vec()));
  }
  Ok(blobs)
}

/// Appended to §3/§5 index-decode errors: the most likely cause of a
/// mangled index section in an otherwise well-formed file is a
/// pre-compact-keys `.ixe` (§3/§5 keys were raw 32-byte addresses
/// before the index-keyed encoding).
const PRE_COMPACT_KEYS: &str =
  " — possibly a pre-compact-keys .ixe; recompile it";

/// Appended to §5 metadata-wrapper framing errors: an old reader on a
/// new file (or vice versa) first desyncs at the wrapper's fourth
/// vector (`univ_patches`, canonicity §10.6), which shifts `meta_len`
/// on every entry.
const PRE_NORMAL_LEVELS: &str =
  " — possibly a pre-normal-levels .ixe; recompile it";

/// Fuse a `ReducibilityHints` into a single TagN-encodable value:
/// 0 = Opaque, 1 = Abbrev, h + 2 = Regular(h). Keeps the common
/// small-height Regular case in one wire byte.
fn fuse_hint(hint: &ReducibilityHints) -> u64 {
  match hint {
    ReducibilityHints::Opaque => 0,
    ReducibilityHints::Abbrev => 1,
    ReducibilityHints::Regular(h) => u64::from(*h) + 2,
  }
}

/// Decoding counterpart of [`fuse_hint`].
fn unfuse_hint(v: u64) -> Result<ReducibilityHints, String> {
  match v {
    0 => Ok(ReducibilityHints::Opaque),
    1 => Ok(ReducibilityHints::Abbrev),
    _ => u32::try_from(v - 2).map(ReducibilityHints::Regular).map_err(|_| {
      format!("unfuse_hint: Regular height {} exceeds u32::MAX", v - 2)
    }),
  }
}

/// [`fuse_hint`] lifted over `Option`: 0 = None, otherwise
/// `fuse_hint(h) + 1`. The §5 per-name hint form (`None` for
/// hint-less constants like theorems).
fn fuse_opt_hint(hint: Option<ReducibilityHints>) -> u64 {
  match hint {
    None => 0,
    Some(h) => fuse_hint(&h) + 1,
  }
}

/// Decoding counterpart of [`fuse_opt_hint`].
fn unfuse_opt_hint(v: u64) -> Result<Option<ReducibilityHints>, String> {
  match v {
    0 => Ok(None),
    _ => unfuse_hint(v - 1).map(Some),
  }
}

/// Read the §3 `anon_hints` section (unconditional — every writer
/// emits it, straight from the `Env::anon_hints` map; see `Env::put`).
///
/// Entries are keyed by index into §2's ascending-address order,
/// delta-coded (`idx_k = idx_{k-1} + delta_k` with `idx_{-1} = -1`);
/// every delta must be ≥ 1, so the section is strictly ascending and
/// duplicate-free by construction. `addr_at(i)` resolves an index to
/// the i-th §2 address; the caller has just scanned §2, so the order
/// is at hand in every reader.
fn read_hints_section(
  buf: &mut &[u8],
  consts_len: usize,
  addr_at: impl Fn(usize) -> Address,
  reader: &str,
) -> Result<Vec<(Address, ReducibilityHints)>, String> {
  let n = get_u64(buf)? as usize;
  if n > consts_len {
    return Err(format!(
      "{reader}: hint count {n} exceeds const count \
       {consts_len}{PRE_COMPACT_KEYS}"
    ));
  }
  // Each hint entry needs at least two bytes (TagN delta + TagN hint).
  if n > buf.len() / 2 {
    return Err(format!("{reader}: hint count {n} exceeds remaining buffer"));
  }
  let mut hints = Vec::with_capacity(n);
  // Index of the next entry must be ≥ cursor (= previous index + 1).
  let mut cursor: u64 = 0;
  for k in 0..n {
    let delta = get_u64(buf)?;
    if delta == 0 {
      return Err(format!(
        "{reader}: hint entry {k} has zero index delta (§3 must be \
         strictly ascending){PRE_COMPACT_KEYS}"
      ));
    }
    let idx = cursor.checked_add(delta - 1).ok_or_else(|| {
      format!(
        "{reader}: hint entry {k} index delta overflows{PRE_COMPACT_KEYS}"
      )
    })?;
    if idx >= consts_len as u64 {
      return Err(format!(
        "{reader}: hint entry {k} resolves to constant index {idx}, \
         out of range ({consts_len} consts){PRE_COMPACT_KEYS}"
      ));
    }
    let hint = unfuse_hint(get_u64(buf)?)
      .map_err(|e| format!("{reader}: hint entry {k}: {e}"))?;
    hints.push((addr_at(idx as usize), hint));
    cursor = idx + 1;
  }
  Ok(hints)
}

fn get_address(buf: &mut &[u8]) -> Result<Address, String> {
  if buf.len() < 32 {
    return Err(format!("get_address: need 32 bytes, have {}", buf.len()));
  }
  let (bytes, rest) = buf.split_at(32);
  *buf = rest;
  Address::from_slice(bytes).map_err(|_| "get_address: invalid".to_string())
}

/// Pack up to 8 bools into a u8.
pub fn pack_bools<I>(bools: I) -> u8
where
  I: IntoIterator<Item = bool>,
{
  let mut acc: u8 = 0;
  for (i, b) in bools.into_iter().take(8).enumerate() {
    if b {
      acc |= 1u8 << (i as u32);
    }
  }
  acc
}

/// Unpack up to n bools from a u8.
pub fn unpack_bools(n: usize, b: u8) -> Vec<bool> {
  (0..8).map(|i: u32| (b & (1u8 << i)) != 0).take(n.min(8)).collect()
}

// ============================================================================
// Expression serialization
// ============================================================================

/// Serialize maximal telescopes without recursive host-stack calls. A `Lam`
/// or `All` telescope is its binder count, its domains, then its body (a
/// binder's mode is in the record's binder-data section); a `Let`'s header
/// value is `LetMode::header(non_dep, mode)`.
pub fn put_expr(e: &Expr, buf: &mut Vec<u8>) {
  let mut work = vec![e];
  while let Some(e) = work.pop() {
    match e {
      Expr::Sort(n) => TagN::put(4, Expr::FLAG_SORT, *n, buf),
      Expr::Var(n) => TagN::put(4, Expr::FLAG_VAR, *n, buf),
      Expr::Str(n) => TagN::put(4, Expr::FLAG_STR, *n, buf),
      Expr::Nat(n) => TagN::put(4, Expr::FLAG_NAT, *n, buf),
      Expr::Share(n) => TagN::put(4, Expr::FLAG_SHARE, *n, buf),
      Expr::Ref(n, levels) | Expr::Rec(n, levels) => {
        TagN::put(
          4,
          if matches!(e, Expr::Ref(..)) {
            Expr::FLAG_REF
          } else {
            Expr::FLAG_REC
          },
          levels.len() as u64,
          buf,
        );
        put_u64(*n, buf);
        for level in levels {
          put_u64(*level, buf);
        }
      },
      Expr::Prj(t, field, value) => {
        TagN::put(4, Expr::FLAG_PRJ, *field, buf);
        put_u64(*t, buf);
        work.push(value.as_ref());
      },
      Expr::App(..) => {
        TagN::put(4, Expr::FLAG_APP, e.app_telescope_count(), buf);
        let mut head = e;
        while let Expr::App(f, a) = head {
          work.push(a.as_ref());
          head = f;
        }
        work.push(head);
      },
      Expr::Lam(..) | Expr::All(..) => {
        let all = matches!(e, Expr::All(..));
        TagN::put(
          4,
          if all { Expr::FLAG_ALL } else { Expr::FLAG_LAM },
          if all { e.all_telescope_count() } else { e.lam_telescope_count() },
          buf,
        );
        let mut body = e;
        let mut domains = vec![];
        while let Expr::Lam(ty, b) | Expr::All(ty, b) = body
          && matches!(body, Expr::All(..)) == all
        {
          domains.push(ty.as_ref());
          body = b;
        }
        work.push(body);
        work.extend(domains.into_iter().rev());
      },
      Expr::Let(non_dep, mode, ty, value, body) => {
        TagN::put(4, Expr::FLAG_LET, LetMode::header(*non_dep, *mode), buf);
        work.extend([body.as_ref(), value.as_ref(), ty.as_ref()]);
      },
    }
  }
}

enum GetExprFrame {
  Parse,
  Prj(u64, u64),
  App,
  CheckApp(u64),
  Apps(u64),
  /// A telescope with `remaining` domains still to read, then its body.
  Domains {
    all: bool,
    domains: Vec<Arc<Expr>>,
    remaining: u64,
  },
  /// Take the domain just read.
  Domain {
    all: bool,
    domains: Vec<Arc<Expr>>,
    remaining: u64,
  },
  /// Take the body just read and build the telescope.
  Binders {
    all: bool,
    domains: Vec<Arc<Expr>>,
  },
  Let(bool, LetMode),
}

/// Bounded iterative decoding with canonical telescope and header checks.
/// Type, scope, and resource validity are separate admission obligations.
pub fn get_expr(buf: &mut &[u8]) -> Result<Arc<Expr>, String> {
  let mut work = vec![GetExprFrame::Parse];
  let mut results: Vec<Arc<Expr>> = vec![];
  while let Some(next) = work.pop() {
    match next {
      GetExprFrame::Parse => {
        let tag = TagN::get(4, buf)?;
        match tag.flag {
          Expr::FLAG_SORT => results.push(Expr::sort(tag.value)),
          Expr::FLAG_VAR => results.push(Expr::var(tag.value)),
          Expr::FLAG_STR => results.push(Expr::str(tag.value)),
          Expr::FLAG_NAT => results.push(Expr::nat(tag.value)),
          Expr::FLAG_SHARE => results.push(Expr::share(tag.value)),
          Expr::FLAG_REF | Expr::FLAG_REC => {
            let index = get_u64(buf)?;
            if tag.value > buf.len() as u64 {
              return Err(
                "get_expr: universe count exceeds remaining bytes".into(),
              );
            }
            let mut levels = Vec::with_capacity(tag.value as usize);
            for _ in 0..tag.value {
              levels.push(get_u64(buf)?);
            }
            results.push(if tag.flag == Expr::FLAG_REF {
              Expr::reference(index, levels)
            } else {
              Expr::rec(index, levels)
            });
          },
          Expr::FLAG_PRJ => {
            work.extend([
              GetExprFrame::Prj(get_u64(buf)?, tag.value),
              GetExprFrame::Parse,
            ]);
          },
          Expr::FLAG_APP | Expr::FLAG_LAM | Expr::FLAG_ALL => {
            if tag.value == 0 {
              return Err("get_expr: empty telescope".into());
            }
            if tag.value > buf.len() as u64 {
              return Err(
                "get_expr: telescope count exceeds remaining bytes".into(),
              );
            }
            if tag.flag == Expr::FLAG_APP {
              work.extend([
                GetExprFrame::CheckApp(tag.value),
                GetExprFrame::Parse,
              ]);
            } else {
              work.push(GetExprFrame::Domains {
                all: tag.flag == Expr::FLAG_ALL,
                domains: vec![],
                remaining: tag.value,
              });
            }
          },
          Expr::FLAG_LET => {
            let (non_dep, mode) =
              LetMode::of_header(tag.value).ok_or_else(|| {
                format!("get_expr: invalid let header {}", tag.value)
              })?;
            work.extend([
              GetExprFrame::Let(non_dep, mode),
              GetExprFrame::Parse,
              GetExprFrame::Parse,
              GetExprFrame::Parse,
            ]);
          },
          other => return Err(format!("get_expr: invalid flag {other}")),
        }
      },
      GetExprFrame::Prj(t, field) => {
        let value =
          results.pop().ok_or("get_expr: missing projection value")?;
        results.push(Expr::prj(t, field, value));
      },
      GetExprFrame::App => {
        let arg = results.pop().ok_or("get_expr: missing argument")?;
        let fun = results.pop().ok_or("get_expr: missing function")?;
        results.push(Expr::app(fun, arg));
      },
      GetExprFrame::CheckApp(remaining) => {
        if matches!(results.last().map(|e| e.as_ref()), Some(Expr::App(..))) {
          return Err("get_expr: non-canonical app base".into());
        }
        work.push(GetExprFrame::Apps(remaining));
      },
      GetExprFrame::Apps(remaining) => {
        if remaining > 0 {
          work.extend([
            GetExprFrame::Apps(remaining - 1),
            GetExprFrame::App,
            GetExprFrame::Parse,
          ]);
        }
      },
      GetExprFrame::Domains { all, domains, remaining } => {
        if remaining == 0 {
          work.extend([
            GetExprFrame::Binders { all, domains },
            GetExprFrame::Parse,
          ]);
        } else {
          work.extend([
            GetExprFrame::Domain { all, domains, remaining: remaining - 1 },
            GetExprFrame::Parse,
          ]);
        }
      },
      GetExprFrame::Domain { all, mut domains, remaining } => {
        let ty = results.pop().ok_or("get_expr: missing binder domain")?;
        domains.push(ty);
        work.push(GetExprFrame::Domains { all, domains, remaining });
      },
      GetExprFrame::Binders { all, domains } => {
        let mut body = results.pop().ok_or("get_expr: missing binder body")?;
        if (all && matches!(body.as_ref(), Expr::All(..)))
          || (!all && matches!(body.as_ref(), Expr::Lam(..)))
        {
          return Err("get_expr: non-canonical binder telescope".into());
        }
        for ty in domains.into_iter().rev() {
          body = if all { Expr::all(ty, body) } else { Expr::lam(ty, body) };
        }
        results.push(body);
      },
      GetExprFrame::Let(non_dep, mode) => {
        let body = results.pop().ok_or("get_expr: missing let body")?;
        let value = results.pop().ok_or("get_expr: missing let value")?;
        let ty = results.pop().ok_or("get_expr: missing let type")?;
        results.push(Expr::let_mode(non_dep, mode, ty, value, body));
      },
    }
  }
  if results.len() != 1 {
    return Err("get_expr: invalid result stack".into());
  }
  results.pop().ok_or_else(|| "get_expr: no result".into())
}

// ============================================================================
// Constant serialization
// ============================================================================

impl DefKind {
  fn to_u8(self) -> u8 {
    match self {
      Self::Definition => 0,
      Self::Opaque => 1,
      Self::Theorem => 2,
    }
  }

  fn from_u8(x: u8) -> Result<Self, String> {
    match x {
      0 => Ok(Self::Definition),
      1 => Ok(Self::Opaque),
      2 => Ok(Self::Theorem),
      x => Err(format!("DefKind::from_u8: invalid {x}")),
    }
  }
}

fn definition_safety_to_u8(s: DefinitionSafety) -> u8 {
  match s {
    DefinitionSafety::Unsafe => 0,
    DefinitionSafety::Safe => 1,
    DefinitionSafety::Partial => 2,
  }
}

fn definition_safety_from_u8(x: u8) -> Result<DefinitionSafety, String> {
  match x {
    0 => Ok(DefinitionSafety::Unsafe),
    1 => Ok(DefinitionSafety::Safe),
    2 => Ok(DefinitionSafety::Partial),
    x => Err(format!("DefinitionSafety::from_u8: invalid {x}")),
  }
}

/// Pack DefKind (2 bits) and DefinitionSafety (2 bits) into a single byte.
fn pack_def_kind_safety(kind: DefKind, safety: DefinitionSafety) -> u8 {
  (kind.to_u8() << 2) | definition_safety_to_u8(safety)
}

/// Unpack DefKind and DefinitionSafety from a byte's low nibble.
fn unpack_def_kind_safety(
  b: u8,
) -> Result<(DefKind, DefinitionSafety), String> {
  let kind = DefKind::from_u8((b & 0xF) >> 2)?;
  let safety = definition_safety_from_u8(b & 0x3)?;
  Ok((kind, safety))
}

/// A definition's first byte: its kind and safety in the low nibble
/// (`pack_def_kind_safety`), its assertions' code in the high one
/// (`Ixon.packDefinitionFlags`).
fn pack_definition_flags(d: &Definition) -> u8 {
  pack_def_kind_safety(d.kind, d.safety) | (d.asserts.to_code() << 4)
}

impl IxonByteSerde for QuotKind {
  fn put_ser(&self, buf: &mut Vec<u8>) {
    match self {
      Self::Type => put_u8(0, buf),
      Self::Ctor => put_u8(1, buf),
      Self::Lift => put_u8(2, buf),
      Self::Ind => put_u8(3, buf),
    }
  }

  fn get_ser(buf: &mut &[u8]) -> Result<Self, String> {
    match get_u8(buf)? {
      0 => Ok(Self::Type),
      1 => Ok(Self::Ctor),
      2 => Ok(Self::Lift),
      3 => Ok(Self::Ind),
      x => Err(format!("QuotKind::get: invalid {x}")),
    }
  }
}

fn put_sharing(sharing: &[Arc<Expr>], buf: &mut Vec<u8>) {
  put_u64(sharing.len() as u64, buf);
  for s in sharing {
    put_expr(s, buf);
  }
}

fn get_sharing(buf: &mut &[u8]) -> Result<Vec<Arc<Expr>>, String> {
  let num = get_u64(buf)?;
  let mut sharing = Vec::with_capacity(capped_capacity(num, buf));
  for _ in 0..num {
    sharing.push(get_expr(buf)?);
  }
  Ok(sharing)
}

impl Definition {
  pub fn put(&self, buf: &mut Vec<u8>) {
    // DefKind, DefinitionSafety and DefAsserts in a single byte
    put_u8(pack_definition_flags(self), buf);
    let ext = self.asserts.ext_code();
    if ext != 0 {
      put_u8(ext, buf);
    }
    put_u64(self.lvls, buf);
    put_expr(&self.typ, buf);
    put_expr(&self.value, buf);
  }

  /// Read a definition (`Ixon.getDefinition`): the first byte's low nibble
  /// is kind·4 + safety (kind and safety each at most 2), its high nibble a
  /// `DefAsserts` code (an allocation code of 3 is refused); when the code has
  /// bit 3 set an extension byte follows (`DefAsserts::of_codes`).
  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let flags = get_u8(buf)?;
    let (kind, safety) = unpack_def_kind_safety(flags)
      .map_err(|_| "invalid definition kind/safety".to_string())?;
    let code = flags >> 4;
    let ext = if code & 8 == 8 { get_u8(buf)? } else { 0 };
    let asserts = DefAsserts::of_codes(code, ext)
      .ok_or_else(|| format!("invalid definition assertions {code} {ext}"))?;
    let lvls = get_u64(buf)?;
    let typ = get_expr(buf)?;
    let value = get_expr(buf)?;
    Ok(Definition { kind, safety, asserts, lvls, typ, value })
  }
}

impl RecursorRule {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u64(self.fields, buf);
    put_expr(&self.rhs, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let fields = get_u64(buf)?;
    let rhs = get_expr(buf)?;
    Ok(RecursorRule { fields, rhs })
  }
}

impl Recursor {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u8(pack_bools([self.k, self.is_unsafe]), buf);
    put_u64(self.lvls, buf);
    put_u64(self.params, buf);
    put_u64(self.indices, buf);
    put_u64(self.motives, buf);
    put_u64(self.minors, buf);
    put_expr(&self.typ, buf);
    put_u64(self.rules.len() as u64, buf);
    for rule in &self.rules {
      rule.put(buf);
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let flags = get_u8(buf)?;
    if flags > 3 {
      return Err("invalid recursor flags".into());
    }
    let bools = unpack_bools(2, flags);
    let lvls = get_u64(buf)?;
    let params = get_u64(buf)?;
    let indices = get_u64(buf)?;
    let motives = get_u64(buf)?;
    let minors = get_u64(buf)?;
    let typ = get_expr(buf)?;
    let num_rules = get_u64(buf)?;
    let mut rules = Vec::with_capacity(capped_capacity(num_rules, buf));
    for _ in 0..num_rules {
      rules.push(RecursorRule::get(buf)?);
    }
    Ok(Recursor {
      k: bools[0],
      is_unsafe: bools[1],
      lvls,
      params,
      indices,
      motives,
      minors,
      typ,
      rules,
    })
  }
}

impl Axiom {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_bool(self.is_unsafe, buf);
    put_u64(self.lvls, buf);
    put_expr(&self.typ, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let is_unsafe = get_bool(buf)?;
    let lvls = get_u64(buf)?;
    let typ = get_expr(buf)?;
    Ok(Axiom { is_unsafe, lvls, typ })
  }
}

impl Quotient {
  pub fn put(&self, buf: &mut Vec<u8>) {
    self.kind.put_ser(buf);
    put_u64(self.lvls, buf);
    put_expr(&self.typ, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let kind = QuotKind::get_ser(buf)?;
    let lvls = get_u64(buf)?;
    let typ = get_expr(buf)?;
    Ok(Quotient { kind, lvls, typ })
  }
}

impl Constructor {
  /// The first byte: bit 0 `is_unsafe`, bit 1 set when the field modes are
  /// listed (`Ixon.packConstructorFlags`).
  fn flags(&self) -> u8 {
    let listed = if self.field_modes.is_inherited() { 0 } else { 2 };
    u8::from(self.is_unsafe) | listed
  }

  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u8(self.flags(), buf);
    put_u64(self.lvls, buf);
    put_u64(self.cidx, buf);
    put_u64(self.params, buf);
    put_u64(self.fields, buf);
    for m in self.field_modes.as_slice() {
      put_u8(m.to_code(), buf);
    }
    put_expr(&self.typ, buf);
  }

  /// Read a constructor (`Ixon.getConstructor`): its first byte at most 3;
  /// with bit 1 set, `fields` field-mode bytes after the field count, each 0
  /// or 1 and at least one 1.
  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let flags = get_u8(buf)?;
    if flags > 3 {
      return Err(format!("invalid constructor flags {flags}"));
    }
    let is_unsafe = flags & 1 == 1;
    let lvls = get_u64(buf)?;
    let cidx = get_u64(buf)?;
    let params = get_u64(buf)?;
    let fields = get_u64(buf)?;
    let field_modes = if flags & 2 == 2 {
      get_field_modes(fields, buf)?
    } else {
      FieldModes::Inherited
    };
    let typ = get_expr(buf)?;
    Ok(Constructor { is_unsafe, lvls, cidx, params, fields, field_modes, typ })
  }
}

/// A constructor's listed field modes, `n` of them, at least one shared
/// (`Ixon.getFieldModes`).
fn get_field_modes(n: u64, buf: &mut &[u8]) -> Result<FieldModes, String> {
  if n > buf.len() as u64 {
    return Err("count exceeds remaining bytes".into());
  }
  let mut modes = Vec::with_capacity(capped_capacity(n, buf));
  for _ in 0..n {
    let b = get_u8(buf)?;
    modes.push(
      FieldMode::of_code(b).ok_or_else(|| format!("invalid field mode {b}"))?,
    );
  }
  FieldModes::listed(modes, n).ok_or_else(|| {
    "constructor: listed field modes with no shared field".to_string()
  })
}

impl Inductive {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u8(pack_bools([self.is_unsafe]), buf);
    put_u64(self.lvls, buf);
    put_u64(self.params, buf);
    put_u64(self.indices, buf);
    put_expr(&self.typ, buf);
    put_u64(self.ctors.len() as u64, buf);
    for ctor in &self.ctors {
      ctor.put(buf);
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let bools = [get_bool(buf)?];
    let lvls = get_u64(buf)?;
    let params = get_u64(buf)?;
    let indices = get_u64(buf)?;
    let typ = get_expr(buf)?;
    let num_ctors = get_u64(buf)?;
    let mut ctors = Vec::with_capacity(capped_capacity(num_ctors, buf));
    for _ in 0..num_ctors {
      ctors.push(Constructor::get(buf)?);
    }
    Ok(Inductive { is_unsafe: bools[0], lvls, params, indices, typ, ctors })
  }
}

impl InductiveProj {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u64(self.idx, buf);
    put_address(&self.block, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let idx = get_u64(buf)?;
    let block = get_address(buf)?;
    Ok(InductiveProj { idx, block })
  }
}

impl ConstructorProj {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u64(self.idx, buf);
    put_u64(self.cidx, buf);
    put_address(&self.block, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let idx = get_u64(buf)?;
    let cidx = get_u64(buf)?;
    let block = get_address(buf)?;
    Ok(ConstructorProj { idx, cidx, block })
  }
}

impl RecursorProj {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u64(self.idx, buf);
    put_address(&self.block, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let idx = get_u64(buf)?;
    let block = get_address(buf)?;
    Ok(RecursorProj { idx, block })
  }
}

impl DefinitionProj {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_u64(self.idx, buf);
    put_address(&self.block, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let idx = get_u64(buf)?;
    let block = get_address(buf)?;
    Ok(DefinitionProj { idx, block })
  }
}

impl MutConst {
  pub fn put(&self, buf: &mut Vec<u8>) {
    match self {
      Self::Defn(d) => {
        put_u8(0, buf);
        d.put(buf);
      },
      Self::Indc(i) => {
        put_u8(1, buf);
        i.put(buf);
      },
      Self::Recr(r) => {
        put_u8(2, buf);
        r.put(buf);
      },
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    match get_u8(buf)? {
      0 => Ok(Self::Defn(Definition::get(buf)?)),
      1 => Ok(Self::Indc(Inductive::get(buf)?)),
      2 => Ok(Self::Recr(Recursor::get(buf)?)),
      x => Err(format!("MutConst::get: invalid tag {x}")),
    }
  }
}

impl ConstantInfo {
  /// Serialize a non-Muts ConstantInfo (Muts is handled separately in Constant::put)
  pub fn put(&self, buf: &mut Vec<u8>) {
    match self {
      Self::Defn(d) => d.put(buf),
      Self::Recr(r) => r.put(buf),
      Self::Axio(a) => a.put(buf),
      Self::Quot(q) => q.put(buf),
      Self::CPrj(c) => c.put(buf),
      Self::RPrj(r) => r.put(buf),
      Self::IPrj(i) => i.put(buf),
      Self::DPrj(d) => d.put(buf),
      Self::Muts(_) => unreachable!("Muts handled in Constant::put"),
    }
  }

  /// Deserialize a non-Muts ConstantInfo (Muts is handled separately with FLAG_MUTS)
  pub fn get(variant: u64, buf: &mut &[u8]) -> Result<Self, String> {
    match variant {
      Self::CONST_DEFN => Ok(Self::Defn(Definition::get(buf)?)),
      Self::CONST_RECR => Ok(Self::Recr(Recursor::get(buf)?)),
      Self::CONST_AXIO => Ok(Self::Axio(Axiom::get(buf)?)),
      Self::CONST_QUOT => Ok(Self::Quot(Quotient::get(buf)?)),
      Self::CONST_CPRJ => Ok(Self::CPrj(ConstructorProj::get(buf)?)),
      Self::CONST_RPRJ => Ok(Self::RPrj(RecursorProj::get(buf)?)),
      Self::CONST_IPRJ => Ok(Self::IPrj(InductiveProj::get(buf)?)),
      Self::CONST_DPRJ => Ok(Self::DPrj(DefinitionProj::get(buf)?)),
      x => Err(format!("ConstantInfo::get: invalid variant {x}")),
    }
  }
}

fn put_refs(refs: &[Address], buf: &mut Vec<u8>) {
  put_u64(refs.len() as u64, buf);
  for r in refs {
    put_address(r, buf);
  }
}

fn get_refs(buf: &mut &[u8]) -> Result<Vec<Address>, String> {
  let num = get_u64(buf)?;
  let mut refs = Vec::with_capacity(capped_capacity(num, buf));
  for _ in 0..num {
    refs.push(get_address(buf)?);
  }
  Ok(refs)
}

fn put_univs(univs: &[Arc<Univ>], buf: &mut Vec<u8>) {
  put_u64(univs.len() as u64, buf);
  for u in univs {
    put_univ(u, buf);
  }
}

/// A record's universe table, its universes' expanded constructors charged
/// to one budget (`MAX_UNIV_NODES`), as IxCK's bounded decoder charges a
/// record's.
fn get_univs(buf: &mut &[u8]) -> Result<Vec<Arc<Univ>>, String> {
  let num = get_u64(buf)?;
  let mut univs = Vec::with_capacity(capped_capacity(num, buf));
  let mut budget = MAX_UNIV_NODES;
  for _ in 0..num {
    univs.push(get_univ_within(buf, &mut budget)?);
  }
  Ok(univs)
}

// ============================================================================
// The binder-data section
// ============================================================================
//
// section := nblocks:TagN0 block[nblocks]
// block   := ekind:u8 eidx:TagN0 variant:TagN0 nnodes:TagN0 node[nnodes]
// node    := tag|mode<<3 (tag 0, 1, 4) | tag|mode<<3 (tag 2) k:TagN0 p[k]:TagN0
//          | 0x03 v:TagN0
//
// Mirrors `Ixon.putBinders`/`Ixon.getBinders`. A binder node's byte holds its
// tag (0 never, 1 zero, 2 ifAllZero, 4 undecided) in its low three bits and
// its mode's code (`AllMode::to_code`) in its high five, so a node at the
// default mode is its tag alone; a share node's byte is exactly 0x03. The
// codec maps each byte to one node and refuses the others (tags 5 to 7, a
// share byte with mode bits, a mode code that is no mode); the canonical form
// is `Constant::binders_canonical`.

impl BinderNode {
  pub fn put(&self, buf: &mut Vec<u8>) {
    match self {
      BinderNode::Never(m) => {
        put_u8(Self::binder_byte(Self::TAG_NEVER, *m), buf);
      },
      BinderNode::Zero(m) => put_u8(Self::binder_byte(Self::TAG_ZERO, *m), buf),
      BinderNode::IfAllZero(params, m) => {
        put_u8(Self::binder_byte(Self::TAG_IF_ALL_ZERO, *m), buf);
        put_u64(params.len() as u64, buf);
        for p in params {
          put_u64(*p, buf);
        }
      },
      BinderNode::Share(variant) => {
        put_u8(Self::TAG_SHARE, buf);
        put_u64(*variant, buf);
      },
      BinderNode::Undecided(m) => {
        put_u8(Self::binder_byte(Self::TAG_UNDECIDED, *m), buf);
      },
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let b = get_u8(buf)?;
    if b == Self::TAG_SHARE {
      return Ok(BinderNode::Share(get_u64(buf)?));
    }
    let mode = AllMode::of_code(b >> 3)
      .ok_or_else(|| format!("BinderNode::get: invalid mode in {b}"))?;
    match b & 7 {
      Self::TAG_NEVER => Ok(BinderNode::Never(mode)),
      Self::TAG_ZERO => Ok(BinderNode::Zero(mode)),
      Self::TAG_IF_ALL_ZERO => {
        let count = get_u64(buf)?;
        let mut params = Vec::with_capacity(capped_capacity(count, buf));
        for _ in 0..count {
          params.push(get_u64(buf)?);
        }
        Ok(BinderNode::IfAllZero(params, mode))
      },
      Self::TAG_UNDECIDED => Ok(BinderNode::Undecided(mode)),
      t => Err(format!("BinderNode::get: invalid tag {t} in {b}")),
    }
  }
}

impl BinderBlock {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_bool(self.shared, buf);
    put_u64(self.index, buf);
    put_u64(self.variant, buf);
    put_u64(self.nodes.len() as u64, buf);
    for n in &self.nodes {
      n.put(buf);
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let shared = get_bool(buf)?;
    let index = get_u64(buf)?;
    let variant = get_u64(buf)?;
    let count = get_u64(buf)?;
    let mut nodes = Vec::with_capacity(capped_capacity(count, buf));
    for _ in 0..count {
      nodes.push(BinderNode::get(buf)?);
    }
    Ok(BinderBlock { shared, index, variant, nodes })
  }
}

pub(crate) fn put_binders(blocks: &[BinderBlock], buf: &mut Vec<u8>) {
  put_u64(blocks.len() as u64, buf);
  for b in blocks {
    b.put(buf);
  }
}

pub(crate) fn get_binders(buf: &mut &[u8]) -> Result<Vec<BinderBlock>, String> {
  let count = get_u64(buf)?;
  let mut blocks = Vec::with_capacity(capped_capacity(count, buf));
  for _ in 0..count {
    blocks.push(BinderBlock::get(buf)?);
  }
  Ok(blocks)
}

impl Constant {
  pub fn put(&self, buf: &mut Vec<u8>) {
    match &self.info {
      ConstantInfo::Muts(mutuals) => {
        // Use FLAG_MUTS (0xC) with the entry count as the TagN value
        TagN::put(4, Self::FLAG_MUTS, mutuals.len() as u64, buf);
        // Entries directly (no length prefix - it's in the tag)
        for m in mutuals {
          m.put(buf);
        }
      },
      _ => {
        // Use FLAG (0xD) with the variant as the TagN value (0-7: one byte)
        TagN::put(4, Self::FLAG, self.info.variant().unwrap(), buf);
        self.info.put(buf);
      },
    }
    put_sharing(&self.sharing, buf);
    put_refs(&self.refs, buf);
    put_univs(&self.univs, buf);
    put_binders(&self.binders, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let tag = TagN::get(4, buf)?;
    let info = match tag.flag {
      Self::FLAG_MUTS => {
        // Muts: the TagN value is the entry count
        let mut mutuals = Vec::with_capacity(capped_capacity(tag.value, buf));
        for _ in 0..tag.value {
          mutuals.push(MutConst::get(buf)?);
        }
        ConstantInfo::Muts(mutuals)
      },
      Self::FLAG => {
        // Non-Muts: the TagN value is the variant
        ConstantInfo::get(tag.value, buf)?
      },
      _ => {
        return Err(format!(
          "Constant::get: expected flag {} or {}, got {}",
          Self::FLAG,
          Self::FLAG_MUTS,
          tag.flag
        ));
      },
    };
    let sharing = get_sharing(buf)?;
    let refs = get_refs(buf)?;
    let univs = get_univs(buf)?;
    let binders = get_binders(buf)?;
    Ok(Constant { info, sharing, refs, univs, binders })
  }

  /// Serialize a constant and compute its content address.
  pub fn commit(&self) -> (Address, Vec<u8>) {
    let mut buf = Vec::new();
    self.put(&mut buf);
    let addr = Address::hash(&buf);
    (addr, buf)
  }

  /// Read `bytes` as one canonical record, refusing what
  /// `Ixon.Canonical.deConstant` refuses: the codec reads them whole (every
  /// byte that is no mode is refused there), the record re-encodes to exactly
  /// them, its level count and binder data are in canonical form
  /// ([`Constant::binders_canonical`]), and no theorem asserts anything
  /// ([`Constant::modes_canonical`]).
  pub fn get_canonical(bytes: &[u8]) -> Result<Self, String> {
    let mut input = bytes;
    let constant = Self::get(&mut input)?;
    if !input.is_empty() {
      return Err(format!(
        "getConstantCanonical: {} trailing bytes",
        input.len()
      ));
    }
    let mut encoded = Vec::with_capacity(bytes.len());
    constant.put(&mut encoded);
    if encoded != bytes {
      return Err("getConstantCanonical: non-canonical encoding".into());
    }
    if !constant.binders_canonical() {
      return Err(
        "getConstantCanonical: level count or binder data not in canonical \
         form"
          .into(),
      );
    }
    if !constant.modes_canonical() {
      return Err("getConstantCanonical: a theorem with assertions".into());
    }
    Ok(constant)
  }
}

// ============================================================================
// Name serialization
// ============================================================================

use bignat::Nat;
use ix_common::env::{Name, NameData};
use rustc_hash::FxHashMap;
// Used only by the host-gated streaming prune's signature.
#[cfg(not(target_arch = "riscv64"))]
use rustc_hash::FxHashSet;

/// Serialize a Name to bytes (full recursive serialization, for standalone use).
pub fn put_name(name: &Name, buf: &mut Vec<u8>) {
  match name.as_data() {
    NameData::Anonymous(_) => {
      put_u8(0, buf);
    },
    NameData::Str(parent, s, _) => {
      put_u8(1, buf);
      put_name(parent, buf);
      put_u64(s.len() as u64, buf);
      buf.extend_from_slice(s.as_bytes());
    },
    NameData::Num(parent, n, _) => {
      put_u8(2, buf);
      put_name(parent, buf);
      let bytes = n.to_le_bytes();
      put_u64(bytes.len() as u64, buf);
      buf.extend_from_slice(&bytes);
    },
  }
}

/// Deserialize a Name from bytes (full recursive deserialization).
pub fn get_name(buf: &mut &[u8]) -> Result<Name, String> {
  match get_u8(buf)? {
    0 => Ok(Name::anon()),
    1 => {
      let parent = get_name(buf)?;
      let len = get_u64(buf)? as usize;
      if buf.len() < len {
        return Err(format!(
          "get_name: need {} bytes for string, have {}",
          len,
          buf.len()
        ));
      }
      let (s_bytes, rest) = buf.split_at(len);
      *buf = rest;
      let s = String::from_utf8(s_bytes.to_vec())
        .map_err(|_| "get_name: invalid UTF-8")?;
      Ok(Name::str(parent, s))
    },
    2 => {
      let parent = get_name(buf)?;
      let len = get_u64(buf)? as usize;
      if buf.len() < len {
        return Err(format!(
          "get_name: need {} bytes for nat, have {}",
          len,
          buf.len()
        ));
      }
      let (n_bytes, rest) = buf.split_at(len);
      *buf = rest;
      let n = Nat::from_le_bytes(n_bytes);
      Ok(Name::num(parent, n))
    },
    x => Err(format!("get_name: invalid tag {x}")),
  }
}

/// Serialize a Name component (references parent by address).
/// Format: tag (1 byte) + parent_addr (32 bytes) + data
fn put_name_component(name: &Name, buf: &mut Vec<u8>) {
  match name.as_data() {
    NameData::Anonymous(_) => {
      put_u8(0, buf);
    },
    NameData::Str(parent, s, _) => {
      put_u8(1, buf);
      put_bytes(parent.get_hash().as_bytes(), buf);
      put_u64(s.len() as u64, buf);
      buf.extend_from_slice(s.as_bytes());
    },
    NameData::Num(parent, n, _) => {
      put_u8(2, buf);
      put_bytes(parent.get_hash().as_bytes(), buf);
      let bytes = n.to_le_bytes();
      put_u64(bytes.len() as u64, buf);
      buf.extend_from_slice(&bytes);
    },
  }
}

/// Deserialize a Name component using a lookup table for parents.
fn get_name_component(
  buf: &mut &[u8],
  names: &FxHashMap<Address, Name>,
) -> Result<Name, String> {
  match get_u8(buf)? {
    0 => Ok(Name::anon()),
    1 => {
      let parent_addr = get_address(buf)?;
      let parent = names.get(&parent_addr).cloned().ok_or_else(|| {
        format!("get_name_component: missing parent {:?}", parent_addr)
      })?;
      let len = get_u64(buf)? as usize;
      if buf.len() < len {
        return Err(format!(
          "get_name_component: need {} bytes, have {}",
          len,
          buf.len()
        ));
      }
      let (s_bytes, rest) = buf.split_at(len);
      *buf = rest;
      let s = String::from_utf8(s_bytes.to_vec())
        .map_err(|_| "get_name_component: invalid UTF-8")?;
      Ok(Name::str(parent, s))
    },
    2 => {
      let parent_addr = get_address(buf)?;
      let parent = names.get(&parent_addr).cloned().ok_or_else(|| {
        format!("get_name_component: missing parent {:?}", parent_addr)
      })?;
      let len = get_u64(buf)? as usize;
      if buf.len() < len {
        return Err(format!(
          "get_name_component: need {} bytes, have {}",
          len,
          buf.len()
        ));
      }
      let (n_bytes, rest) = buf.split_at(len);
      *buf = rest;
      let n = Nat::from_le_bytes(n_bytes);
      Ok(Name::num(parent, n))
    },
    x => Err(format!("get_name_component: invalid tag {x}")),
  }
}

// ============================================================================
// Named serialization
// ============================================================================

use super::env::{LazyMetaWindow, Named};
use super::metadata::{
  ConstantMeta, NameGet, NameIndex, NamePut, NameReverseIndex,
};

/// Serialize a Named entry with indexed metadata.
pub fn put_named_indexed(
  named: &Named,
  idx: &NameIndex,
  consts: &[Address],
  scratch: &mut Vec<u8>,
  buf: &mut Vec<u8>,
) -> Result<(), String> {
  // The entry's constant is written as its rank in §2's ascending
  // address order (`consts` is the writer's sorted const-address
  // table). An address outside §2 is unrepresentable — reject at
  // write time rather than emit a file every reader refuses.
  let rank = consts.binary_search(&named.addr).map_err(|_| {
    format!(
      "put_named_indexed: constant {} not present in consts — named \
       entries must reference stored constants",
      named.addr.hex()
    )
  })?;
  put_u64(rank as u64, buf);
  // Per-name reducibility hints in the skippable entry header — the
  // EXACT per-definition value (the §3 per-address channel min-merges
  // alias collisions; see `Named::hints`).
  put_u64(fuse_opt_hint(named.hints()), buf);
  // Metadata blob, length-prefixed so scanners (`parse_lazy_index`,
  // hint readers) can skip it without parsing. Demoted entries decode
  // here and re-encode through the name index — the raw and indexed
  // encodings share the wire format, differing only in how name
  // references are written.
  scratch.clear();
  named.meta_checked()?.put_with(NamePut::Indexed(idx), scratch)?;
  // Serialize original as Option: 0 = None, 1 = Some(addr, meta). The
  // original's address stays a raw 32 bytes: it can reference an
  // assumed constant that is NOT stored in §2 (prune cut bundles), so
  // a §2 index cannot represent it.
  match named.original_checked()? {
    None => scratch.push(0),
    Some((addr, meta)) => {
      scratch.push(1);
      put_address(&addr, scratch);
      meta.put_with(NamePut::Indexed(idx), scratch)?;
    },
  }
  put_u64(scratch.len() as u64, buf);
  buf.extend_from_slice(scratch);
  Ok(())
}

/// How §5 resolves its TagN constant indices back to addresses: from a
/// plain address vector (the full readers' §2 scan order) or from the
/// lazy index's §2 windows (cursor/lazy readers). Mirrors [`NameGet`].
#[derive(Clone, Copy)]
pub enum ConstGet<'a> {
  Addrs(&'a [Address]),
  Slices(&'a [LazyConstSlice]),
}

impl ConstGet<'_> {
  fn addr(&self, i: usize, ctx: &str) -> Result<Address, String> {
    let (addr, len) = match self {
      ConstGet::Addrs(v) => (v.get(i).cloned(), v.len()),
      ConstGet::Slices(v) => (v.get(i).map(|s| s.addr.clone()), v.len()),
    };
    addr.ok_or_else(|| {
      format!(
        "{ctx}: constant index {i} out of range ({len} \
         consts){PRE_COMPACT_KEYS}"
      )
    })
  }
}

/// Deserialize a Named entry with indexed metadata.
pub fn get_named_indexed(
  buf: &mut &[u8],
  rev: &NameReverseIndex,
  consts: ConstGet<'_>,
) -> Result<Named, String> {
  let const_idx = get_u64(buf)? as usize;
  let addr = consts.addr(const_idx, "get_named_indexed")?;
  let hints = unfuse_opt_hint(get_u64(buf)?)
    .map_err(|e| format!("get_named_indexed: {e}"))?;
  let meta_len = get_u64(buf)? as usize;
  if buf.len() < meta_len {
    return Err(format!(
      "get_named_indexed: metadata blob needs {meta_len} bytes, have \
       {}{PRE_COMPACT_KEYS}",
      buf.len()
    ));
  }
  let (window, rest) = buf.split_at(meta_len);
  *buf = rest;
  // A parse failure inside the framed window (EOF before the grammar
  // is done) means the header length disagrees with the content —
  // surface it as the framing diagnostic, keeping the inner error.
  let frame_err = |e: String| {
    format!(
      "get_named_indexed: metadata blob length mismatch (header says \
       {meta_len}; parse failed inside the window: {e}){PRE_NORMAL_LEVELS}"
    )
  };
  let (meta, m_len) = decode_window_meta(window, rev).map_err(frame_err)?;
  check_window_orig_tag(window, m_len)
    .map_err(|e| orig_tag_err(e, frame_err))?;
  let mut named = Named::new(addr, meta);
  named.set_hints(hints);
  let end = m_len + 1;
  // The header's length must frame exactly the bytes the parsers
  // consumed — a mismatch means a desynced, old-format, or tampered
  // entry.
  if end != window.len() {
    return Err(format!(
      "get_named_indexed: metadata blob length mismatch (header says \
       {meta_len}, parsed {end}){PRE_NORMAL_LEVELS}"
    ));
  }
  Ok(named)
}

/// Decode the metadata part of a §5 window (the `meta_len`-framed blob
/// holding meta + the `Named.original` tag). Returns the meta and its
/// encoded length within the window. The window grammar lives in this
/// helper and [`check_window_orig_tag`] — `get_named_indexed` and the
/// lazy [`crate::env::LazyMetaWindow`] both parse through them.
pub(crate) fn decode_window_meta(
  window: &[u8],
  rev: &NameReverseIndex,
) -> Result<(ConstantMeta, usize), String> {
  let mut slice: &[u8] = window;
  let meta = ConstantMeta::get_with(&mut slice, NameGet::Indexed(rev))?;
  Ok((meta, window.len() - slice.len()))
}

/// The message every reader gives for a §5 entry that carries
/// `Named.original`. Mirrors Lean `Ixon.namedOriginalRefused`.
pub const NAMED_ORIGINAL_REFUSED: &str = "§5 named entry carries \
  Named.original (a pre-rewrite form of an auxiliary-regenerated \
  constant): only the retired Rust compiler wrote it, and such .ixe files \
  are not supported; recompile the source with the current compiler";

/// Check the `Named.original` tag right after the meta part of a §5
/// window. `0` is the only accepted value: `1` introduces an original
/// form, which every reader refuses ([`NAMED_ORIGINAL_REFUSED`]), and any
/// other value is malformed. The tag is the window's last byte. Mirrors
/// Lean `Ixon.getNamedOriginalTag`.
pub(crate) fn check_window_orig_tag(
  window: &[u8],
  meta_len: usize,
) -> Result<(), String> {
  let mut slice: &[u8] = window
    .get(meta_len..)
    .ok_or_else(|| "Named.original: window truncated".to_string())?;
  match get_u8(&mut slice)? {
    0 => Ok(()),
    1 => Err(NAMED_ORIGINAL_REFUSED.to_string()),
    x => Err(format!("Named.original: invalid tag {x}")),
  }
}

/// A [`check_window_orig_tag`] error as the window parsers report it: the
/// refusal as is, a truncated or invalid tag as a framing error.
fn orig_tag_err(e: String, frame_err: impl Fn(String) -> String) -> String {
  if e == NAMED_ORIGINAL_REFUSED { e } else { frame_err(e) }
}

/// Validate the full interior structure of a §5 metadata window
/// (`ConstantMeta` + the `Named.original` tag + exact framing), returning
/// the meta part's length for [`crate::env::LazyMetaWindow`] while
/// dropping the decoded metadata immediately so lazy/demoted loads reject
/// corrupt interior §5 bytes, and a carried original form, at load time
/// without retaining metadata ASTs.
pub(crate) fn validate_window(
  window: &[u8],
  rev: &NameReverseIndex,
) -> Result<usize, String> {
  let meta_len = window.len();
  let frame_err = |e: String| {
    format!(
      "get_named_indexed: metadata blob length mismatch (header says \
       {meta_len}; parse failed inside the window: {e}){PRE_NORMAL_LEVELS}"
    )
  };
  let (_meta, m_len) = decode_window_meta(window, rev).map_err(frame_err)?;
  check_window_orig_tag(window, m_len)
    .map_err(|e| orig_tag_err(e, frame_err))?;
  let end = m_len + 1;
  if end != window.len() {
    return Err(format!(
      "get_named_indexed: metadata blob length mismatch (header says \
       {meta_len}, parsed {end}){PRE_NORMAL_LEVELS}"
    ));
  }
  Ok(m_len)
}

/// Streaming cursor over an env's §5 named entries: parse one `Named`
/// at a time against this file's own §4 reverse index, hand it out,
/// drop it. Entries arrive in the file's canonical ascending
/// name-hash order (which is exactly `Name`'s `Ord`), so two cursors
/// merge-join by name.
///
/// This exists for the diff meta sweep: raw §5 windows are NOT
/// comparable across files (metadata name references are file-relative
/// §4 indices — identical metadata serializes to different bytes over
/// different name tables), but parsed [`Named`] values are
/// Address-valued and file-independent. Streaming keeps resident
/// metadata O(1) instead of the full reader's everything-at-once.
pub struct NamedMetaCursor<'a> {
  previous: Option<Address>,
  buf: &'a [u8],
  remaining: u64,
  index: &'a LazyIndex,
}

// §5 is ordered by the hash, independently of the §4 topological index.
fn check_named_order(
  previous: &mut Option<Address>,
  current: &Address,
) -> Result<(), String> {
  if previous.as_ref().is_some_and(|p| p >= current) {
    return Err("§5 names must be strictly ascending by hash".into());
  }
  *previous = Some(current.clone());
  Ok(())
}

impl<'a> NamedMetaCursor<'a> {
  /// Open a cursor at `index.named_section_offset` within `data` — the
  /// exact buffer [`Env::parse_lazy_index`] produced `index` from.
  pub fn open(
    data: &'a [u8],
    index: &'a LazyIndex,
  ) -> Result<NamedMetaCursor<'a>, String> {
    let mut buf = data.get(index.named_section_offset..).ok_or_else(|| {
      format!(
        "NamedMetaCursor: §5 offset {} out of bounds ({} bytes)",
        index.named_section_offset,
        data.len()
      )
    })?;
    let remaining = get_u64(&mut buf)?;
    if remaining as usize != index.named.len() {
      return Err(format!(
        "NamedMetaCursor: §5 count {} disagrees with the index ({} entries)",
        remaining,
        index.named.len()
      ));
    }
    Ok(NamedMetaCursor { previous: None, buf, remaining, index })
  }

  /// Parse the next entry: `(name-component hash, Named)`; `None` once
  /// the section is exhausted.
  pub fn next_entry(&mut self) -> Result<Option<(Address, Named)>, String> {
    if self.remaining == 0 {
      return Ok(None);
    }
    self.remaining -= 1;
    let name_idx = get_u64(&mut self.buf)? as usize;
    let name_addr =
      self.index.name_reverse_index.get(name_idx).cloned().ok_or_else(
        || {
          format!(
            "NamedMetaCursor: §5 name index {name_idx} out of range ({} \
           names){PRE_COMPACT_KEYS}",
            self.index.name_reverse_index.len()
          )
        },
      )?;
    check_named_order(&mut self.previous, &name_addr)?;
    let named = get_named_indexed(
      &mut self.buf,
      &self.index.name_reverse_index,
      ConstGet::Slices(&self.index.consts),
    )?;
    Ok(Some((name_addr, named)))
  }
}

// ============================================================================
// Env serialization
// ============================================================================

use super::comm::Comm;
use super::env::{Env, LazyConstSlice, LazyIndex, LazyNamed, RoleBinding};
#[cfg(not(target_arch = "riscv64"))]
use super::merkle::merkle_root_canonical_sorted;
use super::merkle::{merkle_root_canonical, zero_address};

impl Env {
  /// TagN flag for Env (0xE).
  pub const FLAG: u8 = 0xE;

  /// Envelope storage versions are separate from the checked object format.
  pub const CHECKED_FORMAT_VERSION: u8 = 4;
  /// The envelope without a role binding.
  pub const LEGACY_ENV_VERSION: u64 = 4;
  /// The role-bound envelope: the legacy layout with the role binding
  /// (address, length, bytes) after the bundle header.
  pub const BINDING_ENV_VERSION: u64 = 5;
  /// Compatibility alias for the original v4 envelope.
  pub const VERSION: u64 = Self::LEGACY_ENV_VERSION;
  /// Claim, proof, catalog and resource scopes still bind checked format 4.
  pub const OBJECT_FORMAT: u8 = Self::CHECKED_FORMAT_VERSION;

  /// The envelope version the writers emit: the role-bound envelope when a
  /// role binding is present, the legacy envelope otherwise.
  pub fn envelope_version(&self) -> u64 {
    if self.role_binding.is_some() {
      Self::BINDING_ENV_VERSION
    } else {
      Self::LEGACY_ENV_VERSION
    }
  }

  fn put_binding_header(&self, buf: &mut Vec<u8>) {
    if let Some(binding) = &self.role_binding {
      put_address(&binding.address, buf);
      put_u64(binding.bytes.len() as u64, buf);
      buf.extend_from_slice(binding.bytes.as_ref());
    }
  }

  /// Serialize an Env to bytes.
  ///
  /// Streaming design: for each section, collect only the *keys* from the
  /// underlying DashMap, sort them (in parallel for the big ones), then
  /// look up each value via `DashMap::get` and serialize it. The `Ref`
  /// guard returned by `get` drops at the end of each loop iteration, so
  /// at most one value is held live beyond the DashMap's own storage —
  /// peak RAM stays close to the steady-state env size instead of 2×.
  ///
  /// Why not just iterate the DashMap directly? Serialization requires a
  /// canonical order (byte-determinism across runs and across different
  /// insertion orders), and DashMap iteration order is shard-dependent.
  /// Sorting the keys is the minimum work to guarantee that.
  pub fn put(&self, buf: &mut Vec<u8>) -> Result<(), String> {
    #[cfg(not(target_arch = "riscv64"))]
    use rayon::slice::ParallelSliceMut;

    // Chatty per-section logging, off unless IX_VERBOSE=1 (or its
    // pipeline-wide alias IX_COMPILE_DBG), so we can diagnose
    // serialization stalls on huge envs (Mathlib: ~1M consts).
    let verbose = std::env::var("IX_VERBOSE").is_ok()
      || std::env::var("IX_COMPILE_DBG").is_ok();
    let overall_start = std::time::Instant::now();

    if let Some(binding) = &self.role_binding {
      binding.check_hash()?;
    }
    // Header: TagN with flag=0xE, value=the envelope version
    TagN::put(4, Self::FLAG, self.envelope_version(), buf);

    // ─────────────────────────────────────────────────────────────────────
    // Canonical merkle root over consts.keys()
    //
    // Hoisted before section 1 so we can sort const_addrs once and reuse
    // it for section 2 below. Always 32 bytes (non-optional) — empty
    // const sets serialize as `zero_address()` (a fixed sentinel that
    // cannot collide with any non-empty canonical root since
    // `merkle_root_canonical` always returns a Blake3 hash for n>=1).
    // Verifiers recompute on deserialize and reject mismatches.
    // ─────────────────────────────────────────────────────────────────────
    let mut const_addrs: Vec<Address> =
      self.consts.iter().map(|e| e.key().clone()).collect();
    #[cfg(not(target_arch = "riscv64"))]
    const_addrs.par_sort_unstable();
    #[cfg(target_arch = "riscv64")]
    const_addrs.sort_unstable();
    // Keys are unique (map) and just sorted — the `_sorted` variant
    // skips the internal clone+re-sort and hashes levels in parallel.
    #[cfg(not(target_arch = "riscv64"))]
    let root =
      merkle_root_canonical_sorted(&const_addrs).unwrap_or_else(zero_address);
    #[cfg(target_arch = "riscv64")]
    let root = merkle_root_canonical(&const_addrs).unwrap_or_else(zero_address);
    put_address(&root, buf);

    // ─────────────────────────────────────────────────────────────────────
    // Bundle header fields: distinguished root + assumed-present list
    // (see `Env::main` / `Env::assumptions`). Writer-side sanity: a
    // `main` outside `consts` would produce a file every reader
    // rejects — fail here with the clearer message.
    // ─────────────────────────────────────────────────────────────────────
    if let Some(m) = &self.main
      && self.consts.get(m).is_none()
    {
      return Err(format!("Env::put: main {} not present in consts", m.hex()));
    }
    put_opt_addr(&self.main, buf);
    let mut assumption_addrs: Vec<Address> =
      self.assumptions.iter().cloned().collect();
    assumption_addrs.sort_unstable();
    put_u64(assumption_addrs.len() as u64, buf);
    for addr in &assumption_addrs {
      put_address(addr, buf);
    }
    self.put_binding_header(buf);

    // ─────────────────────────────────────────────────────────────────────
    // Section 1: Blobs (Address -> bytes)
    // ─────────────────────────────────────────────────────────────────────
    let sec_start = std::time::Instant::now();
    if verbose {
      eprintln!("[Env::put] section 1/6 blobs: {} entries", self.blobs.len(),);
    }
    let mut blob_addrs: Vec<Address> =
      self.blobs.iter().map(|e| e.key().clone()).collect();
    #[cfg(not(target_arch = "riscv64"))]
    blob_addrs.par_sort_unstable();
    #[cfg(target_arch = "riscv64")]
    blob_addrs.sort_unstable();
    put_u64(blob_addrs.len() as u64, buf);
    for addr in &blob_addrs {
      if let Some(entry) = self.blobs.get(addr) {
        let bytes = entry.value();
        put_address(addr, buf);
        put_u64(bytes.len() as u64, buf);
        buf.extend_from_slice(bytes);
      }
    }
    if verbose {
      eprintln!(
        "[Env::put] section 1/6 blobs done in {:.1}s ({} bytes so far)",
        sec_start.elapsed().as_secs_f64(),
        buf.len(),
      );
    }

    // ─────────────────────────────────────────────────────────────────────
    // Section 2: Consts (Address -> Constant)
    //
    // Reuses the already-collected+sorted `const_addrs` from the merkle
    // root computation above.
    // ─────────────────────────────────────────────────────────────────────
    let sec_start = std::time::Instant::now();
    if verbose {
      eprintln!("[Env::put] section 2/6 consts: {} entries", self.consts.len(),);
    }
    if verbose {
      eprintln!(
        "[Env::put] section 2/6 consts: collected+sorted in {:.1}s, \
         streaming put...",
        sec_start.elapsed().as_secs_f64(),
      );
    }
    let put_start = std::time::Instant::now();
    put_u64(const_addrs.len() as u64, buf);
    for addr in &const_addrs {
      if let Some(entry) = self.consts.get(addr) {
        put_address(addr, buf);
        // Length-prefix sidecar (TagN) so lazy loaders can slice each
        // constant without parsing its TagN envelope. The length is
        // NOT part of the content-addressed bytes — `Address::hash` is
        // computed only over `raw_bytes()`.
        let bytes = entry.value().raw_bytes();
        TagN::put(0, 0, bytes.len() as u64, buf);
        buf.extend_from_slice(bytes);
      }
    }
    if verbose {
      eprintln!(
        "[Env::put] section 2/6 consts done: put in {:.1}s, total {:.1}s \
         ({} bytes so far)",
        put_start.elapsed().as_secs_f64(),
        sec_start.elapsed().as_secs_f64(),
        buf.len(),
      );
    }

    // ─────────────────────────────────────────────────────────────────────
    // Section 3: anon_hints (§2 index -> ReducibilityHints)
    //
    // The canonical hint channel, placed before the metadata sections
    // so `get_anon`/`get_anon_mmap` can stop right after it (they
    // never touch names/named/comms). `anon_hints` is the single home
    // for hints: the compiler registers them per constant address
    // (`Env::register_hint`) and readers fill the map from this very
    // section. Hints are performance-only advice and intentionally
    // NOT covered by the consts merkle root.
    //
    // Entries are keyed by rank in §2's ascending-address order,
    // delta-coded against the previous entry (the address sort below
    // is load-bearing: it makes the ranks strictly ascending), with
    // the hint fused into one TagN value — 2-3 bytes per entry
    // instead of a redundant 32-byte address.
    // ─────────────────────────────────────────────────────────────────────
    let sec_start = std::time::Instant::now();
    let mut hint_pairs: Vec<(Address, ReducibilityHints)> =
      self.anon_hints.iter().map(|e| (e.key().clone(), *e.value())).collect();
    hint_pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    put_u64(hint_pairs.len() as u64, buf);
    let mut prev: u64 = 0; // rank + 1 of the previous entry
    for (addr, hints) in &hint_pairs {
      let rank = const_addrs.binary_search(addr).map_err(|_| {
        format!(
          "Env::put: anon_hints key {} not present in consts — hints \
           must be keyed by stored constant addresses",
          addr.hex()
        )
      })? as u64;
      put_u64(rank + 1 - prev, buf);
      put_u64(fuse_hint(hints), buf);
      prev = rank + 1;
    }
    if verbose {
      eprintln!(
        "[Env::put] section 3/6 anon_hints done: {} entries in {:.1}s \
         ({} bytes so far)",
        hint_pairs.len(),
        sec_start.elapsed().as_secs_f64(),
        buf.len(),
      );
    }

    // ─────────────────────────────────────────────────────────────────────
    // Section 4: Names (Address -> Name component, topologically sorted)
    // ─────────────────────────────────────────────────────────────────────
    // Topological sort ensures parents come before children so the name
    // index assigned during serialization is valid for all references that
    // follow (e.g., in metadata). `topological_sort_names` handles the
    // parallel key sort + DFS; see that function for details.
    let sec_start = std::time::Instant::now();
    if verbose {
      eprintln!(
        "[Env::put] section 4/6 names: topo-sorting {} entries",
        self.names.len(),
      );
    }
    let sorted_names = topological_sort_names(&self.names);
    if verbose {
      eprintln!(
        "[Env::put] section 4/6 names: topo-sorted in {:.1}s, serializing...",
        sec_start.elapsed().as_secs_f64(),
      );
    }
    let put_start = std::time::Instant::now();
    let mut name_index: NameIndex = NameIndex::new();
    put_u64(sorted_names.len() as u64, buf);
    for (i, (addr, name)) in sorted_names.iter().enumerate() {
      name_index.insert(addr.clone(), i as u64);
      put_address(addr, buf);
      put_name_component(name, buf);
    }
    if verbose {
      eprintln!(
        "[Env::put] section 4/6 names done: put in {:.1}s, total {:.1}s \
         ({} bytes so far)",
        put_start.elapsed().as_secs_f64(),
        sec_start.elapsed().as_secs_f64(),
        buf.len(),
      );
    }

    // ─────────────────────────────────────────────────────────────────────
    // Section 5: Named (Name -> Named metadata with indexed addresses)
    // ─────────────────────────────────────────────────────────────────────
    // Named values are the *largest* per-entry (each carries a ConstantMeta
    // with metadata arenas), so the streaming pattern's win is greatest
    // here: on Mathlib, avoiding the clone-into-Vec saves ~30 GB peak RAM.
    //
    // Key clone cost: a `Name` is `Arc<NameData>`, so each clone is a
    // single atomic refcount increment (<1s for 733k).
    let sec_start = std::time::Instant::now();
    if verbose {
      eprintln!("[Env::put] section 5/6 named: {} entries", self.named.len(),);
    }
    let mut named_keys: Vec<Name> =
      self.named.iter().map(|e| e.key().clone()).collect();
    // Sort by the cached name hash bytes — the section's canonical
    // order (ascending name hash, which is exactly `Name`'s `Ord`).
    #[cfg(not(target_arch = "riscv64"))]
    named_keys.par_sort_unstable_by(|a, b| {
      a.get_hash().as_bytes().cmp(b.get_hash().as_bytes())
    });
    #[cfg(target_arch = "riscv64")]
    named_keys.sort_unstable_by(|a, b| {
      a.get_hash().as_bytes().cmp(b.get_hash().as_bytes())
    });
    let put_start = std::time::Instant::now();
    put_u64(named_keys.len() as u64, buf);
    // Reusable scratch for the length-prefixed metadata blobs — keeps
    // this loop's allocations per-entry-bounded (put's streaming-RAM
    // property).
    let mut named_scratch: Vec<u8> = Vec::new();
    for name in &named_keys {
      if let Some(entry) = self.named.get(name) {
        // The name key is written as its §4 topo-order index — the
        // name-component address for a name is bytewise its hash.
        let name_addr = Address::from_blake3_hash(*name.get_hash());
        let name_idx =
          name_index.get(&name_addr).copied().ok_or_else(|| {
            format!(
              "Env::put: named key {} not present in the name table",
              name_addr.hex()
            )
          })?;
        put_u64(name_idx, buf);
        put_named_indexed(
          entry.value(),
          &name_index,
          &const_addrs,
          &mut named_scratch,
          buf,
        )?;
      }
    }
    if verbose {
      eprintln!(
        "[Env::put] section 5/6 named done: put in {:.1}s, total {:.1}s \
         ({} bytes so far)",
        put_start.elapsed().as_secs_f64(),
        sec_start.elapsed().as_secs_f64(),
        buf.len(),
      );
    }

    // ─────────────────────────────────────────────────────────────────────
    // Section 6: Comms (Address -> Comm) — typically empty on compile path
    // ─────────────────────────────────────────────────────────────────────
    let sec_start = std::time::Instant::now();
    if verbose {
      eprintln!("[Env::put] section 6/6 comms: {} entries", self.comms.len(),);
    }
    let mut comm_addrs: Vec<Address> =
      self.comms.iter().map(|e| e.key().clone()).collect();
    #[cfg(not(target_arch = "riscv64"))]
    comm_addrs.par_sort_unstable();
    #[cfg(target_arch = "riscv64")]
    comm_addrs.sort_unstable();
    put_u64(comm_addrs.len() as u64, buf);
    for addr in &comm_addrs {
      if let Some(entry) = self.comms.get(addr) {
        put_address(addr, buf);
        entry.value().put(buf);
      }
    }
    if verbose {
      eprintln!(
        "[Env::put] section 6/6 comms done in {:.1}s ({} bytes so far)",
        sec_start.elapsed().as_secs_f64(),
        buf.len(),
      );
    }

    // Optional Section 7: unhashed circuit metadata (`0xE8 0x10`).
    if let Some(cm) = &self.circuit_meta {
      cm.put_section(buf)?;
    }

    if verbose {
      eprintln!(
        "[Env::put] ALL DONE: {} bytes in {:.1}s",
        buf.len(),
        overall_start.elapsed().as_secs_f64(),
      );
    }
    Ok(())
  }

  /// Serialize the environment directly to a file, streaming entry by
  /// entry through a reusable staging buffer — nothing proportional to
  /// env size is allocated (contrast [`Env::put`], whose output `Vec`
  /// is ~env size). Returns the byte count written.
  ///
  /// MUST remain byte-identical with [`Env::put`] — checked by the
  /// `put_file_matches_put` test. Any format
  /// change lands in both or not at all.
  #[cfg(not(target_arch = "riscv64"))]
  pub fn put_file(&self, path: &std::path::Path) -> Result<u64, String> {
    use rayon::prelude::*;
    let mut const_addrs: Vec<Address> =
      self.consts.iter().map(|e| e.key().clone()).collect();
    const_addrs.par_sort_unstable();
    let root =
      merkle_root_canonical_sorted(&const_addrs).unwrap_or_else(zero_address);
    self.put_file_with_header(path, &const_addrs, &root)
  }

  /// [`Env::put_file`] with the sorted const-address table and its
  /// merkle root supplied by a caller that already has them (the
  /// catalog merge), so the table is not collected and sorted, nor the
  /// ~2·N-node tree hashed, a second time. `const_addrs` MUST be exactly
  /// `self.consts` keys lex-sorted, and `root` their canonical merkle
  /// root; debug builds assert the former.
  #[cfg(not(target_arch = "riscv64"))]
  pub fn put_file_with_header(
    &self,
    path: &std::path::Path,
    const_addrs: &[Address],
    root: &Address,
  ) -> Result<u64, String> {
    use rayon::prelude::*;
    use std::io::Write;
    debug_assert_eq!(const_addrs.len(), self.consts.len());
    // Per-section timing, mirroring `Env::put`'s logging (same knobs).
    // `put_file` is the production writer, so stalls here are otherwise
    // invisible — one opaque gap between "compile done" and the row.
    let verbose = std::env::var("IX_VERBOSE").is_ok()
      || std::env::var("IX_COMPILE_DBG").is_ok();
    let overall_start = std::time::Instant::now();
    let mut sec_start = std::time::Instant::now();
    if let Some(binding) = &self.role_binding {
      binding.check_hash()?;
    }
    let file = std::fs::File::create(path)
      .map_err(|e| format!("Env::put_file: create {}: {e}", path.display()))?;
    let mut w = std::io::BufWriter::with_capacity(8 * 1024 * 1024, file);
    let mut written: u64 = 0;
    let mut buf: Vec<u8> = Vec::with_capacity(64 * 1024);
    // Drain the staging buffer to the writer. Large constant bodies
    // bypass staging and go straight to the writer.
    macro_rules! emit {
      () => {
        if !buf.is_empty() {
          w.write_all(&buf)
            .map_err(|e| format!("Env::put_file: write: {e}"))?;
          written += buf.len() as u64;
          buf.clear();
        }
      };
    }

    // Header: TagN (flag=0xE, value=VERSION) + the caller-supplied
    // canonical merkle root over consts.keys().
    TagN::put(4, Self::FLAG, self.envelope_version(), &mut buf);
    put_address(root, &mut buf);
    if verbose {
      eprintln!(
        "[Env::put_file] header written ({} consts) in {:.1}s",
        const_addrs.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }

    // Bundle header fields: distinguished root + assumed-present list
    // (mirrors `Env::put`, including the writer-side main sanity check).
    if let Some(m) = &self.main
      && self.consts.get(m).is_none()
    {
      return Err(format!(
        "Env::put_file: main {} not present in consts",
        m.hex()
      ));
    }
    put_opt_addr(&self.main, &mut buf);
    let mut assumption_addrs: Vec<Address> =
      self.assumptions.iter().cloned().collect();
    assumption_addrs.sort_unstable();
    put_u64(assumption_addrs.len() as u64, &mut buf);
    for addr in &assumption_addrs {
      put_address(addr, &mut buf);
    }
    self.put_binding_header(&mut buf);

    // Section 1: Blobs
    let mut blob_addrs: Vec<Address> =
      self.blobs.iter().map(|e| e.key().clone()).collect();
    blob_addrs.par_sort_unstable();
    put_u64(blob_addrs.len() as u64, &mut buf);
    for addr in &blob_addrs {
      if let Some(entry) = self.blobs.get(addr) {
        let bytes = entry.value();
        put_address(addr, &mut buf);
        put_u64(bytes.len() as u64, &mut buf);
        buf.extend_from_slice(bytes);
        emit!();
      }
    }
    if verbose {
      eprintln!(
        "[Env::put_file] section 1/6 blobs done in {:.1}s ({written} bytes \
         written)",
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }

    // Section 2: Consts — the dominant bytes; raw_bytes stream straight
    // through with no intermediate copy of the constant bodies
    put_u64(const_addrs.len() as u64, &mut buf);
    for addr in const_addrs {
      if let Some(entry) = self.consts.get(addr) {
        put_address(addr, &mut buf);
        let bytes = entry.value().raw_bytes();
        TagN::put(0, 0, bytes.len() as u64, &mut buf);
        emit!();
        w.write_all(bytes)
          .map_err(|e| format!("Env::put_file: write const: {e}"))?;
        written += bytes.len() as u64;
      }
    }
    if verbose {
      eprintln!(
        "[Env::put_file] section 2/6 consts done in {:.1}s ({written} bytes \
         written)",
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }
    // Section 3: anon_hints — the canonical hint channel, serialized
    // straight from the map as delta-coded §2 ranks + fused hints
    // (see `Env::put`; the address sort is load-bearing).
    let mut hint_pairs: Vec<(Address, ReducibilityHints)> =
      self.anon_hints.iter().map(|e| (e.key().clone(), *e.value())).collect();
    hint_pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    put_u64(hint_pairs.len() as u64, &mut buf);
    let mut prev: u64 = 0; // rank + 1 of the previous entry
    for (addr, hints) in &hint_pairs {
      let rank = const_addrs.binary_search(addr).map_err(|_| {
        format!(
          "Env::put_file: anon_hints key {} not present in consts — \
           hints must be keyed by stored constant addresses",
          addr.hex()
        )
      })? as u64;
      put_u64(rank + 1 - prev, &mut buf);
      put_u64(fuse_hint(hints), &mut buf);
      prev = rank + 1;
      emit!();
    }
    if verbose {
      eprintln!(
        "[Env::put_file] section 3/6 anon_hints done in {:.1}s ({written} \
         bytes written)",
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }

    // Section 4: Names (topologically sorted; builds the name index the
    // Named section encodes through). The topo sort is single-threaded
    // over every name component — timed separately from the writes so
    // its share is visible (see `topological_sort_names`).
    let sorted_names = topological_sort_names(&self.names);
    if verbose {
      eprintln!(
        "[Env::put_file] section 4/6 names: topo sort of {} entries in \
         {:.1}s",
        sorted_names.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }
    let mut name_index: NameIndex = NameIndex::new();
    put_u64(sorted_names.len() as u64, &mut buf);
    for (i, (addr, name)) in sorted_names.iter().enumerate() {
      name_index.insert(addr.clone(), i as u64);
      put_address(addr, &mut buf);
      put_name_component(name, &mut buf);
      emit!();
    }
    if verbose {
      eprintln!(
        "[Env::put_file] section 4/6 names done in {:.1}s ({written} bytes \
         written)",
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }

    // Section 5: Named — the largest per-entry section, and the only
    // one whose per-entry encode is CPU-heavy (demoted entries decode
    // and re-encode through the name index). Chunks encode in parallel
    // into per-entry buffers and drain to the writer in order; the
    // chunk size bounds staged memory to a few MiB.
    let mut named_keys: Vec<Name> =
      self.named.iter().map(|e| e.key().clone()).collect();
    named_keys.par_sort_unstable_by(|a, b| {
      a.get_hash().as_bytes().cmp(b.get_hash().as_bytes())
    });
    put_u64(named_keys.len() as u64, &mut buf);
    emit!();
    for chunk in named_keys.chunks(4096) {
      let encoded: Vec<Vec<u8>> = chunk
        .into_par_iter()
        .map(|name| {
          let mut b = Vec::new();
          if let Some(entry) = self.named.get(name) {
            let name_addr = Address::from_blake3_hash(*name.get_hash());
            let name_idx =
              name_index.get(&name_addr).copied().ok_or_else(|| {
                format!(
                  "Env::put_file: named key {} not present in the name table",
                  name_addr.hex()
                )
              })?;
            put_u64(name_idx, &mut b);
            let mut scratch = Vec::new();
            put_named_indexed(
              entry.value(),
              &name_index,
              const_addrs,
              &mut scratch,
              &mut b,
            )?;
          }
          Ok::<_, String>(b)
        })
        .collect::<Result<_, _>>()?;
      for b in &encoded {
        w.write_all(b).map_err(|e| format!("Env::put_file: write: {e}"))?;
        written += b.len() as u64;
      }
    }
    if verbose {
      eprintln!(
        "[Env::put_file] section 5/6 named done in {:.1}s ({written} bytes \
         written)",
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }
    // Section 6: Comms
    let mut comm_addrs: Vec<Address> =
      self.comms.iter().map(|e| e.key().clone()).collect();
    comm_addrs.par_sort_unstable();
    put_u64(comm_addrs.len() as u64, &mut buf);
    for addr in &comm_addrs {
      if let Some(entry) = self.comms.get(addr) {
        put_address(addr, &mut buf);
        entry.value().put(&mut buf);
        emit!();
      }
    }

    // Optional Section 7: unhashed circuit metadata (`0xE8 0x10`).
    if let Some(cm) = &self.circuit_meta {
      cm.put_section(&mut buf)?;
    }

    emit!();
    w.flush().map_err(|e| format!("Env::put_file: flush: {e}"))?;
    if verbose {
      eprintln!(
        "[Env::put_file] section 6/6 comms done in {:.1}s · ALL DONE: \
         {written} bytes in {:.1}s",
        sec_start.elapsed().as_secs_f64(),
        overall_start.elapsed().as_secs_f64(),
      );
    }
    Ok(written)
  }

  /// Deserialize an Env from bytes.
  ///
  /// The whole buffer must be consumed — trailing bytes after the
  /// final section are rejected (truncation/concatenation guard).
  /// `parse_lazy_index` enforces the same; the early-stop readers
  /// (`get_anon`, `get_anon_mmap`) cannot make that check by design.
  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    Self::get_inner(buf, false)
  }

  /// [`Self::get`], keeping each `Named`'s §5 metadata window as
  /// verbatim bytes (one shared arena) decoded on demand instead of
  /// parsing it here — see [`LazyMetaWindow`]. The structured metadata
  /// for a whole env costs a large multiple of its encoding (and
  /// eagerly parsing it dominated the decompile pre-phase), so
  /// consumers that read metadata a bounded number of times per entry
  /// (decompile, `import_ixe`) use this to keep structured residency
  /// to one entry at a time and pay decode cost only for entries they
  /// touch. Trade-off: interior §5 corruption that [`Self::get`]
  /// rejects at load surfaces here as a panic on first decode (the
  /// window *framing* is still validated at load).
  pub fn get_demoted_named(buf: &mut &[u8]) -> Result<Self, String> {
    Self::get_inner(buf, true)
  }

  fn get_inner(buf: &mut &[u8], demote_named: bool) -> Result<Self, String> {
    // Per-section read attribution behind the same knobs as the write
    // side (`IX_VERBOSE` / `IX_COMPILE_DBG` — see `put_file`): this
    // parse is the decompile pre-phase, whose section split is
    // otherwise invisible.
    let verbose = std::env::var("IX_VERBOSE").is_ok()
      || std::env::var("IX_COMPILE_DBG").is_ok();
    let mut sec_start = std::time::Instant::now();
    let mut sec_bytes = buf.len();
    // Header: tag + stored merkle root (verified at the end against
    // the recomputed root; empty const sets store `zero_address()`) +
    // bundle fields.
    let EnvHeader { stored_root, main, assumptions, role_binding } =
      read_env_header(buf, "Env::get")?;

    #[cfg_attr(not(target_arch = "riscv64"), allow(unused_mut))]
    let mut env = Env::new();
    env.main = main;
    env.role_binding = role_binding;
    env.assumptions = assumptions.into_iter().collect();

    // Section 1: Blobs (hash-verified per entry)
    for (addr, bytes) in read_blob_section(buf, "Env::get")? {
      env.blobs.insert(addr, bytes);
    }
    if verbose {
      eprintln!(
        "[Env::get] section 1/6 blobs: {} entries ({} bytes) in {:.2}s",
        env.blobs.len(),
        sec_bytes - buf.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
      sec_bytes = buf.len();
    }

    // Section 2: Consts (lazy: read length prefix, slice bytes, defer parse)
    let num_consts = get_u64(buf)?;
    // §2 file order (ascending addresses, enforced below) — §3 hints
    // and §5 named entries key their constants by index into it.
    let mut consts_order: Vec<Address> =
      Vec::with_capacity(capped_capacity(num_consts, buf));
    let mut const_windows: Vec<(Address, &[u8])> =
      Vec::with_capacity(capped_capacity(num_consts, buf));
    for i in 0..num_consts {
      let addr = get_address(buf)?;
      let len = TagN::get(0, buf)?.value as usize;
      if buf.len() < len {
        return Err(format!(
          "Env::get: need {} bytes for constant, have {}",
          len,
          buf.len()
        ));
      }
      let (bytes, rest) = buf.split_at(len);
      *buf = rest;
      // §2 order is load-bearing for §3/§5 index resolution: writers
      // emit ascending addresses; a permuted section would silently
      // re-key every hint, so reject it outright.
      if let Some(prev) = consts_order.last()
        && *prev >= addr
      {
        return Err(format!(
          "Env::get: §2 constants not in strictly ascending address \
           order at idx {i}"
        ));
      }
      consts_order.push(addr.clone());
      const_windows.push((addr, bytes));
    }
    // Per-entry integrity: hash the bytes and compare with the stored
    // address. The env-level merkle root over `consts.keys()` catches
    // missing/extra entries but not byte-tampering of a constant whose
    // key is intact; without this check, corruption would slip past
    // `Env::get` and surface much later as a misleading parse error
    // inside `LazyConstant::get`. Runs after the framing pass so the
    // hashing goes wide (serial on the guest target).
    verify_const_hashes(&const_windows, "Env::get")?;
    for (addr, bytes) in const_windows {
      env
        .consts
        .insert(addr, crate::lazy::LazyConstant::from_bytes(bytes.into()));
    }
    if verbose {
      eprintln!(
        "[Env::get] section 2/6 consts: {num_consts} entries ({} bytes, \
         hash-verified) in {:.2}s",
        sec_bytes - buf.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
      sec_bytes = buf.len();
    }

    // `main` must reference a constant actually present in the file.
    if let Some(m) = &env.main
      && env.consts.get(m).is_none()
    {
      return Err(format!("Env::get: main {} not present in consts", m.hex()));
    }

    // Section 3: anon_hints (§2-index keyed; resolved via consts_order)
    let hints_entries = read_hints_section(
      buf,
      consts_order.len(),
      |i| consts_order[i].clone(),
      "Env::get",
    )?;
    let num_hints = hints_entries.len();
    for (addr, hints) in hints_entries {
      env.anon_hints.insert(addr, hints);
    }
    if verbose {
      eprintln!(
        "[Env::get] section 3/6 hints: {num_hints} entries ({} bytes) in \
         {:.2}s",
        sec_bytes - buf.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
      sec_bytes = buf.len();
    }

    // Section 4: Names (build lookup table and reverse index for metadata)
    let num_names = get_u64(buf)?;
    check_name_count(num_names, buf, "Env::get")?;
    // Pre-size the lookup: growth rehashes of a multi-million-entry
    // map are a measurable slice of the parse.
    let mut names_lookup: FxHashMap<Address, Name> =
      FxHashMap::with_capacity_and_hasher(
        capped_capacity(num_names, buf) + 1,
        Default::default(),
      );
    let mut name_reverse_index: NameReverseIndex =
      Vec::with_capacity(num_names as usize + 1);
    // Anonymous name is serialized first (index 0) — read it from the stream
    // along with all other names below. But pre-seed the lookup so name
    // reconstruction works for names whose parent is anonymous.
    let anon_addr = Address::from_blake3_hash(*Name::anon().get_hash());
    names_lookup.insert(anon_addr.clone(), Name::anon());
    env.names.insert(anon_addr, Name::anon());
    for _ in 0..num_names {
      let addr = get_address(buf)?;
      let name = get_name_component(buf, &names_lookup)?;
      check_name_address(&addr, &name, "Env::get")?;
      name_reverse_index.push(addr.clone());
      names_lookup.insert(addr.clone(), name.clone());
      env.names.insert(addr, name);
    }
    if verbose {
      eprintln!(
        "[Env::get] section 4/6 names: {num_names} entries ({} bytes) in \
         {:.2}s",
        sec_bytes - buf.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
      sec_bytes = buf.len();
    }

    // Section 5: Named (indexed metadata). The structured load parses
    // each entry eagerly; the demoted load keeps every entry's
    // `meta_len` window verbatim in one shared arena and decodes on
    // demand (`LazyMetaWindow`) — eagerly parsing all §5 metadata just
    // to re-demote it was the decompile pre-phase's dominant cost.
    let num_named = get_u64(buf)?;
    let name_reverse_index: Arc<NameReverseIndex> =
      Arc::new(name_reverse_index);
    let mut previous = None;
    if demote_named {
      let mut arena: Vec<u8> = Vec::new();
      let mut pending: Vec<(
        Name,
        Address,
        Option<ReducibilityHints>,
        usize,
        usize,
        usize,
      )> = Vec::with_capacity(capped_capacity(num_named, buf));
      for _ in 0..num_named {
        let name_idx = get_u64(buf)? as usize;
        let name_addr =
          name_reverse_index.get(name_idx).cloned().ok_or_else(|| {
            format!(
              "Env::get: §5 name index {name_idx} out of range ({} \
               names){PRE_COMPACT_KEYS}",
              name_reverse_index.len()
            )
          })?;
        check_named_order(&mut previous, &name_addr)?;
        // Entry header (outside the framed window), mirroring
        // `get_named_indexed`; the window is validated here without
        // retaining decoded metadata ASTs, then stored in the shared arena.
        let const_idx = get_u64(buf)? as usize;
        let addr = ConstGet::Addrs(&consts_order)
          .addr(const_idx, "get_named_indexed")?;
        let hints = unfuse_opt_hint(get_u64(buf)?)
          .map_err(|e| format!("get_named_indexed: {e}"))?;
        let meta_len = get_u64(buf)? as usize;
        if buf.len() < meta_len {
          return Err(format!(
            "get_named_indexed: metadata blob needs {meta_len} bytes, \
             have {}{PRE_COMPACT_KEYS}",
            buf.len()
          ));
        }
        let (window, rest) = buf.split_at(meta_len);
        *buf = rest;
        let split = validate_window(window, &name_reverse_index)?;
        let name = names_lookup.get(&name_addr).cloned().ok_or_else(|| {
          format!("Env::get: missing name for addr {:?}", name_addr)
        })?;
        let off = arena.len();
        arena.extend_from_slice(window);
        pending.push((name, addr, hints, off, meta_len, split));
      }
      // Freeze the arena once, then hand every entry an offset into it.
      let arena: Arc<[u8]> = arena.into();
      for (name, addr, hints, off, len, split) in pending {
        let named = Named::from_indexed_window(
          addr,
          hints,
          Arc::new(LazyMetaWindow::new_validated(
            arena.clone(),
            off,
            len,
            name_reverse_index.clone(),
            split,
          )),
        );
        env.named.insert(name, named);
      }
    } else {
      for _ in 0..num_named {
        let name_idx = get_u64(buf)? as usize;
        let name_addr =
          name_reverse_index.get(name_idx).cloned().ok_or_else(|| {
            format!(
              "Env::get: §5 name index {name_idx} out of range ({} \
               names){PRE_COMPACT_KEYS}",
              name_reverse_index.len()
            )
          })?;
        check_named_order(&mut previous, &name_addr)?;
        let named = get_named_indexed(
          buf,
          &name_reverse_index,
          ConstGet::Addrs(&consts_order),
        )?;
        let name = names_lookup.get(&name_addr).cloned().ok_or_else(|| {
          format!("Env::get: missing name for addr {:?}", name_addr)
        })?;
        env.named.insert(name, named);
      }
    }
    if verbose {
      eprintln!(
        "[Env::get] section 5/6 named: {num_named} entries ({} bytes) in \
         {:.2}s{}",
        sec_bytes - buf.len(),
        sec_start.elapsed().as_secs_f64(),
        if demote_named { " (demoted at parse)" } else { "" },
      );
      sec_start = std::time::Instant::now();
      sec_bytes = buf.len();
    }

    // Section 6: Comms
    let num_comms = get_u64(buf)?;
    for _ in 0..num_comms {
      let addr = get_address(buf)?;
      let comm = Comm::get(buf)?;
      env.comms.insert(addr, comm);
    }
    if verbose {
      eprintln!(
        "[Env::get] section 6/6 comms: {num_comms} entries ({} bytes) in \
         {:.2}s",
        sec_bytes - buf.len(),
        sec_start.elapsed().as_secs_f64(),
      );
      sec_start = std::time::Instant::now();
    }

    // Optional Section 7: unhashed circuit metadata (`0xE8 0x10`).
    env.circuit_meta = crate::circuit_meta::CircuitMeta::get_opt_section(buf)?;

    let root_start = sec_start;

    // Verify the stored merkle root matches what we'd compute from
    // the §2 addresses (already strictly ascending — enforced above,
    // so `consts_order` is the sorted, duplicate-free key set). Empty
    // const set → expected = zero_address(). Rejects any tampering
    // with the header. §2 enforced strictly ascending addresses, so
    // `consts_order` is sorted and duplicate-free — the `_sorted`
    // variant skips the internal clone+re-sort and hashes levels in
    // parallel (mirroring the write side).
    #[cfg(not(target_arch = "riscv64"))]
    let computed_root =
      merkle_root_canonical_sorted(&consts_order).unwrap_or_else(zero_address);
    #[cfg(target_arch = "riscv64")]
    let computed_root =
      merkle_root_canonical(&consts_order).unwrap_or_else(zero_address);
    if verbose {
      eprintln!(
        "[Env::get] merkle root over {} consts recomputed in {:.2}s",
        consts_order.len(),
        root_start.elapsed().as_secs_f64(),
      );
    }
    if computed_root != stored_root {
      return Err(format!(
        "Env::get: merkle root mismatch (stored={}, computed={})",
        stored_root.hex(),
        computed_root.hex(),
      ));
    }

    // Comms is the final section; anything after it is truncation
    // damage or concatenated garbage.
    if !buf.is_empty() {
      return Err(format!(
        "Env::get: {} trailing bytes after final section",
        buf.len()
      ));
    }

    Ok(env)
  }

  /// Parse an `.ixe` buffer into a metadata-light, **zero-copy** index for the
  /// anon/lazy check path (see [`LazyIndex`]). Mirrors [`Env::get`]'s section
  /// walk and reuses the same battle-tested parsers (so every metadata variant
  /// — e.g. `Mdata` — is handled), but:
  ///
  /// - constants are recorded as `(addr, offset, len)` windows into `data`
  ///   rather than copied/stored, and their bodies are never parsed here;
  ///   each window is hash-verified against its address, as in [`Env::get`];
  /// - the `names` table and each `Named`'s `ExprMetaArena` are parsed only to
  ///   advance the cursor and are then dropped, keeping just `name → addr` and
  ///   the per-`Defn` reducibility hint;
  /// - §3 hints and §6 comms are carried verbatim (both tiny), so an `Env`
  ///   rebuilt from the index (see [`Env::from_lazy_index`]) matches the full
  ///   reader on every anon-visible section.
  ///
  /// `data` must be the whole buffer (offsets are relative to its start). The
  /// env-level merkle root over const addresses is still re-verified. Since
  /// this reader now consumes every section, trailing bytes are rejected
  /// exactly as in [`Env::get`].
  pub fn parse_lazy_index(data: &[u8]) -> Result<LazyIndex, String> {
    Self::parse_lazy_index_with_names(data).map(|(index, _)| index)
  }

  /// [`Env::parse_lazy_index`], additionally returning the §4
  /// Address→Name component lookup. The lookup is built during the
  /// walk regardless (§4 parsing resolves parent references through
  /// it); the plain variant just drops it. Consumers that resolve
  /// metadata name references from §5 windows — the streaming prune —
  /// need it.
  pub fn parse_lazy_index_with_names(
    data: &[u8],
  ) -> Result<(LazyIndex, FxHashMap<Address, Name>), String> {
    let mut buf: &[u8] = data;

    // Header: tag + merkle root + bundle fields.
    let EnvHeader { stored_root, main, assumptions, role_binding } =
      read_env_header(&mut buf, "parse_lazy_index")?;

    let mut index =
      LazyIndex { main, assumptions, role_binding, ..LazyIndex::default() };

    // Section 1: Blobs (copied — small, and the kernel ingests their
    // bytes; hash-verified per entry).
    index.blobs = read_blob_section(&mut buf, "parse_lazy_index")?;

    // Section 2: Consts — record offset windows, never parse the bodies.
    let num_consts = get_u64(&mut buf)?;
    for i in 0..num_consts {
      let addr = get_address(&mut buf)?;
      let len = TagN::get(0, &mut buf)?.value as usize;
      // Position of the body within `data` = bytes consumed so far.
      let offset = data.len() - buf.len();
      if buf.len() < len {
        return Err(format!(
          "parse_lazy_index: need {} bytes for constant, have {}",
          len,
          buf.len()
        ));
      }
      buf = &buf[len..];
      // §2 order is load-bearing for §3/§5 index resolution (and for
      // the sort-free merkle recompute below) — enforce it.
      if let Some(prev) = index.consts.last()
        && prev.addr >= addr
      {
        return Err(format!(
          "parse_lazy_index: §2 constants not in strictly ascending \
           address order at idx {i}"
        ));
      }
      index.consts.push(LazyConstSlice { addr, offset, len });
    }
    // Per-entry integrity, as in `Env::get`: every window's bytes hash to
    // the address it is stored under. The windows are handed out as the
    // records of those addresses, so an unauthenticated window would let a
    // record's content depend on the file rather than on its address.
    let windows: Vec<(Address, &[u8])> = index
      .consts
      .iter()
      .map(|c| (c.addr.clone(), &data[c.offset..c.offset + c.len]))
      .collect();
    verify_const_hashes(&windows, "parse_lazy_index")?;

    // Section 3: anon_hints — kept verbatim (resolved to addresses) on
    // the index for full-reader parity. The §2 windows are the
    // index→address table.
    index.hints = read_hints_section(
      &mut buf,
      index.consts.len(),
      |i| index.consts[i].addr.clone(),
      "parse_lazy_index",
    )?;

    // Section 4: Names — parsed to build the index for metadata
    // decoding. The reverse index is retained on the LazyIndex so §5
    // entries can be re-parsed standalone later (the diff meta sweep);
    // the Address→Name lookup is dropped (LazyNamed carries the Names).
    let num_names = get_u64(&mut buf)?;
    check_name_count(num_names, buf, "parse_lazy_index")?;
    let mut names_lookup: FxHashMap<Address, Name> = FxHashMap::default();
    let mut name_reverse_index: NameReverseIndex =
      Vec::with_capacity(num_names as usize + 1);
    let anon_addr = Address::from_blake3_hash(*Name::anon().get_hash());
    names_lookup.insert(anon_addr, Name::anon());
    for _ in 0..num_names {
      let addr = get_address(&mut buf)?;
      let name = get_name_component(&mut buf, &names_lookup)?;
      check_name_address(&addr, &name, "parse_lazy_index")?;
      name_reverse_index.push(addr.clone());
      names_lookup.insert(addr, name);
    }
    index.name_reverse_index = name_reverse_index;

    // Section 5: Named — keep `name → addr`; the full ConstantMeta
    // (arena, Mdata, ...) is parsed then discarded. The section
    // offset is recorded so a [`NamedMetaCursor`] can re-walk it
    // without re-parsing the earlier sections.
    index.named_section_offset = data.len() - buf.len();
    let mut previous = None;
    let num_named = get_u64(&mut buf)?;
    for _ in 0..num_named {
      let name_idx = get_u64(&mut buf)? as usize;
      let name_addr =
        index.name_reverse_index.get(name_idx).cloned().ok_or_else(|| {
          format!(
            "parse_lazy_index: §5 name index {name_idx} out of range ({} \
             names){PRE_COMPACT_KEYS}",
            index.name_reverse_index.len()
          )
        })?;
      check_named_order(&mut previous, &name_addr)?;
      // Entry header: const rank + per-name hint + metadata blob
      // length. The blob is SKIPPED — this is the payoff of the
      // length-prefixed layout: the lazy index never parses metadata
      // arenas just to find entry boundaries. A `NamedMetaCursor`
      // re-opened at `named_section_offset` parses them on demand.
      let const_rank = get_u64(&mut buf)? as usize;
      let addr =
        ConstGet::Slices(&index.consts).addr(const_rank, "parse_lazy_index")?;
      let hints = unfuse_opt_hint(get_u64(&mut buf)?)
        .map_err(|e| format!("parse_lazy_index: {e}"))?;
      let meta_len = get_u64(&mut buf)? as usize;
      if buf.len() < meta_len {
        return Err(format!(
          "parse_lazy_index: §5 metadata blob needs {meta_len} bytes, \
           have {}{PRE_COMPACT_KEYS}",
          buf.len()
        ));
      }
      buf = &buf[meta_len..];
      let name = names_lookup.get(&name_addr).cloned().ok_or_else(|| {
        format!("parse_lazy_index: missing name for addr {:?}", name_addr)
      })?;
      index.named.push(LazyNamed { name, addr, hints });
    }

    // Section 6: Comms — carried verbatim (tiny; empty for
    // compile-produced envs). The check path ignores them, but
    // `Env::from_lazy_index` consumers (e.g. `ix diff`) want parity
    // with the full reader.
    let num_comms = get_u64(&mut buf)?;
    for _ in 0..num_comms {
      let addr = get_address(&mut buf)?;
      let comm = Comm::get(&mut buf)?;
      index.comms.push((addr, comm));
    }

    // Optional Section 7: unhashed circuit metadata (`0xE8 0x10`).
    index.circuit_meta =
      crate::circuit_meta::CircuitMeta::get_opt_section(&mut buf)?;

    // Every section consumed — enforce EOF like `Env::get`.
    if !buf.is_empty() {
      return Err(format!(
        "parse_lazy_index: {} trailing bytes after final section",
        buf.len()
      ));
    }

    // Re-verify the merkle root over const addresses (header
    // integrity). §2 ascending order was enforced during the scan, so
    // the collected addresses are already the sorted key set.
    let const_addrs: Vec<Address> =
      index.consts.iter().map(|c| c.addr.clone()).collect();
    let computed_root =
      merkle_root_canonical(&const_addrs).unwrap_or_else(zero_address);
    if computed_root != stored_root {
      return Err(format!(
        "parse_lazy_index: merkle root mismatch (stored={}, computed={})",
        stored_root.hex(),
        computed_root.hex(),
      ));
    }

    // `main` must reference a constant present in the file.
    if let Some(m) = &index.main
      && const_addrs.binary_search(m).is_err()
    {
      return Err(format!(
        "parse_lazy_index: main {} not present in consts",
        m.hex()
      ));
    }

    Ok((index, names_lookup))
  }

  /// [`Env::prune_to_closure`] over a lazily-loaded env — the
  /// streaming-metadata pack path. `self` must be the env built by
  /// [`Env::from_lazy_index`]/[`Env::from_lazy_index_mmap`] from
  /// `index` over `data`, and `names` the §4 lookup from
  /// [`Env::parse_lazy_index_with_names`]. Each fixpoint round
  /// re-streams §5 with a [`NamedMetaCursor`], materializing `Named`
  /// entries only for carried constants — resident metadata is
  /// O(survivors) instead of O(env), the full reader's cost. The carry
  /// logic is [`Env::carry_named_entry`], shared with the in-memory
  /// prune, so the two paths produce identical bundles.
  #[cfg(not(target_arch = "riscv64"))]
  pub fn prune_to_closure_streaming(
    &self,
    index: &LazyIndex,
    data: &[u8],
    names: &FxHashMap<Address, Name>,
    main: &Address,
    assumed: &FxHashSet<Address>,
  ) -> Result<Env, String> {
    let (mut out, mut visited, mut pending) = Self::prune_init(main, assumed)?;
    out.role_binding = self.role_binding.clone();
    let mut support = crate::binding_support::BindingSupport::new(self)?;
    if let Some(support) = &mut support {
      support.seed(self, assumed, &mut visited, &mut pending)?;
    }
    let mut named_done: FxHashSet<Name> = FxHashSet::default();
    // §5 name → constant address, from the index (no metadata parse).
    let named_addrs: FxHashMap<&Name, &Address> =
      index.named.iter().map(|n| (&n.name, &n.addr)).collect();
    self.prune_fixpoint_streaming(
      index,
      data,
      names,
      &named_addrs,
      &mut out,
      &mut visited,
      &mut pending,
      &mut named_done,
      assumed,
      support.as_mut(),
    )?;
    if let Some(support) = support {
      support.finish(self, &out)?;
    }
    out.circuit_meta = self
      .circuit_meta
      .as_ref()
      .and_then(|cm| cm.prune_to_consts(|a| out.consts.contains_key(a)));
    Ok(out)
  }

  /// The value and streamed named passes of
  /// [`Self::prune_to_closure_streaming`], run until the named pass finds no
  /// new DAG work.
  #[cfg(not(target_arch = "riscv64"))]
  #[allow(clippy::too_many_arguments)]
  fn prune_fixpoint_streaming(
    &self,
    index: &LazyIndex,
    data: &[u8],
    names: &FxHashMap<Address, Name>,
    named_addrs: &FxHashMap<&Name, &Address>,
    out: &mut Env,
    visited: &mut FxHashSet<Address>,
    pending: &mut std::collections::VecDeque<Address>,
    named_done: &mut FxHashSet<Name>,
    assumed: &FxHashSet<Address>,
    mut support: Option<&mut crate::binding_support::BindingSupport>,
  ) -> Result<(), String> {
    loop {
      self.prune_value_pass(
        out,
        visited,
        pending,
        assumed,
        support.as_deref_mut(),
      )?;

      // ── Named pass, streamed: every §5 entry is parsed (boundaries
      // require it — no length sidecar), but only entries whose
      // constant was carried this round materialize into `out`.
      let mut cursor = NamedMetaCursor::open(data, index)?;
      let mut i = 0usize;
      let mut named_refs: Vec<Name> = Vec::new();
      while let Some((_, named)) = cursor.next_entry()? {
        let name = &index.named[i].name;
        i += 1;
        if !out.consts.contains_key(&named.addr) || named_done.contains(name) {
          continue;
        }
        named_done.insert(name.clone());
        self.carry_named_entry(
          out,
          name,
          &named,
          &|na| names.get(na).cloned(),
          &|ba| self.get_blob(ba),
          assumed,
          visited,
          pending,
          &mut named_refs,
        )?;
      }
      Self::enqueue_named_refs(
        named_refs,
        &|nm| named_addrs.get(nm).map(|a| (*a).clone()),
        visited,
        pending,
      );

      if pending.is_empty() {
        return Ok(());
      }
    }
  }

  /// Anonymous-only deserialization: read the header + §1 blobs +
  /// §2 consts + §3 anon_hints, then STOP — the metadata sections
  /// (§4 names / §5 named / §6 comms) are laid out after the hints
  /// precisely so this reader never has to touch them.
  ///
  /// Returns an `Env` with populated `consts` (lazy), `blobs`, and
  /// `anon_hints`, and **empty** `named` / `names` / `comms`. The
  /// merkle-root header is re-verified against the recomputed root
  /// over `consts.keys()`, exactly as in [`Env::get`]. Because the
  /// cursor stops at §3, trailing-buffer checks are impossible here
  /// by design — only the full [`Env::get`] enforces EOF.
  ///
  /// Hints come straight from §3: the writer always emits that
  /// section from the `anon_hints` map (its single home), so there is
  /// no read-time harvest from §Named.
  ///
  /// Used by the anon-mode kernel path so a verifier holding only
  /// content addresses doesn't pay for metadata it will never consult.
  pub fn get_anon(buf: &mut &[u8]) -> Result<Self, String> {
    // Header (same as Env::get)
    let EnvHeader { stored_root, main, assumptions, role_binding, .. } =
      read_env_header(buf, "Env::get_anon")?;

    let mut env = Env::new();
    env.main = main;
    env.role_binding = role_binding;
    env.assumptions = assumptions.into_iter().collect();

    // Section 1: Blobs (kept; hash-verified per entry)
    for (addr, bytes) in read_blob_section(buf, "Env::get_anon")? {
      env.blobs.insert(addr, bytes);
    }

    // Section 2: Consts (kept, lazy)
    let num_consts = get_u64(buf)?;
    // §2 file order (ascending, enforced) — resolves §3 hint indices
    // and doubles as the sorted key set for the merkle recompute.
    let mut consts_order: Vec<Address> =
      Vec::with_capacity(capped_capacity(num_consts, buf));
    for i in 0..num_consts {
      let addr = get_address(buf)?;
      let len = TagN::get(0, buf)?.value as usize;
      if buf.len() < len {
        return Err(format!(
          "Env::get_anon: need {} bytes for constant, have {}",
          len,
          buf.len()
        ));
      }
      let (bytes, rest) = buf.split_at(len);
      *buf = rest;
      if let Some(prev) = consts_order.last()
        && *prev >= addr
      {
        return Err(format!(
          "Env::get_anon: §2 constants not in strictly ascending \
           address order at idx {i}"
        ));
      }
      consts_order.push(addr.clone());
      // Address binding is verified lazily at first materialization
      // (`LazyConstant::get`) instead of one content hash per constant
      // here — constants shipped in a closure but never forced by the
      // typechecker are never hashed, while everything the kernel
      // certifies still gets verified on the way in.
      env.consts.insert(
        addr.clone(),
        crate::lazy::LazyConstant::from_bytes_deferred(bytes.into(), addr),
      );
    }

    // `main` must reference a constant actually present in the file.
    if let Some(m) = &env.main
      && env.consts.get(m).is_none()
    {
      return Err(format!(
        "Env::get_anon: main {} not present in consts",
        m.hex()
      ));
    }

    // Section 3: anon_hints. Hints are performance advice (lazy-delta
    // tiebreak); the kernel's anon-mode correctness model is preserved
    // either way. Without them, every Definition is forced to
    // `Regular(0)` and the kernel can chew through `MAX_WHNF_FUEL` on
    // definitions Lean would have marked `Abbrev`/`Regular(h)`.
    for (addr, hints) in read_hints_section(
      buf,
      consts_order.len(),
      |i| consts_order[i].clone(),
      "Env::get_anon",
    )? {
      env.anon_hints.insert(addr, hints);
    }

    // Sections 4-6 (names / named / comms) are laid out after the
    // hints precisely so this reader can stop here.

    // Verify merkle root over the §2 addresses (ascending — enforced).
    let computed_root =
      merkle_root_canonical(&consts_order).unwrap_or_else(zero_address);
    if computed_root != stored_root {
      return Err(format!(
        "Env::get_anon: merkle root mismatch (stored={}, computed={})",
        stored_root.hex(),
        computed_root.hex(),
      ));
    }

    Ok(env)
  }

  /// Memory-mapped sibling of [`Env::get_anon`]. Opens the `.ixe`
  /// file with `mmap`, parses the header + section layout, and stores
  /// every Section-2 constant as a [`LazyConstant`] window into the
  /// mapping. No heap copy of constant bytes — the OS page cache is
  /// the source of truth, paged in on demand.
  ///
  /// The returned `Env` carries an internal `Arc<Mmap>` (via each
  /// `LazyConstant`'s [`super::lazy::BytesSource::Mmap`] variant), so
  /// the mapping stays alive as long as any consumer holds the env or
  /// any clone of a `LazyConstant` from it.
  ///
  /// Sections are handled the same way as `get_anon`: §1 blobs are
  /// heap-copied and hash-verified (small, eagerly consumed), §3
  /// anon_hints is read into `env.anon_hints`, and the reader stops
  /// there — the metadata sections (§4-§6) are never touched.
  ///
  /// On Linux, the kernel's adaptive readahead handles the linear
  /// scan during section parsing efficiently; subsequent random
  /// access from worker kernel-check threads pages in as needed.
  #[cfg(not(target_arch = "riscv64"))]
  pub fn get_anon_mmap(path: &std::path::Path) -> Result<Self, String> {
    let file = std::fs::File::open(path).map_err(|e| {
      format!("Env::get_anon_mmap: open {}: {e}", path.display())
    })?;
    // Capture the file size at open so we can validate the mapping
    // covers the bytes we believe we're parsing. The kernel will
    // happily map a file with a smaller size than we expect (if
    // the file was truncated between `open` and `mmap`); without
    // this check our cursor-vs-len bounds tests in the section
    // parsers would still catch most mismatches, but anyone reading
    // past the truncation point through a `LazyConstant` window
    // later would SIGBUS with no diagnostic. If `metadata()` fails
    // we proceed without the check — better to attempt the mmap
    // than to fail open on a transient stat error.
    //
    // Caveat: this is a snapshot at-open. If the file is replaced
    // (rather than truncated in-place) while we hold the mmap, our
    // pages remain valid (mmap pins the inode). If it's truncated
    // in-place, subsequent page faults beyond the new EOF SIGBUS;
    // we accept that as a contract violation (don't rewrite the
    // .ixe underneath a running check) and document it.
    let expected_len = file.metadata().ok().map(|m| m.len() as usize);
    // SAFETY: We treat the mapping as read-only and never alias it
    // mutably. Other processes truncating or writing to the inode while
    // it is mapped would invalidate our slices; that is a contract
    // the caller is expected to honor (don't modify the .ixe
    // underfoot). See the `expected_len` check below for the
    // open-time size sanity guard.
    let mmap = unsafe {
      memmap2::Mmap::map(&file).map_err(|e| {
        format!("Env::get_anon_mmap: mmap {}: {e}", path.display())
      })?
    };
    if let Some(expected) = expected_len
      && mmap.len() != expected
    {
      return Err(format!(
        "Env::get_anon_mmap: file size changed under us \
         (stat={expected} bytes, mmap={} bytes); refuse to load",
        mmap.len()
      ));
    }
    let mmap = Arc::new(mmap);

    // `buf` is a moving cursor over `mmap[..]`. We compute byte
    // offsets via `mmap.len() - buf.len()` so we can record per-const
    // (offset, len) windows for `LazyConstant::from_mmap_slice`.
    let mmap_full: &[u8] = &mmap[..];
    let mut buf: &[u8] = mmap_full;

    // Header (same shape as Env::get_anon)
    let EnvHeader { stored_root, main, assumptions, role_binding, .. } =
      read_env_header(&mut buf, "Env::get_anon_mmap")?;

    let mut env = Env::new();
    env.main = main;
    env.role_binding = role_binding;
    env.assumptions = assumptions.into_iter().collect();

    // Section 1: Blobs (heap-copied; small, eagerly consumed;
    // hash-verified per entry)
    for (addr, bytes) in read_blob_section(&mut buf, "Env::get_anon_mmap")? {
      env.blobs.insert(addr, bytes);
    }

    // Section 2: Consts (mmap-backed lazy windows)
    let num_consts = get_u64(&mut buf)?;
    // §2 file order (ascending, enforced) — resolves §3 hint indices
    // and doubles as the sorted key set for the merkle recompute.
    let mut consts_order: Vec<Address> =
      Vec::with_capacity(capped_capacity(num_consts, buf));
    for i in 0..num_consts {
      let addr = get_address(&mut buf)?;
      let len = TagN::get(0, &mut buf)?.value as usize;
      if buf.len() < len {
        return Err(format!(
          "Env::get_anon_mmap: need {} bytes for constant, have {}",
          len,
          buf.len()
        ));
      }
      // `buf` is a suffix of `mmap_full`; the constant's bytes start
      // at the current cursor and span `len` bytes.
      let offset = mmap_full.len() - buf.len();
      let bytes = &mmap_full[offset..offset + len];
      let computed = Address::hash(bytes);
      if computed != addr {
        return Err(format!(
          "Env::get_anon_mmap: const at idx {i} bytes hash to {} but stored under {}",
          computed.hex(),
          addr.hex()
        ));
      }
      if let Some(prev) = consts_order.last()
        && *prev >= addr
      {
        return Err(format!(
          "Env::get_anon_mmap: §2 constants not in strictly ascending \
           address order at idx {i}"
        ));
      }
      consts_order.push(addr.clone());
      env.consts.insert(
        addr,
        crate::lazy::LazyConstant::from_mmap_slice(
          Arc::clone(&mmap),
          offset,
          len,
        ),
      );
      buf = &buf[len..];
    }

    // `main` must reference a constant actually present in the file.
    if let Some(m) = &env.main
      && env.consts.get(m).is_none()
    {
      return Err(format!(
        "Env::get_anon_mmap: main {} not present in consts",
        m.hex()
      ));
    }

    // Section 3: anon_hints — see `get_anon` for the rationale.
    for (addr, hints) in read_hints_section(
      &mut buf,
      consts_order.len(),
      |i| consts_order[i].clone(),
      "Env::get_anon_mmap",
    )? {
      env.anon_hints.insert(addr, hints);
    }

    // Sections 4-6 (names / named / comms) are laid out after the
    // hints precisely so this reader can stop here.

    // Verify merkle root over the §2 addresses (ascending — enforced;
    // same as get_anon).
    let computed_root =
      merkle_root_canonical(&consts_order).unwrap_or_else(zero_address);
    if computed_root != stored_root {
      return Err(format!(
        "Env::get_anon_mmap: merkle root mismatch (stored={}, computed={})",
        stored_root.hex(),
        computed_root.hex(),
      ));
    }

    Ok(env)
  }

  /// Calculate the serialized size of an Env.
  pub fn serialized_size(&self) -> Result<usize, String> {
    let mut buf = Vec::new();
    self.put(&mut buf)?;
    Ok(buf.len())
  }

  /// Calculate serialized size with breakdown by section:
  /// `(header, blobs, consts, anon_hints, names, named, comms)`.
  pub fn serialized_size_breakdown(
    &self,
  ) -> Result<(usize, usize, usize, usize, usize, usize, usize), String> {
    if let Some(binding) = &self.role_binding {
      binding.check_hash()?;
    }
    let mut buf = Vec::new();

    // Header: tag (flag=0xE, value=VERSION) + merkle root (32 bytes,
    // `zero_address()` sentinel for empty const sets) + bundle fields
    // (matches Env::put layout).
    TagN::put(4, Self::FLAG, self.envelope_version(), &mut buf);
    let mut const_addrs: Vec<Address> =
      self.consts.iter().map(|e| e.key().clone()).collect();
    const_addrs.sort_unstable();
    let root = merkle_root_canonical(&const_addrs).unwrap_or_else(zero_address);
    put_address(&root, &mut buf);
    put_opt_addr(&self.main, &mut buf);
    let mut assumption_addrs: Vec<Address> =
      self.assumptions.iter().cloned().collect();
    assumption_addrs.sort_unstable();
    put_u64(assumption_addrs.len() as u64, &mut buf);
    for addr in &assumption_addrs {
      put_address(addr, &mut buf);
    }
    self.put_binding_header(&mut buf);
    let header_size = buf.len();

    // Section 1: Blobs
    put_u64(self.blobs.len() as u64, &mut buf);
    for entry in self.blobs.iter() {
      put_address(entry.key(), &mut buf);
      put_u64(entry.value().len() as u64, &mut buf);
      buf.extend_from_slice(entry.value());
    }
    let blobs_size = buf.len() - header_size;

    // Section 2: Consts (length-prefixed)
    let before_consts = buf.len();
    put_u64(self.consts.len() as u64, &mut buf);
    for entry in self.consts.iter() {
      put_address(entry.key(), &mut buf);
      let bytes = entry.value().raw_bytes();
      TagN::put(0, 0, bytes.len() as u64, &mut buf);
      buf.extend_from_slice(bytes);
    }
    let consts_size = buf.len() - before_consts;

    // Section 3: anon_hints (serialized straight from the map). The
    // address sort is load-bearing: §3 sizes are delta-coded §2 ranks,
    // so an unsorted iteration would change (and corrupt) the deltas.
    let before_hints = buf.len();
    let mut hint_pairs: Vec<(Address, ReducibilityHints)> =
      self.anon_hints.iter().map(|e| (e.key().clone(), *e.value())).collect();
    hint_pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    put_u64(hint_pairs.len() as u64, &mut buf);
    let mut prev: u64 = 0; // rank + 1 of the previous entry
    for (addr, hints) in &hint_pairs {
      let rank = const_addrs.binary_search(addr).map_err(|_| {
        format!(
          "Env::serialized_size_breakdown: anon_hints key {} not present \
           in consts — hints must be keyed by stored constant addresses",
          addr.hex()
        )
      })? as u64;
      put_u64(rank + 1 - prev, &mut buf);
      put_u64(fuse_hint(hints), &mut buf);
      prev = rank + 1;
    }
    let hints_size = buf.len() - before_hints;

    // Section 4: Names (also build name index)
    let before_names = buf.len();
    let sorted_names = topological_sort_names(&self.names);
    let mut name_index: NameIndex = NameIndex::new();
    put_u64(sorted_names.len() as u64, &mut buf);
    for (i, (addr, name)) in sorted_names.iter().enumerate() {
      name_index.insert(addr.clone(), i as u64);
      put_address(addr, &mut buf);
      put_name_component(name, &mut buf);
    }
    let names_size = buf.len() - before_names;

    // Section 5: Named (use indexed serialization). Iteration order is
    // fine for *sizes* only because both §5 indices are absolute — a
    // delta-coded §5 would make per-entry sizes order-dependent.
    let before_named = buf.len();
    put_u64(self.named.len() as u64, &mut buf);
    let mut named_scratch: Vec<u8> = Vec::new();
    for entry in self.named.iter() {
      let name_addr = Address::from_blake3_hash(*entry.key().get_hash());
      let name_idx = name_index.get(&name_addr).copied().ok_or_else(|| {
        format!(
          "Env::serialized_size_breakdown: named key {} not present in \
           the name table",
          name_addr.hex()
        )
      })?;
      put_u64(name_idx, &mut buf);
      put_named_indexed(
        entry.value(),
        &name_index,
        &const_addrs,
        &mut named_scratch,
        &mut buf,
      )?;
    }
    let named_size = buf.len() - before_named;

    // Section 6: Comms
    let before_comms = buf.len();
    put_u64(self.comms.len() as u64, &mut buf);
    for entry in self.comms.iter() {
      put_address(entry.key(), &mut buf);
      entry.value().put(&mut buf);
    }
    let comms_size = buf.len() - before_comms;

    Ok((
      header_size,
      blobs_size,
      consts_size,
      hints_size,
      names_size,
      named_size,
      comms_size,
    ))
  }
}

/// Topologically sort names so parents come before children.
///
/// Collects `(Address, Name)` pairs up front (cheap: Arc clone + 32-byte
/// address clone), parallel-sorts by address for canonical DFS order, then
/// walks each entry via the Arc parent chain in `NameData::Str`/`Num`. The
/// DFS recurses through those Arc pointers — parents are NOT looked up in
/// the DashMap, which is why the result retains `Name` values rather than
/// just addresses (ancestor names may not be stored as explicit DashMap
/// keys).
///
/// We tried a keys-only streaming variant (collect `Vec<Address>` and look
/// up each Name via `DashMap::get` in the DFS loop). It was 22s slower on
/// Mathlib because 4.7M shard-lock acquisitions dominate vs the one-time
/// ~150 MB tuple-clone allocation.
/// §2 per-entry integrity for the full readers and the lazy index: every
/// constant's bytes must hash to the address they're stored under.
/// Parallel on host — this is a pure sweep over ~GBs of blake3 input;
/// serial on the guest target.
#[cfg(not(target_arch = "riscv64"))]
fn verify_const_hashes(
  windows: &[(Address, &[u8])],
  label: &str,
) -> Result<(), String> {
  use rayon::prelude::*;
  windows.par_iter().enumerate().try_for_each(|(i, (addr, bytes))| {
    let computed = Address::hash(bytes);
    if computed != *addr {
      return Err(format!(
        "{label}: const at idx {i} bytes hash to {} but stored under {}",
        computed.hex(),
        addr.hex()
      ));
    }
    Ok(())
  })
}

#[cfg(target_arch = "riscv64")]
fn verify_const_hashes(
  windows: &[(Address, &[u8])],
  label: &str,
) -> Result<(), String> {
  for (i, (addr, bytes)) in windows.iter().enumerate() {
    let computed = Address::hash(bytes);
    if computed != *addr {
      return Err(format!(
        "{label}: const at idx {i} bytes hash to {} but stored under {}",
        computed.hex(),
        addr.hex()
      ));
    }
  }
  Ok(())
}

fn topological_sort_names(
  names: &crate::map::IxonMap<Address, Name>,
) -> Vec<(Address, Name)> {
  #[cfg(not(target_arch = "riscv64"))]
  use rayon::slice::ParallelSliceMut;
  use rustc_hash::FxHashSet;

  let mut result = Vec::with_capacity(names.len() + 1);
  let mut visited: FxHashSet<Address> =
    FxHashSet::with_capacity_and_hasher(names.len() + 1, Default::default());

  // Include anonymous name first so it gets index 0 in the name index.
  // Arena nodes frequently reference it as a binder name.
  let anon_addr = Address::from_blake3_hash(*Name::anon().get_hash());
  result.push((anon_addr.clone(), Name::anon()));
  visited.insert(anon_addr);

  // Clone-collect entries for direct iteration (avoids 4.7M DashMap lookups
  // during DFS). Parallel sort uses rayon over address bytes.
  let mut sorted_entries: Vec<(Address, Name)> =
    names.iter().map(|e| (e.key().clone(), e.value().clone())).collect();
  #[cfg(not(target_arch = "riscv64"))]
  sorted_entries.par_sort_unstable_by(|a, b| a.0.cmp(&b.0));
  #[cfg(target_arch = "riscv64")]
  sorted_entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));

  // Parent-first emission, iteratively: walk each entry's ancestor
  // chain up to the first already-visited component, then emit the
  // collected suffix root-first. The emission order is identical to
  // the recursive DFS this replaces — §4 order is wire bytes. As
  // before, addresses are recomputed from the name hashes (never
  // trusted from the map key).
  let mut chain: Vec<(Address, Name)> = Vec::new();
  for (_, name) in &sorted_entries {
    let mut cur_addr = Address::from_blake3_hash(*name.get_hash());
    let mut cur = name;
    loop {
      if visited.contains(&cur_addr) {
        break;
      }
      chain.push((cur_addr, cur.clone()));
      match cur.as_data() {
        NameData::Anonymous(_) => break,
        NameData::Str(parent, _, _) | NameData::Num(parent, _, _) => {
          cur_addr = Address::from_blake3_hash(*parent.get_hash());
          cur = parent;
        },
      }
    }
    for (a, n) in chain.drain(..).rev() {
      visited.insert(a.clone());
      result.push((a, n));
    }
  }

  result
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::constant::tests::gen_constant;
  use crate::tests::gen_range;
  use quickcheck::{Arbitrary, Gen};
  use quickcheck_macros::quickcheck;

  fn fixture_exprs() -> Vec<(&'static str, Arc<Expr>)> {
    use crate::modes::BinderMode;
    let let_ = |non_dep, mode, val| {
      Expr::let_mode(non_dep, mode, Expr::sort(0), val, Expr::var(0))
    };
    vec![
      (
        "app",
        Expr::app(
          Expr::app(Expr::app(Expr::var(3), Expr::var(2)), Expr::var(1)),
          Expr::var(0),
        ),
      ),
      (
        "lam",
        Expr::lam(
          Expr::sort(0),
          Expr::lam(Expr::sort(0), Expr::lam(Expr::sort(0), Expr::var(0))),
        ),
      ),
      ("all", Expr::all(Expr::sort(0), Expr::all(Expr::sort(0), Expr::var(0)))),
      ("ordinary_let", let_(true, LetMode::default(), Expr::nat(1))),
      (
        "unique_let",
        let_(false, LetMode::Value(BinderMode::Unique), Expr::var(1)),
      ),
      (
        "unique_borrowed_let_nondep",
        let_(true, LetMode::Value(BinderMode::UniqueBorrowed), Expr::var(1)),
      ),
      (
        "once_let_nondep",
        let_(true, LetMode::Value(BinderMode::Once), Expr::var(1)),
      ),
      (
        "erased_let",
        let_(false, LetMode::Value(BinderMode::Erased), Expr::var(1)),
      ),
      ("borrow", let_(false, LetMode::Borrow, Expr::prj(2, 1, Expr::var(1)))),
      ("borrow_nondep", let_(true, LetMode::Borrow, Expr::var(1))),
      ("reference", Expr::reference(0, vec![])),
      ("recursion", Expr::rec(2, vec![0, 1])),
      // The last and first value of every TagN rung, f = 4 (an expression
      // header) and f = 0 (a Ref index); the bytes are derived by hand in
      // the fixture file.
      ("tagn4_rung1_last", Expr::var(7)),
      ("tagn4_rung2_first", Expr::var(8)),
      ("tagn4_rung2_last", Expr::var(1031)),
      ("tagn4_rung3_first", Expr::var(1032)),
      ("tagn4_rung3_last", Expr::var(66567)),
      ("tagn4_rung4_first", Expr::var(66568)),
      ("tagn4_rung4_last", Expr::var(16843783)),
      ("tagn4_rung5_first", Expr::var(16843784)),
      ("tagn4_rung5_last", Expr::var(4311811079)),
      ("tagn4_rung6_first", Expr::var(4311811080)),
      ("tagn4_rung6_last", Expr::var(u64::MAX)),
      ("tagn0_rung1_last", Expr::reference(127, vec![])),
      ("tagn0_rung2_first", Expr::reference(128, vec![])),
      ("tagn0_rung2_last", Expr::reference(16511, vec![])),
      ("tagn0_rung3_first", Expr::reference(16512, vec![])),
      ("tagn0_rung3_last", Expr::reference(82047, vec![])),
      ("tagn0_rung4_first", Expr::reference(82048, vec![])),
      ("tagn0_rung4_last", Expr::reference(16859263, vec![])),
      ("tagn0_rung5_first", Expr::reference(16859264, vec![])),
      ("tagn0_rung5_last", Expr::reference(4311826559, vec![])),
      ("tagn0_rung6_first", Expr::reference(4311826560, vec![])),
      ("tagn0_rung6_last", Expr::reference(u64::MAX, vec![])),
      (
        "app_telescope_8",
        (0..8).rev().fold(Expr::var(8), |f, i| Expr::app(f, Expr::var(i))),
      ),
      ("ref_univs_8", Expr::reference(0, (0..8).collect())),
      ("share_rung3", Expr::share(1032)),
    ]
  }

  /// The fixture's binder and let rows, derived by hand: a `Lam` or `All`
  /// telescope is its count, its domains, then its body; a `Let` header is
  /// TagN(4, 0xA, non_dep + 2 * mode code), one byte below 8 and two from 8
  /// (rung 2: 0xA8, then the value minus 8).
  #[test]
  fn binder_and_let_rows_by_hand() {
    let rows: [(&str, &[u8]); 9] = [
      ("lam", &[0x83, 0x00, 0x00, 0x00, 0x10]),
      ("all", &[0x92, 0x00, 0x00, 0x10]),
      ("ordinary_let", &[0xA1, 0x00, 0x61, 0x10]),
      ("unique_let", &[0xA4, 0x00, 0x11, 0x10]),
      ("unique_borrowed_let_nondep", &[0xA7, 0x00, 0x11, 0x10]),
      ("once_let_nondep", &[0xA8, 0x01, 0x00, 0x11, 0x10]),
      ("erased_let", &[0xA8, 0x04, 0x00, 0x11, 0x10]),
      ("borrow", &[0xA8, 0x06, 0x00, 0x41, 0x02, 0x11, 0x10]),
      ("borrow_nondep", &[0xA8, 0x07, 0x00, 0x11, 0x10]),
    ];
    let cases = fixture_exprs();
    for (name, expected) in rows {
      let (_, expr) = cases.iter().find(|(n, _)| *n == name).unwrap();
      let mut actual = vec![];
      put_expr(expr, &mut actual);
      assert_eq!(actual, expected, "{name}");
    }
  }

  #[test]
  fn independent_golden_expressions() {
    let file = include_str!("../../../Tests/Fixtures/ixon/expressions.txt");
    // Every row of the file is a case here (and in the Lean golden test).
    let rows = file
      .lines()
      .filter(|line| !line.is_empty() && !line.starts_with('#'))
      .count();
    assert_eq!(rows, fixture_exprs().len(), "fixture rows without a case");
    for (name, expr) in fixture_exprs() {
      let line = file
        .lines()
        .find(|line| line.starts_with(&format!("{name} ")))
        .unwrap();
      let hex = line.split_whitespace().nth(1).unwrap();
      let expected: Vec<_> = hex
        .as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
          u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()
        })
        .collect();
      let mut actual = vec![];
      put_expr(&expr, &mut actual);
      assert_eq!(actual, expected, "{name}");
      let mut input = expected.as_slice();
      assert_eq!(get_expr(&mut input).unwrap(), expr, "{name}");
      assert!(input.is_empty(), "{name}: unread bytes");
      for end in 0..expected.len() {
        assert!(
          get_expr(&mut &expected[..end]).is_err(),
          "{name}: accepted truncation at {end}"
        );
      }
    }
  }

  /// A `Lam` or `All` binder is its domain alone; every `Let` header value
  /// below 16 is one `(non_dep, mode)` and every other is refused.
  #[test]
  fn let_headers_and_binders_without_mode_bytes() {
    let lam = Expr::lam(Expr::sort(0), Expr::var(0));
    let all = Expr::all(Expr::sort(0), Expr::var(0));
    for (e, bytes) in [(&lam, [0x81, 0x00, 0x10]), (&all, [0x91, 0x00, 0x10])] {
      let mut out = vec![];
      put_expr(e, &mut out);
      assert_eq!(out, bytes);
      assert_eq!(get_expr(&mut bytes.as_slice()).unwrap(), *e);
    }
    let mut seen = std::collections::HashSet::new();
    for header in 0..64u64 {
      let mut bytes = vec![];
      TagN::put(4, Expr::FLAG_LET, header, &mut bytes);
      bytes.extend_from_slice(&[0x00, 0x11, 0x10]);
      let read = get_expr(&mut bytes.as_slice());
      if header < 16 {
        let e = read.unwrap();
        let Expr::Let(non_dep, mode, ..) = e.as_ref() else { panic!() };
        assert_eq!(LetMode::header(*non_dep, *mode), header);
        assert!(seen.insert((*non_dep, *mode)));
        let mut out = vec![];
        put_expr(&e, &mut out);
        assert_eq!(out, bytes);
      } else {
        let err = read.unwrap_err();
        assert!(err.contains("invalid let header"), "{header}: {err}");
      }
    }
    assert_eq!(seen.len(), 16);
  }

  #[test]
  fn rejects_malformed_exprs() {
    let malformed: &[&[u8]] = &[
      &[0x70],
      &[0x80],
      &[0x90],                         // empty telescopes
      &[0x71, 0x71, 0x10, 0x11, 0x12], // nonmaximal application
      &[0x81, 0x00, 0x81, 0x00, 0x10], // nonmaximal lambda
      &[0x91, 0x00, 0x91, 0x00, 0x10], // nonmaximal forall
      &[0xA8, 0x08, 0x00, 0x10, 0x10], // let header 16
      &[0xAF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], // let header 2^64-1
      &[0x1F, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF], // TagN > u64
      &[0x1F, 0x00, 0x00, 0x00], // truncated nine-byte TagN
      &[0x1D, 0x00, 0x00],       // truncated four-byte TagN
      &[0x18],                   // truncated two-byte TagN
      &[0x20, 0xFF],             // reference index: invalid TagN code (f = 0)
      &[0x84, 0x00, 0x10],       // impossible binder count
      &[0x77, 0x10],             // impossible argument count
    ];
    for bytes in malformed {
      let mut input = *bytes;
      assert!(get_expr(&mut input).is_err(), "accepted {bytes:02x?}");
    }
  }

  /// A canonical definition `fun (x : Sort 0) => x : Sort 0 → Sort 0` with
  /// one binder node per root, and its bytes.
  fn mode_record() -> (Constant, Vec<u8>) {
    let defn = Definition {
      kind: DefKind::Definition,
      safety: DefinitionSafety::Safe,
      asserts: DefAsserts::default(),
      lvls: 0,
      typ: Expr::all(Expr::sort(0), Expr::sort(0)),
      value: Expr::lam(Expr::sort(0), Expr::var(0)),
    };
    let block = |index| BinderBlock {
      shared: false,
      index,
      variant: 0,
      nodes: vec![BinderNode::Never(AllMode::default())],
    };
    let c = Constant::with_tables(
      ConstantInfo::Defn(defn),
      vec![],
      vec![],
      vec![Arc::new(Univ::Zero)],
    )
    .with_binders(vec![block(0), block(1)]);
    let mut bytes = vec![];
    c.put(&mut bytes);
    (c, bytes)
  }

  /// One refused byte string per illegal mode byte class, each refused by
  /// the canonical decoder (and all but the theorem rule by the codec); the
  /// legal neighbours of each are accepted.
  #[test]
  fn canonical_decoder_refuses_every_illegal_mode_byte() {
    use crate::modes::{AllocAssert, BinderMode, ResultMode};
    let (base, bytes) = mode_record();
    // D0, kind/safety, lvls, all, sort, sort, lam, sort, var, sharing, refs,
    // univs (1, zero), 2 blocks, (0 0 0 1 node), (0 1 0 1 node).
    assert_eq!(
      bytes,
      [
        0xD0, 0x01, 0x00, 0x91, 0x00, 0x00, 0x81, 0x00, 0x10, 0x00, 0x00, 0x01,
        0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00
      ]
    );
    assert_eq!(Constant::get_canonical(&bytes).unwrap(), base);
    let node = bytes.len() - 6;
    let refused = |bad: &[u8], what: &str| {
      let err = Constant::get_canonical(bad).unwrap_err();
      assert!(err.contains(what), "{bad:02x?}: {err}");
    };
    let with = |i: usize, b: u8| {
      let mut v = bytes.clone();
      v[i] = b;
      v
    };
    // Section node bytes: input code 7 (any result, any binder tag), tags 5
    // to 7 (any mode bits), and a share byte with mode bits.
    for tag in [0u8, 1, 4] {
      for result in 0..4u8 {
        refused(&with(node, tag | ((7 | (result << 3)) << 3)), "invalid mode");
        for input in 0..7u8 {
          let ok = with(node, tag | ((input | (result << 3)) << 3));
          let c = Constant::get_canonical(&ok).unwrap();
          let m = c.binders[0].nodes[0].mode().unwrap();
          assert_eq!(
            (m.input, m.result),
            (
              BinderMode::of_code(input).unwrap(),
              ResultMode::of_code(result).unwrap()
            )
          );
        }
      }
    }
    for b in 0..=u8::MAX {
      let tag = b & 7;
      if tag >= 5 {
        refused(&with(node, b), "BinderNode::get: invalid");
      }
      if tag == 3 && b != 3 {
        refused(&with(node, b), "BinderNode::get: invalid");
      }
    }
    // A let header of 16 or more: `Sort 0 → Sort 0` with a `let` value.
    let let_record = |header: u64| {
      let mut v = bytes[..6].to_vec();
      TagN::put(4, Expr::FLAG_LET, header, &mut v);
      v.extend_from_slice(&[0x00, 0x00, 0x10]);
      v.extend_from_slice(&[0x00, 0x00, 0x01, 0x00]);
      v.extend_from_slice(&[0x01, 0x00, 0x00, 0x00, 0x01, 0x00]);
      v
    };
    for header in 0..16 {
      Constant::get_canonical(&let_record(header)).unwrap();
    }
    for header in [16, 17, 31, 255, u64::MAX] {
      refused(&let_record(header), "invalid let header");
    }
    // The definition's byte: kind 3 (a low nibble of 12 or more) or safety
    // 3, an allocation code of 3, a code of 8 or more (bit 7), and assertions
    // on a theorem (refused by the canonical rule, read by the codec).
    for low in 0..16u8 {
      for high in 0..16u8 {
        let b = low | (high << 4);
        let v = with(1, b);
        let low_ok = low >> 2 <= 2 && low & 3 <= 2;
        let high_ok = high < 8 && high & 3 != 3;
        let theorem = low >> 2 == 2;
        match Constant::get_canonical(&v) {
          Ok(c) => {
            assert!(low_ok && high_ok && (!theorem || high == 0), "{b:#04x}");
            let ConstantInfo::Defn(d) = &c.info else { panic!() };
            assert_eq!(d.asserts, DefAsserts::of_code(high).unwrap());
          },
          Err(err) => {
            assert!(!low_ok || !high_ok || (theorem && high != 0), "{b:#04x}");
            if !low_ok {
              assert!(err.contains("kind/safety"), "{b:#04x}: {err}");
            } else if !high_ok {
              assert!(err.contains("invalid definition assertions"), "{err}");
            } else {
              assert!(err.contains("a theorem with assertions"), "{err}");
              let mut input = v.as_slice();
              assert!(Constant::get(&mut input).is_ok(), "{b:#04x}");
            }
          },
        }
      }
    }
    refused(&with(1, 0x09 | (3 << 4)), "invalid definition assertions"); // alloc 3
    refused(&with(1, 0x81), "invalid definition assertions"); // bit 7
    refused(&with(1, 0x09 | (1 << 4)), "a theorem with assertions");
    // The same rule for a theorem in a block.
    let member = |kind, asserts| {
      MutConst::Defn(Definition {
        kind,
        safety: DefinitionSafety::Safe,
        asserts,
        lvls: 0,
        typ: Expr::sort(0),
        value: Expr::sort(0),
      })
    };
    let no_rc = DefAsserts {
      alloc: AllocAssert::NoRc,
      bounded_stack: false,
      ..Default::default()
    };
    for (kind, ok) in [(DefKind::Definition, true), (DefKind::Theorem, false)] {
      let block = Constant::with_tables(
        ConstantInfo::Muts(vec![member(kind, no_rc)]),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      );
      let (_, v) = block.commit();
      assert_eq!(Constant::get_canonical(&v).is_ok(), ok, "{kind:?}");
    }
    // Constructors: the first byte at most 3, mode bytes 0 or 1, and the flag
    // set only with a shared field.
    let ctor = |fields, field_modes| Constructor {
      is_unsafe: false,
      lvls: 0,
      cidx: 0,
      params: 0,
      fields,
      field_modes,
      typ: Expr::sort(0),
    };
    let inductive = |c: Constructor| {
      let block = Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Expr::sort(0),
          ctors: vec![c],
        })]),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      );
      block.commit().1
    };
    let listed =
      FieldModes::listed(vec![FieldMode::Inherited, FieldMode::Shared], 2)
        .unwrap();
    let v = inductive(ctor(2, listed.clone()));
    // C1, member tag 1, flags, lvls, params, indices, typ, 1 ctor, then the
    // constructor: flags 2, lvls, cidx, params, fields 2, modes 0 1, typ.
    let ctor_at = 8;
    assert_eq!(&v[ctor_at..ctor_at + 8], [2, 0, 0, 0, 2, 0, 1, 0]);
    let c = Constant::get_canonical(&v).unwrap();
    let ConstantInfo::Muts(ms) = &c.info else { panic!() };
    let MutConst::Indc(i) = &ms[0] else { panic!() };
    assert_eq!(i.ctors[0].field_modes, listed);
    for flags in 0..=u8::MAX {
      let mut bad = v.clone();
      bad[ctor_at] = flags;
      match flags {
        2 | 3 => {
          Constant::get_canonical(&bad).unwrap();
        },
        0 | 1 => assert!(Constant::get_canonical(&bad).is_err()),
        _ => refused(&bad, "invalid constructor flags"),
      }
    }
    for mode in 2..=u8::MAX {
      let mut bad = v.clone();
      bad[ctor_at + 5] = mode;
      refused(&bad, "invalid field mode");
    }
    let mut none_shared = v.clone();
    none_shared[ctor_at + 6] = 0;
    refused(&none_shared, "no shared field");
    // A flag set on a constructor with no field: no byte follows, and
    // nothing is shared.
    let mut empty = inductive(ctor(0, FieldModes::Inherited));
    assert_eq!(&empty[ctor_at..ctor_at + 6], [0, 0, 0, 0, 0, 0]);
    Constant::get_canonical(&empty).unwrap();
    empty[ctor_at] = 2;
    refused(&empty, "no shared field");
    // An unflagged constructor reads no mode byte; a count beyond the bytes
    // left is refused before reading.
    let mut huge = inductive(ctor(2, listed));
    huge[ctor_at + 4] = 0x7F;
    refused(&huge, "count exceeds remaining bytes");
  }

  /// Generated records with modes round-trip, and the canonical decoder
  /// accepts exactly those whose theorems assert nothing and whose section is
  /// canonical.
  #[test]
  fn constants_with_modes_roundtrip_canonically() {
    let mut g = Gen::new(12);
    for _ in 0..500 {
      let c = gen_constant(&mut g);
      let (_, bytes) = c.commit();
      let mut input = bytes.as_slice();
      assert_eq!(Constant::get(&mut input).unwrap(), c);
      assert!(input.is_empty());
      let canonical = c.binders_canonical() && c.modes_canonical();
      assert_eq!(Constant::get_canonical(&bytes).is_ok(), canonical, "{c:?}");
    }
  }

  #[quickcheck]
  fn prop_pack_bools_roundtrip(x: Vec<bool>) -> bool {
    let mut bools = x;
    bools.truncate(8);
    bools == unpack_bools(bools.len(), pack_bools(bools.clone()))
  }

  #[test]
  fn put_file_matches_put() {
    let mut g = Gen::new(24);
    for i in 0..8 {
      let env = gen_env(&mut g);
      let mut buf = Vec::new();
      env.put(&mut buf).unwrap();
      let path = std::env::temp_dir()
        .join(format!("ixon_put_file_test_{}_{i}.ixe", std::process::id()));
      let written = env.put_file(&path).unwrap();
      let from_file = std::fs::read(&path).unwrap();
      std::fs::remove_file(&path).ok();
      assert_eq!(written as usize, from_file.len());
      assert_eq!(buf, from_file, "put and put_file bytes diverge");
    }
  }

  #[test]
  fn demoted_load_matches_structured_load() {
    use crate::metadata::ConstantMetaInfo;
    let mut g = Gen::new(24);
    for _ in 0..8 {
      let env = gen_env(&mut g);
      // Plant one entry whose metadata carries name references — the indexed encoding the lazy windows must
      // resolve through the §4 reverse index; `gen_env`'s default
      // metas exercise only the framing.
      let existing: Vec<Address> =
        env.named.iter().map(|e| e.value().addr.clone()).collect();
      if let Some(sample_addr) = existing.first() {
        let name_addrs: Vec<Address> =
          env.names.iter().map(|e| e.key().clone()).collect();
        let rich_name =
          Name::str(Name::anon(), "lazy_window_probe".to_string());
        env.names.insert(
          Address::from_blake3_hash(*rich_name.get_hash()),
          rich_name.clone(),
        );
        let mut rich = Named::new(
          sample_addr.clone(),
          ConstantMeta::new(ConstantMetaInfo::Muts {
            all: vec![name_addrs],
            aux_layout: None,
          }),
        );
        rich.set_hints(Some(ReducibilityHints::Abbrev));
        env.named.insert(rich_name, rich);
      }

      let mut buf = Vec::new();
      env.put(&mut buf).unwrap();
      let structured = Env::get(&mut buf.as_slice()).unwrap();
      let lazy = Env::get_demoted_named(&mut buf.as_slice()).unwrap();
      assert_eq!(structured.named.len(), lazy.named.len());
      for entry in structured.named.iter() {
        let name = entry.key();
        let s = entry.value();
        let l = lazy
          .named
          .get(name)
          .unwrap_or_else(|| panic!("lazy load dropped {name:?}"));
        assert!(!l.is_meta_structured());
        assert_eq!(s.addr, l.addr);
        assert_eq!(s.hints(), l.hints());
        assert!(!s.has_original() && !l.has_original());
        assert!(s.original().is_none() && l.original().is_none());
        assert_eq!(*s.meta(), *l.meta());
        // The mutating original-slot APIs materialize the window
        // rather than losing data behind it.
        let mut m = l.clone();
        m.set_original(s.addr.clone(), ConstantMeta::default());
        assert!(m.has_original());
        assert_eq!(*m.meta(), *s.meta());
        let mut c = l.clone();
        c.clear_original();
        assert!(!c.has_original());
        assert_eq!(*c.meta(), *s.meta());
      }
      // The strong check: both loads must re-serialize byte-identically
      // (every lazy window re-encodes through decode +
      // `put_named_indexed`). Compared against the structured reload's
      // bytes, not the pre-load `buf`: §4 emits the parent-closure of
      // `env.names`, so a synthetic env whose multi-component names
      // lack registered parents grows `names` on reload and permutes
      // the §4 order — real pipeline envs register every component
      // (whole-env byte roundtrips hold in CI), and the two *loads*
      // must agree regardless.
      let mut buf_s = Vec::new();
      structured.put(&mut buf_s).unwrap();
      let mut buf_l = Vec::new();
      lazy.put(&mut buf_l).unwrap();
      assert_eq!(
        buf_s, buf_l,
        "lazy and structured loads re-serialize differently"
      );
    }
  }

  #[test]
  fn test_pack_bools_specific() {
    assert_eq!(pack_bools([true, false, true]), 0b101);
    assert_eq!(pack_bools([false, false, false, false, true]), 0b10000);
    assert_eq!(unpack_bools(3, 0b101), vec![true, false, true]);
    assert_eq!(
      unpack_bools(5, 0b10000),
      vec![false, false, false, false, true]
    );
  }

  #[test]
  fn test_name_roundtrip() {
    let names = vec![
      Name::anon(),
      Name::str(Name::anon(), "foo".to_string()),
      Name::num(Name::anon(), Nat::from(42u64)),
      Name::str(Name::str(Name::anon(), "a".to_string()), "b".to_string()),
      Name::num(Name::str(Name::anon(), "x".to_string()), Nat::from(123u64)),
    ];

    for name in names {
      let mut buf = Vec::new();
      put_name(&name, &mut buf);
      let recovered = get_name(&mut buf.as_slice()).unwrap();
      assert_eq!(name, recovered, "Name roundtrip failed");
    }
  }

  #[test]
  fn test_env_roundtrip_empty() {
    let env = Env::new();
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let recovered = Env::get(&mut buf.as_slice()).unwrap();
    assert_eq!(env.blobs.len(), recovered.blobs.len());
    assert_eq!(env.consts.len(), recovered.consts.len());
    assert_eq!(env.named.len(), recovered.named.len());
    assert_eq!(env.comms.len(), recovered.comms.len());
  }

  #[test]
  fn test_env_header_version_mismatch() {
    let env = Env::new();
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    // Versions < 8 encode inline in the TagN head byte.
    assert_eq!(buf[0], (Env::FLAG << 4) | (Env::VERSION as u8));
    assert_eq!(buf[0], 0xE4, "the version 4 header is the byte 0xE4");
    // A pre-versioning header (size 0), the previous version (3) and the
    // versions after the role-bound envelope (6, 7) must all be rejected,
    // with an error naming the version, on every reader path through
    // `read_env_header`.
    for wrong in [0u8, 3, 6, 7] {
      let mut bad = buf.clone();
      bad[0] = (Env::FLAG << 4) | wrong;
      for err in [
        Env::get(&mut bad.as_slice()).map(|_| ()).unwrap_err(),
        Env::get_anon(&mut bad.as_slice()).map(|_| ()).unwrap_err(),
        Env::parse_lazy_index(&bad).map(|_| ()).unwrap_err(),
      ] {
        assert!(
          err.contains(&format!("unsupported .ixe envelope version {wrong}")),
          "expected a format-version error, got: {err}"
        );
      }
    }
  }

  // ========== Arbitrary generators for Env ==========

  fn gen_string(g: &mut Gen) -> String {
    let len = gen_range(g, 1..20);
    (0..len)
      .map(|_| {
        let c: u8 = Arbitrary::arbitrary(g);
        let idx = c % 62;
        // ASCII letters/numbers only: a-z (0-25), A-Z (26-51), 0-9 (52-61)
        let ch = if idx < 26 {
          b'a' + idx
        } else if idx < 52 {
          b'A' + (idx - 26)
        } else {
          b'0' + (idx - 52)
        };
        ch as char
      })
      .collect()
  }

  fn gen_name(g: &mut Gen, depth: usize) -> Name {
    if depth == 0 {
      Name::anon()
    } else {
      let parent = gen_name(g, depth - 1);
      let use_str: bool = Arbitrary::arbitrary(g);
      if use_str {
        Name::str(parent, gen_string(g))
      } else {
        let n: u64 = Arbitrary::arbitrary(g);
        Name::num(parent, Nat::from(n))
      }
    }
  }

  fn gen_blob(g: &mut Gen) -> Vec<u8> {
    let len = gen_range(g, 1..100);
    (0..len).map(|_| Arbitrary::arbitrary(g)).collect()
  }

  fn gen_env(g: &mut Gen) -> Env {
    let mut env = Env::new();

    // Generate blobs
    let num_blobs = gen_range(g, 0..10);
    for _ in 0..num_blobs {
      let blob = gen_blob(g);
      env.store_blob(blob);
    }

    // Generate names (with varying depths)
    let num_names = gen_range(g, 1..20);
    let mut names: Vec<Name> = Vec::new();
    for _ in 0..num_names {
      let depth = gen_range(g, 1..5);
      let name = gen_name(g, depth);
      let addr = Address::from_blake3_hash(*name.get_hash());
      env.names.insert(addr, name.clone());
      names.push(name);
    }

    // Generate constants and named entries
    let num_consts = gen_range(g, 0..10);
    let mut const_addrs: Vec<Address> = Vec::new();
    for i in 0..num_consts {
      let constant = gen_constant(g);
      let mut buf = Vec::new();
      constant.put(&mut buf);
      let addr = Address::hash(&buf);
      env.store_const(addr.clone(), constant);
      const_addrs.push(addr.clone());

      // Create a named entry for this constant
      if !names.is_empty() {
        let name = names[i % names.len()].clone();
        let meta = ConstantMeta::default();
        let mut named = Named::new(addr.clone(), meta);
        // Per-name hints ride the §5 entry header — exercise every
        // variant including absent.
        let hint_variant: u8 = Arbitrary::arbitrary(g);
        match hint_variant % 4 {
          0 => {},
          1 => named.set_hints(Some(ReducibilityHints::Opaque)),
          2 => named.set_hints(Some(ReducibilityHints::Abbrev)),
          _ => {
            let h: u32 = Arbitrary::arbitrary(g);
            named.set_hints(Some(ReducibilityHints::Regular(h % 200)));
          },
        }
        env.named.insert(name, named);
      }
    }

    // Generate comms
    let num_comms = gen_range(g, 0..5);
    for _ in 0..num_comms {
      let comm = Comm::arbitrary(g);
      let addr = Address::arbitrary(g);
      env.comms.insert(addr, comm);
    }

    // Bundle fields. `main` must reference a stored const — `Env::put`
    // validates that; `assumptions` are opaque addresses (no content
    // behind them is required), so random ones exercise the encoding.
    if !const_addrs.is_empty() && bool::arbitrary(g) {
      let idx = usize::arbitrary(g) % const_addrs.len();
      env.main = Some(const_addrs[idx].clone());
    }
    let num_assumptions = gen_range(g, 0..5);
    for _ in 0..num_assumptions {
      env.assumptions.insert(Address::arbitrary(g));
    }

    // anon_hints — keyed by stored constant addresses: §3 writes each
    // key as its §2 rank, so out-of-consts keys are a writer error.
    // Regular heights span the fused-hint TagN 1↔2-byte boundary
    // (fused = h + 2 crosses 127 at h = 126).
    if !const_addrs.is_empty() {
      let num_hints = gen_range(g, 0..4);
      for _ in 0..num_hints {
        let variant: u8 = Arbitrary::arbitrary(g);
        let hint = match variant % 3 {
          0 => ReducibilityHints::Opaque,
          1 => ReducibilityHints::Abbrev,
          _ => {
            let h: u32 = Arbitrary::arbitrary(g);
            // Bias half the heights to the TagN 1↔2-byte wire boundary
            // (fused = h + 2 crosses 127 at h = 126); keep the rest
            // full-range for the multi-byte TagN paths.
            ReducibilityHints::Regular(if bool::arbitrary(g) {
              h % 200
            } else {
              h
            })
          },
        };
        let idx = usize::arbitrary(g) % const_addrs.len();
        env.anon_hints.insert(const_addrs[idx].clone(), hint);
      }
    }

    env
  }

  #[derive(Debug, Clone)]
  struct ArbitraryEnv(Env);

  impl Arbitrary for ArbitraryEnv {
    fn arbitrary(g: &mut Gen) -> Self {
      ArbitraryEnv(gen_env(g))
    }
  }

  fn env_roundtrip(env: &Env) -> bool {
    let mut buf = Vec::new();
    if let Err(e) = env.put(&mut buf) {
      eprintln!("Env::put failed: {}", e);
      return false;
    }
    match Env::get(&mut buf.as_slice()) {
      Ok(recovered) => {
        // Check counts match
        if env.blobs.len() != recovered.blobs.len() {
          eprintln!(
            "blobs mismatch: {} vs {}",
            env.blobs.len(),
            recovered.blobs.len()
          );
          return false;
        }
        if env.consts.len() != recovered.consts.len() {
          eprintln!(
            "consts mismatch: {} vs {}",
            env.consts.len(),
            recovered.consts.len()
          );
          return false;
        }
        if env.named.len() != recovered.named.len() {
          eprintln!(
            "named mismatch: {} vs {}",
            env.named.len(),
            recovered.named.len()
          );
          return false;
        }
        if env.comms.len() != recovered.comms.len() {
          eprintln!(
            "comms mismatch: {} vs {}",
            env.comms.len(),
            recovered.comms.len()
          );
          return false;
        }

        // Check blobs content
        for entry in env.blobs.iter() {
          match recovered.blobs.get(entry.key()) {
            Some(v) if v.value() == entry.value() => {},
            _ => {
              eprintln!("blob content mismatch for {:?}", entry.key());
              return false;
            },
          }
        }

        // Check consts content
        for entry in env.consts.iter() {
          match recovered.consts.get(entry.key()) {
            Some(v) if v.value() == entry.value() => {},
            _ => {
              eprintln!("const content mismatch for {:?}", entry.key());
              return false;
            },
          }
        }

        // Check named content (addr + exact per-name hints)
        for entry in env.named.iter() {
          match recovered.named.get(entry.key()) {
            Some(v)
              if v.addr == entry.value().addr
                && v.hints() == entry.value().hints() => {},
            _ => {
              eprintln!("named content mismatch for {:?}", entry.key());
              return false;
            },
          }
        }

        // Check comms content
        for entry in env.comms.iter() {
          match recovered.comms.get(entry.key()) {
            Some(v) if v.value() == entry.value() => {},
            _ => {
              eprintln!("comm content mismatch for {:?}", entry.key());
              return false;
            },
          }
        }

        // Bundle fields + hints (§3 serializes the map verbatim, so
        // plain equality holds after a roundtrip).
        if env.main != recovered.main {
          eprintln!("main mismatch: {:?} vs {:?}", env.main, recovered.main);
          return false;
        }
        if env.assumptions != recovered.assumptions {
          eprintln!(
            "assumptions mismatch: {} vs {} entries",
            env.assumptions.len(),
            recovered.assumptions.len()
          );
          return false;
        }
        let hints_match = env.anon_hints.len() == recovered.anon_hints.len()
          && env.anon_hints.iter().all(|e| {
            recovered.anon_hints.get(e.key()).map(|r| *r) == Some(*e.value())
          });
        if !hints_match {
          eprintln!(
            "anon_hints mismatch: {} vs {} entries",
            env.anon_hints.len(),
            recovered.anon_hints.len()
          );
          return false;
        }

        true
      },
      Err(e) => {
        eprintln!("env_roundtrip error: {}", e);
        false
      },
    }
  }

  #[quickcheck]
  fn prop_env_roundtrip(env: ArbitraryEnv) -> bool {
    env_roundtrip(&env.0)
  }

  #[test]
  fn test_env_roundtrip_with_data() {
    let mut g = Gen::new(20);
    for _ in 0..10 {
      let env = gen_env(&mut g);
      assert!(env_roundtrip(&env), "Env roundtrip failed");
    }
  }

  // ---------- Env merkle root tests ----------

  fn defn_const(refs: Vec<Address>) -> Constant {
    defn_const_discriminator(refs, 0)
  }

  fn defn_const_discriminator(refs: Vec<Address>, lvls: u64) -> Constant {
    use crate::constant::{DefKind, Definition};
    use ix_common::env::DefinitionSafety;
    Constant::with_tables(
      ConstantInfo::Defn(Definition {
        kind: DefKind::Definition,
        safety: DefinitionSafety::Safe,
        asserts: Default::default(),
        lvls,
        typ: Expr::sort(0),
        value: Expr::var(0),
      }),
      Vec::new(),
      refs,
      Vec::new(),
    )
  }

  /// Store `c` at its true content address; returns the address.
  /// Tests that serialize+deserialize through `Env::put`/`Env::get`
  /// must use canonical addresses because the load path verifies
  /// `Address::hash(bytes) == addr` per entry.
  fn store_canonical(env: &Env, c: Constant) -> Address {
    let (addr, _) = c.commit();
    env.store_const(addr.clone(), c);
    addr
  }

  /// Extract the stored merkle root from a serialized env. The TagN
  /// header byte (flag `0xE`, size = format version) is followed by
  /// exactly 32 bytes of root (no opt-tag).
  fn parse_stored_root(buf: &[u8]) -> Vec<u8> {
    let header = (Env::FLAG << 4) | (Env::VERSION as u8);
    assert_eq!(buf[0], header, "env header byte should be {header:#04X}");
    buf[1..33].to_vec()
  }

  #[test]
  fn env_root_empty_env_is_zero_address() {
    use crate::merkle::zero_address;
    let env = Env::new();
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let root = parse_stored_root(&buf);
    assert_eq!(
      root,
      zero_address().as_bytes().to_vec(),
      "empty env root should be zero_address sentinel"
    );
  }

  #[test]
  fn env_root_present_when_consts_nonempty() {
    use crate::merkle::zero_address;
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let root = parse_stored_root(&buf);
    // Non-empty env root must NOT be the zero sentinel.
    assert_ne!(root, zero_address().as_bytes().to_vec());
  }

  #[test]
  fn env_root_invariant_under_insertion_order() {
    let env1 = Env::new();
    let env2 = Env::new();
    let a = Address::hash(b"a");
    let b = Address::hash(b"b");
    let c = Address::hash(b"c");
    env1.store_const(a.clone(), defn_const(vec![]));
    env1.store_const(b.clone(), defn_const(vec![]));
    env1.store_const(c.clone(), defn_const(vec![]));
    env2.store_const(c, defn_const(vec![]));
    env2.store_const(b, defn_const(vec![]));
    env2.store_const(a, defn_const(vec![]));

    let mut buf1 = Vec::new();
    let mut buf2 = Vec::new();
    env1.put(&mut buf1).unwrap();
    env2.put(&mut buf2).unwrap();

    assert_eq!(parse_stored_root(&buf1), parse_stored_root(&buf2));
  }

  #[test]
  fn env_root_changes_with_extra_const() {
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf1 = Vec::new();
    env.put(&mut buf1).unwrap();
    env.store_const(Address::hash(b"b"), defn_const(vec![]));
    let mut buf2 = Vec::new();
    env.put(&mut buf2).unwrap();

    assert_ne!(parse_stored_root(&buf1), parse_stored_root(&buf2));
  }

  #[test]
  fn env_root_mismatch_rejected() {
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    // Tamper with a byte in the root (offset 1..33).
    buf[10] ^= 0xFF;
    let res = Env::get(&mut buf.as_slice());
    assert!(res.is_err(), "tampered root should be rejected");
  }

  /// Byte offset of the first constant's payload within a serialized
  /// env buffer, computed by walking the header + §1 (blobs) + the §2
  /// prefix with the real parsers — so tampering tests track layout
  /// changes instead of hardcoding offsets.
  fn first_const_payload_offset(buf: &[u8]) -> usize {
    let mut cur: &[u8] = buf;
    read_env_header(&mut cur, "test").unwrap();
    read_blob_section(&mut cur, "test").unwrap();
    let n = get_u64(&mut cur).unwrap();
    assert!(n >= 1, "need at least one const to locate");
    let _addr = get_address(&mut cur).unwrap();
    let _len = TagN::get(0, &mut cur).unwrap();
    buf.len() - cur.len()
  }

  /// Byte offset of the first blob's payload (same technique as
  /// [`first_const_payload_offset`]).
  fn first_blob_payload_offset(buf: &[u8]) -> usize {
    let mut cur: &[u8] = buf;
    read_env_header(&mut cur, "test").unwrap();
    let n = get_u64(&mut cur).unwrap();
    assert!(n >= 1, "need at least one blob to locate");
    let _addr = get_address(&mut cur).unwrap();
    let _len = get_u64(&mut cur).unwrap();
    buf.len() - cur.len()
  }

  /// Flip a byte inside the first const's payload bytes (not its
  /// stored address): merkle still validates over `consts.keys()`, so
  /// the per-entry `Address::hash(bytes) == addr` check is what must
  /// reject this corruption. Without that check, `Env::get` would
  /// succeed and the failure would surface much later inside
  /// `LazyConstant::get` with a misleading parse error.
  #[test]
  fn env_const_bytes_tampering_rejected_by_get() {
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    // Flip a byte well inside the const payload.
    let off = first_const_payload_offset(&buf) + 3;
    assert!(off < buf.len(), "expected const bytes at offset {off}");
    buf[off] ^= 0xFF;
    let res = Env::get(&mut buf.as_slice());
    let err = res.expect_err("tampered const bytes should be rejected");
    assert!(
      err.contains("bytes hash to") && err.contains("but stored under"),
      "expected per-entry verify error, got: {err}"
    );
  }

  #[test]
  fn env_const_bytes_tampering_rejected_by_get_anon() {
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let off = first_const_payload_offset(&buf) + 3;
    assert!(off < buf.len());
    buf[off] ^= 0xFF;
    // Address binding is verified lazily: parse succeeds, but the
    // tampered constant is rejected at first materialization (which is
    // what gates anything the kernel certifies).
    let parsed = Env::get_anon(&mut buf.as_slice())
      .expect("get_anon defers per-const verification");
    let entry = parsed.consts.iter().next().expect("one const");
    let err = entry
      .value()
      .get()
      .expect_err("tampered const bytes should be rejected at get()");
    assert!(
      err.contains("bytes hash to") && err.contains("but stored under"),
      "expected deferred verify error, got: {err}"
    );
  }

  #[test]
  fn env_const_bytes_tampering_rejected_by_get_anon_mmap() {
    use std::io::Write;
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let off = first_const_payload_offset(&buf) + 3;
    assert!(off < buf.len());
    buf[off] ^= 0xFF;
    // mmap requires a real file
    let tmp = std::env::temp_dir().join("ix_env_tamper_mmap_test.ixe");
    {
      let mut f = std::fs::File::create(&tmp).unwrap();
      f.write_all(&buf).unwrap();
    }
    let res = Env::get_anon_mmap(&tmp);
    let err = res.expect_err("tampered const bytes should be rejected");
    assert!(
      err.contains("bytes hash to") && err.contains("but stored under"),
      "expected per-entry verify error, got: {err}"
    );
    std::fs::remove_file(&tmp).ok();
  }

  /// The lazy index hands its windows out as the records of their
  /// addresses (Lean's anonymous load), so it verifies them as the full
  /// reader does.
  #[test]
  fn env_const_bytes_tampering_rejected_by_parse_lazy_index() {
    let env = Env::new();
    env.store_const(Address::hash(b"a"), defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    assert!(Env::parse_lazy_index(&buf).is_err(), "the key is not the hash");
    let env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    Env::parse_lazy_index(&buf).expect("authentic windows are accepted");
    let off = first_const_payload_offset(&buf) + 3;
    assert!(off < buf.len());
    buf[off] ^= 0xFF;
    let err = Env::parse_lazy_index(&buf)
      .expect_err("tampered const bytes should be rejected");
    assert!(
      err.contains("parse_lazy_index")
        && err.contains("bytes hash to")
        && err.contains("but stored under"),
      "expected per-entry verify error, got: {err}"
    );
  }

  // ---------------------------------------------------------------------------
  // Env::get_anon — anonymous-only deserialization
  // ---------------------------------------------------------------------------

  #[test]
  fn get_anon_keeps_consts_drops_metadata() {
    use crate::env::Named;
    let env = Env::new();
    // Round-trip tests must use canonical addresses (see store_canonical
    // helper); `Env::get`/`get_anon` reject entries whose bytes don't
    // hash to their stored address.
    let a = store_canonical(&env, defn_const(vec![]));
    let b = store_canonical(&env, defn_const(vec![a.clone()]));
    // Populate metadata sections so we can verify they get dropped.
    // §5 keys names by §4 index, so the component must be stored too.
    let blob_addr = env.store_blob(b"hello world".to_vec());
    let name = Name::str(Name::anon(), "MyConst".to_string());
    env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
    env.register_name(name, Named::with_addr(a.clone()));

    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let loaded = Env::get_anon(&mut buf.as_slice()).unwrap();

    // Anonymous sections preserved
    assert_eq!(loaded.const_count(), 2);
    assert!(loaded.consts.get(&a).is_some());
    assert!(loaded.consts.get(&b).is_some());
    assert_eq!(loaded.get_blob(&blob_addr), Some(b"hello world".to_vec()));

    // Metadata sections empty
    assert_eq!(loaded.named_count(), 0, "named should be empty after get_anon");
    assert_eq!(loaded.name_count(), 0, "names should be empty after get_anon");
    assert_eq!(loaded.comm_count(), 0, "comms should be empty after get_anon");
  }

  #[test]
  fn get_anon_merkle_root_verified() {
    let env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    // Tamper with the root.
    buf[10] ^= 0xFF;
    let res = Env::get_anon(&mut buf.as_slice());
    assert!(res.is_err(), "get_anon must reject tampered root");
  }

  #[test]
  fn get_anon_empty_env_roundtrip() {
    let env = Env::new();
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let loaded = Env::get_anon(&mut buf.as_slice()).unwrap();
    assert_eq!(loaded.const_count(), 0);
    assert_eq!(loaded.named_count(), 0);
  }

  #[test]
  fn get_anon_consts_match_get() {
    // Build an env, serialize, then load via both get and get_anon.
    // The `consts` map should agree (same addresses, same Constant
    // when materialized). Use a discriminator per const so they're
    // content-distinct (otherwise 5 identical Defns would collapse
    // to one entry).
    let env = Env::new();
    for i in 0..5u8 {
      store_canonical(&env, defn_const_discriminator(vec![], u64::from(i)));
    }
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let full = Env::get(&mut buf.as_slice()).unwrap();
    let anon = Env::get_anon(&mut buf.as_slice()).unwrap();
    assert_eq!(full.const_count(), anon.const_count());
    for entry in full.consts.iter() {
      let addr = entry.key();
      let from_full = full.get_const(addr).unwrap();
      let from_anon = anon.get_const(addr).unwrap();
      assert_eq!(*from_full, *from_anon);
    }
  }

  /// Lock in the mmap inode-retention invariant: after `get_anon_mmap`
  /// opens and maps the file, removing the path from the filesystem
  /// MUST NOT invalidate the mapping. On Linux this works because
  /// `unlink` only decrements the directory link count; the inode
  /// stays alive while any open fd or mmap reference exists, and
  /// `MAP_PRIVATE` keeps its pages.
  ///
  /// This is the invariant our SIGBUS analysis relies on. A future
  /// change that, say, switched to `mmap_anonymous` or copied bytes
  /// into a tmpfile would break this — making the test fail loudly
  /// instead of letting workers SIGBUS in production.
  #[test]
  fn get_anon_mmap_survives_file_unlink() {
    let env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    let b = store_canonical(&env, defn_const_discriminator(vec![], 1));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();

    let tmp = std::env::temp_dir().join("ix_get_anon_mmap_unlink_test.ixe");
    {
      use std::io::Write;
      let mut f = std::fs::File::create(&tmp).unwrap();
      f.write_all(&buf).unwrap();
    }

    let mmap_env =
      Env::get_anon_mmap(&tmp).expect("open should succeed before unlink");
    // Materializing once before unlink makes sure we have known-good
    // baseline behavior; the real test is materializing AFTER unlink.
    let pre_a = mmap_env.get_const(&a).expect("pre-unlink fetch of `a`");

    std::fs::remove_file(&tmp).expect("unlink should succeed");

    // After unlink, the mmap'd pages must still be readable. We
    // didn't yet touch `b`'s bytes — if they hadn't been faulted in
    // before, the OS still pages them from the now-unlinked inode
    // because we hold a clone of `Arc<Mmap>` (via the env's
    // `LazyConstant`s).
    let post_a = mmap_env.get_const(&a).expect("post-unlink fetch of `a`");
    let post_b = mmap_env.get_const(&b).expect("post-unlink fetch of `b`");

    assert_eq!(pre_a, post_a, "`a` content should be stable across unlink");
    assert_ne!(post_a, post_b, "discriminators should still differentiate");
  }

  // ---------------------------------------------------------------------------
  // Bundle header fields (main / assumptions) + §1/§3 integrity
  // ---------------------------------------------------------------------------

  #[test]
  fn env_main_and_assumptions_roundtrip_all_readers() {
    let mut env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    store_canonical(&env, defn_const_discriminator(vec![], 1));
    env.main = Some(a.clone());
    env.assumptions.insert(Address::hash(b"assume-1"));
    env.assumptions.insert(Address::hash(b"assume-2"));

    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();

    let full = Env::get(&mut buf.as_slice()).unwrap();
    assert_eq!(full.main, Some(a.clone()));
    assert_eq!(full.assumptions, env.assumptions);

    let anon = Env::get_anon(&mut buf.as_slice()).unwrap();
    assert_eq!(anon.main, Some(a.clone()));
    assert_eq!(anon.assumptions, env.assumptions);

    let index = Env::parse_lazy_index(&buf).unwrap();
    assert_eq!(index.main, Some(a));
    let mut sorted: Vec<Address> = env.assumptions.iter().cloned().collect();
    sorted.sort_unstable();
    assert_eq!(index.assumptions, sorted, "LazyIndex keeps header order");
  }

  #[test]
  fn env_put_rejects_main_not_in_consts() {
    let mut env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    env.main = Some(Address::hash(b"not-a-const"));
    let mut buf = Vec::new();
    let err = env
      .put(&mut buf)
      .expect_err("main outside consts must be rejected at write time");
    assert!(err.contains("main"), "got: {err}");
  }

  /// Flip a byte of the serialized `main` address: the header parses,
  /// but the resulting address is (w.h.p.) not a stored constant, so
  /// the `main ∈ consts` reader check must reject the file. This test
  /// intentionally knows the fixed header prefix (tag byte + 32-byte
  /// root — same knowledge as `parse_stored_root`).
  #[test]
  fn env_get_rejects_tampered_main() {
    let mut env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    env.main = Some(a);
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    assert_eq!(buf[33], 0x01, "main opt-flag should be Some");
    buf[34] ^= 0xFF;
    let err = Env::get(&mut buf.as_slice())
      .expect_err("tampered main must be rejected");
    assert!(err.contains("main"), "got: {err}");
  }

  #[test]
  fn env_get_rejects_unsorted_assumptions() {
    let mut env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    env.assumptions.insert(Address::hash(b"x"));
    env.assumptions.insert(Address::hash(b"y"));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    // Locate the header end with the real parser, then swap the two
    // 32-byte assumption addresses in place (the writer sorts them).
    let header_len = {
      let mut cur: &[u8] = &buf;
      read_env_header(&mut cur, "test").unwrap();
      buf.len() - cur.len()
    };
    let (lo, hi) = (header_len - 64, header_len - 32);
    let first: Vec<u8> = buf[lo..hi].to_vec();
    let second: Vec<u8> = buf[hi..header_len].to_vec();
    buf[lo..hi].copy_from_slice(&second);
    buf[hi..header_len].copy_from_slice(&first);
    let err = Env::get(&mut buf.as_slice())
      .expect_err("descending assumptions must be rejected");
    assert!(err.contains("strictly ascending"), "got: {err}");
  }

  #[test]
  fn env_blob_tampering_rejected_by_all_readers() {
    use std::io::Write;
    let env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    env.store_blob(b"blob payload".to_vec());
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let off = first_blob_payload_offset(&buf) + 2;
    buf[off] ^= 0xFF;

    for (reader, res) in [
      ("get", Env::get(&mut buf.as_slice()).err()),
      ("get_anon", Env::get_anon(&mut buf.as_slice()).err()),
      ("parse_lazy_index", Env::parse_lazy_index(&buf).err()),
    ] {
      let err =
        res.unwrap_or_else(|| panic!("{reader}: tampered blob accepted"));
      assert!(
        err.contains("blob at idx"),
        "{reader}: expected blob verify error, got: {err}"
      );
    }

    let tmp = std::env::temp_dir().join("ix_env_blob_tamper_mmap_test.ixe");
    {
      let mut f = std::fs::File::create(&tmp).unwrap();
      f.write_all(&buf).unwrap();
    }
    let err = Env::get_anon_mmap(&tmp)
      .expect_err("get_anon_mmap: tampered blob accepted");
    assert!(err.contains("blob at idx"), "got: {err}");
    std::fs::remove_file(&tmp).ok();
  }

  #[test]
  fn env_get_rejects_trailing_garbage_but_get_anon_stops_early() {
    let env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    buf.extend_from_slice(&[0xAB, 0xCD, 0xEF]);
    let err = Env::get(&mut buf.as_slice())
      .expect_err("trailing bytes must be rejected by the full reader");
    assert!(err.contains("trailing"), "got: {err}");
    // get_anon stops after §3 and never sees the tail — by design.
    Env::get_anon(&mut buf.as_slice())
      .expect("get_anon early-stops before the garbage");
  }

  /// §3 is the canonical (and only) hint channel, serialized straight
  /// from the `anon_hints` map. The hints section round-trips through
  /// both the anon and full readers, and `register_hint`'s merge is
  /// order-independent on address collisions.
  #[test]
  fn env_hints_roundtrip_and_merge_deterministic() {
    let env = Env::new();
    let const_addr = store_canonical(&env, defn_const(vec![]));
    env.register_hint(const_addr.clone(), ReducibilityHints::Regular(7));

    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let anon = Env::get_anon(&mut buf.as_slice()).unwrap();
    assert_eq!(
      anon.anon_hints.get(&const_addr).map(|r| *r),
      Some(ReducibilityHints::Regular(7))
    );
    let full = Env::get(&mut buf.as_slice()).unwrap();
    assert_eq!(
      full.anon_hints.get(&const_addr).map(|r| *r),
      Some(ReducibilityHints::Regular(7))
    );

    // Alias collision: registration order must not affect the winner.
    let a = Env::new();
    let ca = store_canonical(&a, defn_const(vec![]));
    a.register_hint(ca.clone(), ReducibilityHints::Regular(9));
    a.register_hint(ca.clone(), ReducibilityHints::Abbrev);
    let b = Env::new();
    let cb = store_canonical(&b, defn_const(vec![]));
    b.register_hint(cb.clone(), ReducibilityHints::Abbrev);
    b.register_hint(cb.clone(), ReducibilityHints::Regular(9));
    assert_eq!(
      a.anon_hints.get(&ca).map(|r| *r),
      b.anon_hints.get(&cb).map(|r| *r)
    );
    assert_eq!(
      a.anon_hints.get(&ca).map(|r| *r),
      Some(ReducibilityHints::Abbrev)
    );
  }

  // ---------- Compact index-keyed §3/§5 tests ----------

  #[test]
  fn fused_hint_codec_roundtrip_and_bounds() {
    use ReducibilityHints::*;
    for h in [
      Opaque,
      Abbrev,
      Regular(0),
      Regular(125),
      Regular(126),
      Regular(u32::MAX),
    ] {
      assert_eq!(unfuse_hint(fuse_hint(&h)).unwrap(), h);
    }
    // Wire widths at the TagN 1↔2-byte boundary: fused = h + 2.
    let width = |h: &ReducibilityHints| {
      let mut b = Vec::new();
      put_u64(fuse_hint(h), &mut b);
      b.len()
    };
    assert_eq!(width(&Regular(125)), 1, "fused 127 fits one byte");
    assert_eq!(width(&Regular(126)), 2, "fused 128 needs a two-byte TagN");
    // Heights beyond u32 are malformed.
    assert!(unfuse_hint(u64::from(u32::MAX) + 3).is_err());
    assert!(unfuse_hint(u64::MAX).is_err());
  }

  /// Byte range of §3 (start of its count, end after its last entry),
  /// computed by walking the prefix with the real parsers.
  fn hints_section_bounds(buf: &[u8]) -> (usize, usize) {
    let mut cur: &[u8] = buf;
    read_env_header(&mut cur, "test").unwrap();
    read_blob_section(&mut cur, "test").unwrap();
    let n = get_u64(&mut cur).unwrap();
    for _ in 0..n {
      let _addr = get_address(&mut cur).unwrap();
      let len = TagN::get(0, &mut cur).unwrap().value as usize;
      cur = &cur[len..];
    }
    let start = buf.len() - cur.len();
    let m = get_u64(&mut cur).unwrap();
    for _ in 0..m {
      let _delta = get_u64(&mut cur).unwrap();
      let _fused = get_u64(&mut cur).unwrap();
    }
    (start, buf.len() - cur.len())
  }

  /// Replace §3 with `custom` bytes (count + entries as given).
  fn splice_hints(buf: &[u8], custom: &[u8]) -> Vec<u8> {
    let (s, e) = hints_section_bounds(buf);
    let mut out = buf[..s].to_vec();
    out.extend_from_slice(custom);
    out.extend_from_slice(&buf[e..]);
    out
  }

  /// Assert every reader (full, anon, anon_mmap, lazy index) rejects
  /// `buf` with an error containing all of `substrings`.
  fn assert_all_readers_reject(buf: &[u8], substrings: &[&str]) {
    use std::io::Write;
    let mut errs: Vec<(&str, String)> = vec![
      ("get", Env::get(&mut &buf[..]).expect_err("get accepted")),
      (
        "get_anon",
        Env::get_anon(&mut &buf[..]).expect_err("get_anon accepted"),
      ),
      (
        "parse_lazy_index",
        Env::parse_lazy_index(buf).expect_err("parse_lazy_index accepted"),
      ),
    ];
    let tmp = std::env::temp_dir()
      .join(format!("ix_reject_{}.ixe", Address::hash(buf).hex()));
    {
      let mut f = std::fs::File::create(&tmp).unwrap();
      f.write_all(buf).unwrap();
    }
    errs.push((
      "get_anon_mmap",
      Env::get_anon_mmap(&tmp).expect_err("get_anon_mmap accepted"),
    ));
    std::fs::remove_file(&tmp).ok();
    for (reader, err) in errs {
      for s in substrings {
        assert!(err.contains(s), "{reader}: expected {s:?} in: {err}");
      }
    }
  }

  /// Two consts + two hints — the base fixture for §3 malformation.
  fn two_hint_env_bytes() -> Vec<u8> {
    let env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    let b = store_canonical(&env, defn_const(vec![a.clone()]));
    env.register_hint(a, ReducibilityHints::Regular(7));
    env.register_hint(b, ReducibilityHints::Abbrev);
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    buf
  }

  #[test]
  fn hints_zero_delta_rejected_by_all_readers() {
    let buf = two_hint_env_bytes();
    // count=2; first entry (delta 1 → idx 0), second entry delta 0.
    let mut custom = Vec::new();
    put_u64(2, &mut custom);
    put_u64(1, &mut custom);
    put_u64(fuse_hint(&ReducibilityHints::Regular(7)), &mut custom);
    put_u64(0, &mut custom);
    put_u64(1, &mut custom);
    assert_all_readers_reject(
      &splice_hints(&buf, &custom),
      &["zero index delta", "pre-compact-keys"],
    );
  }

  #[test]
  fn hints_index_out_of_range_rejected_by_all_readers() {
    let buf = two_hint_env_bytes();
    // count=1; delta 3 → idx 2, but only 2 consts.
    let mut custom = Vec::new();
    put_u64(1, &mut custom);
    put_u64(3, &mut custom);
    put_u64(0, &mut custom);
    assert_all_readers_reject(
      &splice_hints(&buf, &custom),
      &["out of range", "pre-compact-keys"],
    );
  }

  #[test]
  fn hints_count_above_const_count_rejected_by_all_readers() {
    let buf = two_hint_env_bytes();
    // count=3 > 2 consts — rejected before any entry is parsed.
    let mut custom = Vec::new();
    put_u64(3, &mut custom);
    for _ in 0..3 {
      put_u64(1, &mut custom);
      put_u64(0, &mut custom);
    }
    assert_all_readers_reject(
      &splice_hints(&buf, &custom),
      &["hint count 3 exceeds const count 2", "pre-compact-keys"],
    );
  }

  #[test]
  fn hints_fused_overflow_rejected_by_all_readers() {
    let buf = two_hint_env_bytes();
    // count=1; valid delta, fused value above the Regular(u32) ceiling.
    let mut custom = Vec::new();
    put_u64(1, &mut custom);
    put_u64(1, &mut custom);
    put_u64(u64::from(u32::MAX) + 3, &mut custom);
    assert_all_readers_reject(
      &splice_hints(&buf, &custom),
      &["exceeds u32::MAX"],
    );
  }

  #[test]
  fn old_format_hints_section_detected() {
    let buf = two_hint_env_bytes();
    // Simulate a pre-compact-keys §3: count=1, then a raw 32-byte
    // address + tag byte + TagN height. The first address byte (0x00)
    // parses as a zero delta, so every reader fails immediately with
    // the recompile hint.
    let mut custom = Vec::new();
    put_u64(1, &mut custom);
    custom.extend_from_slice(&[0u8; 32]);
    custom.push(2);
    TagN::put(0, 0, 5, &mut custom);
    assert_all_readers_reject(
      &splice_hints(&buf, &custom),
      &["pre-compact-keys", "recompile"],
    );
  }

  #[test]
  fn consts_out_of_order_rejected_by_all_readers() {
    // The merkle root is order-independent (canonical over the key
    // set), so a permuted §2 used to slip through — but §3/§5 indices
    // resolve against file order, so readers must reject it.
    let buf = two_hint_env_bytes();
    // Locate the two §2 entries (addr + len tag + payload) and swap them.
    let mut cur: &[u8] = &buf;
    read_env_header(&mut cur, "test").unwrap();
    read_blob_section(&mut cur, "test").unwrap();
    let n = get_u64(&mut cur).unwrap();
    assert_eq!(n, 2);
    let first_start = buf.len() - cur.len();
    let _addr = get_address(&mut cur).unwrap();
    let len = TagN::get(0, &mut cur).unwrap().value as usize;
    cur = &cur[len..];
    let second_start = buf.len() - cur.len();
    let _addr = get_address(&mut cur).unwrap();
    let len = TagN::get(0, &mut cur).unwrap().value as usize;
    cur = &cur[len..];
    let second_end = buf.len() - cur.len();
    let mut swapped = buf[..first_start].to_vec();
    swapped.extend_from_slice(&buf[second_start..second_end]);
    swapped.extend_from_slice(&buf[first_start..second_start]);
    swapped.extend_from_slice(&buf[second_end..]);
    assert_all_readers_reject(&swapped, &["strictly ascending"]);
  }

  #[test]
  fn named_order_is_strict_and_canonical() {
    let env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    for name in [n_test("Left"), n_test("Right")] {
      env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
      env.register_name(name, Named::with_addr(a.clone()));
    }
    let mut bytes = Vec::new();
    env.put(&mut bytes).unwrap();
    let mut encoded = Vec::new();
    Env::get(&mut bytes.as_slice()).unwrap().put(&mut encoded).unwrap();
    assert_eq!(bytes, encoded);
    let index = Env::parse_lazy_index(&bytes).unwrap();
    let mut cursor = NamedMetaCursor::open(&bytes, &index).unwrap();
    let start = bytes.len() - cursor.buf.len();
    cursor.next_entry().unwrap().unwrap();
    let middle = bytes.len() - cursor.buf.len();
    cursor.next_entry().unwrap().unwrap();
    let end = bytes.len() - cursor.buf.len();
    let first = &bytes[start..middle];
    let second = &bytes[middle..end];
    for entry in [first, second] {
      let bad = [&bytes[..start], entry, first, &bytes[end..]].concat();
      assert!(Env::get(&mut bad.as_slice()).is_err());
      assert!(Env::get_demoted_named(&mut bad.as_slice()).is_err());
      assert!(Env::parse_lazy_index(&bad).is_err());
      let mut c = NamedMetaCursor::open(&bad, &index).unwrap();
      c.next_entry().unwrap().unwrap();
      assert!(c.next_entry().is_err());
    }
  }

  /// Every reader that decodes §5 refuses an entry carrying a
  /// `Named.original`, with [`NAMED_ORIGINAL_REFUSED`]; the same env
  /// without it reads back byte-identically. The anon readers stop
  /// before §4 and the lazy index does not decode §5 windows, so they
  /// read the file either way.
  #[test]
  fn named_original_refused_by_every_section5_reader() {
    let build = |original: bool| {
      let env = Env::new();
      let a = store_canonical(&env, defn_const(vec![]));
      let name = n_test("Target");
      env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
      let mut named = Named::with_addr(a.clone());
      if original {
        named.set_original(a, ConstantMeta::default());
      }
      env.register_name(name, named);
      let mut buf = Vec::new();
      env.put(&mut buf).unwrap();
      buf
    };
    let honest = build(false);
    let mut encoded = Vec::new();
    Env::get(&mut honest.as_slice()).unwrap().put(&mut encoded).unwrap();
    assert_eq!(honest, encoded);
    Env::get_demoted_named(&mut honest.as_slice()).unwrap();
    let index = Env::parse_lazy_index(&honest).unwrap();
    NamedMetaCursor::open(&honest, &index).unwrap().next_entry().unwrap();

    let legacy = build(true);
    let refused = |r: Result<(), String>, reader: &str| {
      let err = r.expect_err(reader);
      assert!(err.contains(NAMED_ORIGINAL_REFUSED), "{reader}: {err}");
    };
    refused(Env::get(&mut legacy.as_slice()).map(|_| ()), "get");
    refused(
      Env::get_demoted_named(&mut legacy.as_slice()).map(|_| ()),
      "get_demoted_named",
    );
    // The lazy index frames §5 entries without decoding their windows;
    // the cursor that decodes them refuses.
    let index = Env::parse_lazy_index(&legacy).unwrap();
    let mut cursor = NamedMetaCursor::open(&legacy, &index).unwrap();
    refused(cursor.next_entry().map(|_| ()), "NamedMetaCursor");
    Env::get_anon(&mut legacy.as_slice()).unwrap();
  }

  #[test]
  fn named_indices_out_of_range_rejected() {
    // One named entry whose §5 name_idx / const_idx bytes get bumped
    // out of range (both are single-byte TagN values in this env).
    let env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    let name = n_test("Target");
    env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
    env.register_name(name, Named::with_addr(a));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();

    let index = Env::parse_lazy_index(&buf).unwrap();
    let mut cur: &[u8] = &buf[index.named_section_offset..];
    let count = get_u64(&mut cur).unwrap();
    assert_eq!(count, 1);
    let name_idx_off = buf.len() - cur.len();
    let _name_idx = get_u64(&mut cur).unwrap();
    let const_idx_off = buf.len() - cur.len();

    // name_idx out of range: full + lazy readers reject...
    let mut bad = buf.clone();
    assert_eq!(bad[name_idx_off] & 0x80, 0, "expected a one-byte TagN");
    bad[name_idx_off] = 0x7F;
    let err = Env::get(&mut bad.as_slice()).expect_err("get accepted");
    assert!(err.contains("name index"), "got: {err}");
    assert!(err.contains("pre-compact-keys"), "got: {err}");
    let err =
      Env::parse_lazy_index(&bad).expect_err("parse_lazy_index accepted");
    assert!(err.contains("name index"), "got: {err}");
    // ...and a cursor opened with a valid index over the bad buffer
    // hits the same wall.
    let mut cursor = NamedMetaCursor::open(&bad, &index).unwrap();
    let err = cursor.next_entry().expect_err("cursor accepted");
    assert!(err.contains("name index"), "got: {err}");

    // const_idx out of range.
    let mut bad = buf.clone();
    assert_eq!(bad[const_idx_off] & 0x80, 0, "expected a one-byte TagN");
    bad[const_idx_off] = 0x7F;
    let err = Env::get(&mut bad.as_slice()).expect_err("get accepted");
    assert!(err.contains("constant index"), "got: {err}");
    assert!(err.contains("pre-compact-keys"), "got: {err}");
    let mut cursor = NamedMetaCursor::open(&bad, &index).unwrap();
    let err = cursor.next_entry().expect_err("cursor accepted");
    assert!(err.contains("constant index"), "got: {err}");
  }

  #[test]
  fn writers_reject_hints_for_missing_consts() {
    let env = Env::new();
    store_canonical(&env, defn_const(vec![]));
    env
      .anon_hints
      .insert(Address::hash(b"stray hint key"), ReducibilityHints::Abbrev);
    let mut buf = Vec::new();
    let err = env.put(&mut buf).expect_err("put accepted stray hint");
    assert!(err.contains("not present in consts"), "got: {err}");
    let tmp = std::env::temp_dir().join("ix_stray_hint_put_file_test.ixe");
    let err = env.put_file(&tmp).expect_err("put_file accepted stray hint");
    assert!(err.contains("not present in consts"), "got: {err}");
    std::fs::remove_file(&tmp).ok();
    let err = env
      .serialized_size_breakdown()
      .expect_err("breakdown accepted stray hint");
    assert!(err.contains("not present in consts"), "got: {err}");
  }

  #[test]
  fn writers_reject_named_for_missing_consts() {
    let env = Env::new();
    let name = n_test("Dangling");
    env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
    env.register_name(
      name,
      Named::with_addr(Address::hash(b"not a stored const")),
    );
    let mut buf = Vec::new();
    let err = env.put(&mut buf).expect_err("put accepted dangling named");
    assert!(err.contains("not present in consts"), "got: {err}");
  }

  #[test]
  fn get_anon_hints_match_get_multi_entry() {
    let env = Env::new();
    let mut addrs = Vec::new();
    for i in 0..5 {
      addrs.push(store_canonical(&env, defn_const_discriminator(vec![], i)));
    }
    env.register_hint(addrs[0].clone(), ReducibilityHints::Opaque);
    env.register_hint(addrs[2].clone(), ReducibilityHints::Regular(200));
    env.register_hint(addrs[4].clone(), ReducibilityHints::Abbrev);
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let full = Env::get(&mut buf.as_slice()).unwrap();
    let anon = Env::get_anon(&mut buf.as_slice()).unwrap();
    assert_eq!(full.anon_hints.len(), 3);
    assert_eq!(anon.anon_hints.len(), 3);
    for e in full.anon_hints.iter() {
      assert_eq!(anon.anon_hints.get(e.key()).map(|r| *r), Some(*e.value()));
    }
  }

  fn n_test(s: &str) -> Name {
    Name::str(Name::anon(), s.to_string())
  }

  /// The alias regression:
  /// alpha-identical definitions under different names share one
  /// constant address, so the per-address §3 channel min-merges their
  /// hints — but the per-name §5 channel must preserve each name's
  /// EXACT hint through a roundtrip.
  #[test]
  fn aliased_names_keep_exact_hints() {
    let env = Env::new();
    let shared = store_canonical(&env, defn_const(vec![]));
    for (name, hint) in [
      ("SlowAlias", ReducibilityHints::Regular(9)),
      ("FastAlias", ReducibilityHints::Abbrev),
    ] {
      let name = n_test(name);
      env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
      let mut named = Named::with_addr(shared.clone());
      named.set_hints(Some(hint));
      env.register_name(name, named);
      // The per-address channel merges (order-independently).
      env.register_hint(shared.clone(), hint);
    }

    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();
    let back = Env::get(&mut buf.as_slice()).unwrap();
    assert_eq!(
      back.named.get(&n_test("SlowAlias")).unwrap().hints(),
      Some(ReducibilityHints::Regular(9)),
      "losing alias keeps its exact per-name hint"
    );
    assert_eq!(
      back.named.get(&n_test("FastAlias")).unwrap().hints(),
      Some(ReducibilityHints::Abbrev)
    );
    // §3 holds the merged advisory winner (Abbrev < Regular).
    assert_eq!(
      back.anon_hints.get(&shared).map(|r| *r),
      Some(ReducibilityHints::Abbrev)
    );

    // The lazy index reads §5 headers without parsing metadata bodies —
    // per-name hints must match the full reader.
    let index = Env::parse_lazy_index(&buf).unwrap();
    let lazy = Env::from_lazy_index(&index, &buf).unwrap();
    for name in ["SlowAlias", "FastAlias"] {
      assert_eq!(
        lazy.named.get(&n_test(name)).unwrap().hints(),
        back.named.get(&n_test(name)).unwrap().hints(),
        "lazy/full hint parity for {name}"
      );
    }
  }

  /// §5 entries are length-prefixed; a header length that disagrees
  /// with the parsed size (or overruns the buffer) is rejected.
  #[test]
  fn named_meta_len_mismatch_rejected() {
    let env = Env::new();
    let a = store_canonical(&env, defn_const(vec![]));
    let name = n_test("Target");
    env.store_name(Address::from_blake3_hash(*name.get_hash()), name.clone());
    env.register_name(name, Named::with_addr(a));
    let mut buf = Vec::new();
    env.put(&mut buf).unwrap();

    // Locate the first entry's meta_len byte: after the §5 count,
    // name_idx, const_idx, and fused hint (all one-byte TagNs here).
    let index = Env::parse_lazy_index(&buf).unwrap();
    let mut cur: &[u8] = &buf[index.named_section_offset..];
    let _count = get_u64(&mut cur).unwrap();
    let _name_idx = get_u64(&mut cur).unwrap();
    let _const_idx = get_u64(&mut cur).unwrap();
    let _hint = get_u64(&mut cur).unwrap();
    let len_off = buf.len() - cur.len();
    assert_eq!(buf[len_off] & 0x80, 0, "expected a one-byte TagN meta_len");

    // Shrink the length: parsers consume more than the header says.
    let mut bad = buf.clone();
    bad[len_off] -= 1;
    let err = Env::get(&mut bad.as_slice()).expect_err("get accepted");
    assert!(err.contains("length mismatch"), "got: {err}");

    // Grow the length past the remaining buffer: bounds check fires.
    let mut bad = buf.clone();
    bad[len_off] = 0x7F;
    let err = Env::get(&mut bad.as_slice()).expect_err("get accepted");
    assert!(
      err.contains("length mismatch") || err.contains("needs"),
      "got: {err}"
    );
    let err =
      Env::parse_lazy_index(&bad).expect_err("parse_lazy_index accepted");
    assert!(err.contains("needs"), "got: {err}");
  }
}
