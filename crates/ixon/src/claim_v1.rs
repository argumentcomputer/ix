//! `Ix 0.6.0` claim wire format (`[tag: TagN(4)] [0x00, 0x06] [validator: TagN(0)]`).
//!
//! Mirrors `Ix/Claim.lean` (`ClaimV1`) and `Ix.TagRegistry` (`E3..E7`, `E8 00`,
//! `E8 02`, `E8 05`, `E8 0B`):
//! - Scope header is `[major, minor]` (`IxVersion`, rejecting `0xFF.*`,
//!   unsupported majors including `0x01` and legacy `0x04`, and `0.x` minor
//!   mismatches) followed by `validator` encoded
//!   as `TagN(0)` (rejecting retired/reserved IDs `1, 2, 6, 8, 9` and `>= 18`;
//!   ID `7`, `VALIDATOR_COMPILE_V2`, is accepted only on `VARIANT_COMPILE_CLAIM`).
//! - Every content address inside a `ClaimV1` payload is a 64-byte `B2M16`
//!   [`AddressV1`].
//! - Legacy `v0.5` claims (`0x04 <validator>`) remain readable strictly
//!   read-only via [`read_v05_readonly`] for migration and verification.

use ix_common::address::AddressV1;
use ix_common::version::IxVersion;

use crate::constant::DefKind;
use crate::modes::{DefAsserts, FieldMode};
use crate::proof::{
  Claim, FLAG_CLAIM, VALIDATOR_COMPILE_V1_RESERVED,
  VALIDATOR_COMPILE_V2_RESERVED, VALIDATOR_COMPILE_V3_RESERVED,
  VALIDATOR_ERASED_LEAN, VALIDATOR_ERASED_LEAN_ASSUMED,
  VALIDATOR_ERASED_LEAN_CLASS, VALIDATOR_ERASED_LEAN_MODES_RESERVED,
  VALIDATOR_ERASED_LEAN_RETIRED, VALIDATOR_RESOURCE_RETIRED,
  VALIDATOR_STRUCTURAL, VARIANT_BINDING_CLAIM, VARIANT_CATALOG_CLAIM,
  VARIANT_CHECK_CLAIM, VARIANT_CHECK_ENV_CLAIM, VARIANT_CONTAINS_CLAIM,
  VARIANT_EVAL_CLAIM, VARIANT_RESOURCE_CLAIM_RETIRED, VARIANT_REVEAL_CLAIM,
};
use crate::tag::TagN;
use crate::tag_registry::validate_validator_id;
use ix_common::env::{DefinitionSafety, QuotKind};

/// TagN(4) claim variant for `IxCC` compile claims (`E8 05`).
pub const VARIANT_COMPILE_CLAIM: u64 = 13;
/// TagN(4) claim variant for frontend elaboration claims (`E8 0B`).
pub const VARIANT_ELAB_CLAIM: u64 = 19;
/// Validator ID for `Ix 1.0` `compile` claims (`E8 05`).
pub const VALIDATOR_COMPILE_V2: u8 = 7;

/// Read a legacy `v0.5` claim (`0x04 <validator>`) strictly read-only for
/// migration and archive verification.
pub fn read_v05_readonly(bytes: &[u8]) -> Result<Claim, String> {
  let mut cursor = bytes;
  let claim = Claim::get(&mut cursor)?;
  if !cursor.is_empty() {
    return Err(format!(
      "read_v05_readonly: trailing bytes ({} remaining)",
      cursor.len()
    ));
  }
  Ok(claim)
}

fn put_addr_v1(a: &AddressV1, buf: &mut Vec<u8>) {
  buf.extend_from_slice(a.as_bytes());
}

fn get_addr_v1(buf: &mut &[u8]) -> Result<AddressV1, String> {
  if buf.len() < AddressV1::SIZE {
    return Err(format!(
      "ClaimV1: EOF reading 64-byte AddressV1, have {}",
      buf.len()
    ));
  }
  let (head, rest) = buf.split_at(AddressV1::SIZE);
  *buf = rest;
  AddressV1::from_slice(head).map_err(|e| format!("ClaimV1: invalid AddressV1: {e}"))
}

fn put_opt_addr_v1(opt: &Option<AddressV1>, buf: &mut Vec<u8>) {
  match opt {
    None => buf.push(0x00),
    Some(a) => {
      buf.push(0x01);
      put_addr_v1(a, buf);
    },
  }
}

fn get_opt_addr_v1(buf: &mut &[u8]) -> Result<Option<AddressV1>, String> {
  let tag = get_u8(buf)?;
  match tag {
    0x00 => Ok(None),
    0x01 => Ok(Some(get_addr_v1(buf)?)),
    other => Err(format!("ClaimV1::get_opt_addr_v1: invalid tag {other}")),
  }
}

fn get_u8(buf: &mut &[u8]) -> Result<u8, String> {
  let Some((&b, rest)) = buf.split_first() else {
    return Err("ClaimV1: unexpected EOF".into());
  };
  *buf = rest;
  Ok(b)
}

fn get_bool(buf: &mut &[u8]) -> Result<bool, String> {
  match get_u8(buf)? {
    0 => Ok(false),
    1 => Ok(true),
    v => Err(format!("ClaimV1: invalid bool byte {v}")),
  }
}

fn get_tagn0(buf: &mut &[u8]) -> Result<u64, String> {
  Ok(TagN::get(0, buf)?.value)
}

fn require_mask(mask: u64, width: u32) -> Result<(), String> {
  if width < 64 && mask >= (1u64 << width) {
    return Err(format!(
      "ClaimV1: reveal mask {mask} sets bits beyond {width} fields"
    ));
  }
  Ok(())
}

fn compute_mask(flags: &[bool]) -> u64 {
  let mut mask = 0u64;
  for (i, &f) in flags.iter().enumerate() {
    if f {
      mask |= 1u64 << i;
    }
  }
  mask
}

fn put_def_kind(k: DefKind, buf: &mut Vec<u8>) {
  buf.push(match k {
    DefKind::Definition => 0,
    DefKind::Opaque => 1,
    DefKind::Theorem => 2,
  });
}

fn get_def_kind(buf: &mut &[u8]) -> Result<DefKind, String> {
  match get_u8(buf)? {
    0 => Ok(DefKind::Definition),
    1 => Ok(DefKind::Opaque),
    2 => Ok(DefKind::Theorem),
    v => Err(format!("ClaimV1: invalid DefKind {v}")),
  }
}

fn put_def_safety(s: DefinitionSafety, buf: &mut Vec<u8>) {
  buf.push(match s {
    DefinitionSafety::Unsafe => 0,
    DefinitionSafety::Safe => 1,
    DefinitionSafety::Partial => 2,
  });
}

fn get_def_safety(buf: &mut &[u8]) -> Result<DefinitionSafety, String> {
  match get_u8(buf)? {
    0 => Ok(DefinitionSafety::Unsafe),
    1 => Ok(DefinitionSafety::Safe),
    2 => Ok(DefinitionSafety::Partial),
    v => Err(format!("ClaimV1: invalid DefinitionSafety {v}")),
  }
}

fn put_quot_kind(k: QuotKind, buf: &mut Vec<u8>) {
  buf.push(match k {
    QuotKind::Type => 0,
    QuotKind::Ctor => 1,
    QuotKind::Lift => 2,
    QuotKind::Ind => 3,
  });
}

fn get_quot_kind(buf: &mut &[u8]) -> Result<QuotKind, String> {
  match get_u8(buf)? {
    0 => Ok(QuotKind::Type),
    1 => Ok(QuotKind::Ctor),
    2 => Ok(QuotKind::Lift),
    3 => Ok(QuotKind::Ind),
    v => Err(format!("ClaimV1: invalid QuotKind {v}")),
  }
}

fn put_field_modes(modes: &[FieldMode], buf: &mut Vec<u8>) {
  TagN::put(0, 0, modes.len() as u64, buf);
  for m in modes {
    buf.push(m.to_code());
  }
}

fn get_field_modes(buf: &mut &[u8]) -> Result<Vec<FieldMode>, String> {
  let count = get_tagn0(buf)?;
  if count > buf.len() as u64 {
    return Err("ClaimV1: field_modes count exceeds remaining bytes".into());
  }
  let mut out = Vec::with_capacity(usize::try_from(count).unwrap_or(0));
  for _ in 0..count {
    let b = get_u8(buf)?;
    out.push(
      FieldMode::of_code(b)
        .ok_or_else(|| format!("ClaimV1: invalid FieldMode {b}"))?,
    );
  }
  Ok(out)
}

/// Revealed fields of a constructor in a `ClaimV1::Reveal`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RevealConstructorInfoV1 {
  pub is_unsafe: Option<bool>,
  pub lvls: Option<u64>,
  pub cidx: Option<u64>,
  pub params: Option<u64>,
  pub fields: Option<u64>,
  pub typ: Option<AddressV1>,
  pub field_modes: Option<Vec<FieldMode>>,
}

impl RevealConstructorInfoV1 {
  pub fn put(&self, buf: &mut Vec<u8>) {
    let mask = compute_mask(&[
      self.is_unsafe.is_some(),
      self.lvls.is_some(),
      self.cidx.is_some(),
      self.params.is_some(),
      self.fields.is_some(),
      self.typ.is_some(),
      self.field_modes.is_some(),
    ]);
    TagN::put(0, 0, mask, buf);
    if let Some(b) = self.is_unsafe {
      buf.push(u8::from(b));
    }
    if let Some(n) = self.lvls {
      TagN::put(0, 0, n, buf);
    }
    if let Some(n) = self.cidx {
      TagN::put(0, 0, n, buf);
    }
    if let Some(n) = self.params {
      TagN::put(0, 0, n, buf);
    }
    if let Some(n) = self.fields {
      TagN::put(0, 0, n, buf);
    }
    if let Some(ref a) = self.typ {
      put_addr_v1(a, buf);
    }
    if let Some(ref ms) = self.field_modes {
      put_field_modes(ms, buf);
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let mask = get_tagn0(buf)?;
    require_mask(mask, 7)?;
    Ok(Self {
      is_unsafe: if mask & 1 != 0 { Some(get_bool(buf)?) } else { None },
      lvls: if mask & 2 != 0 { Some(get_tagn0(buf)?) } else { None },
      cidx: if mask & 4 != 0 { Some(get_tagn0(buf)?) } else { None },
      params: if mask & 8 != 0 { Some(get_tagn0(buf)?) } else { None },
      fields: if mask & 16 != 0 { Some(get_tagn0(buf)?) } else { None },
      typ: if mask & 32 != 0 { Some(get_addr_v1(buf)?) } else { None },
      field_modes: if mask & 64 != 0 {
        Some(get_field_modes(buf)?)
      } else {
        None
      },
    })
  }
}

/// Revealed recursor rule in a `ClaimV1::Reveal`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RevealRecursorRuleV1 {
  pub rule_idx: u64,
  pub fields: u64,
  pub rhs: AddressV1,
}

impl RevealRecursorRuleV1 {
  pub fn put(&self, buf: &mut Vec<u8>) {
    TagN::put(0, 0, self.rule_idx, buf);
    TagN::put(0, 0, self.fields, buf);
    put_addr_v1(&self.rhs, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    Ok(Self {
      rule_idx: get_tagn0(buf)?,
      fields: get_tagn0(buf)?,
      rhs: get_addr_v1(buf)?,
    })
  }
}

/// Revealed fields of a `ConstantInfo` behind a `CommV1` commitment.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RevealConstantInfoV1 {
  Defn {
    kind: Option<DefKind>,
    safety: Option<DefinitionSafety>,
    lvls: Option<u64>,
    typ: Option<AddressV1>,
    value: Option<AddressV1>,
    asserts: Option<DefAsserts>,
  },
  Axio {
    is_unsafe: Option<bool>,
    lvls: Option<u64>,
    typ: Option<AddressV1>,
  },
  Quot {
    kind: Option<QuotKind>,
    lvls: Option<u64>,
    typ: Option<AddressV1>,
  },
  CPrj {
    idx: Option<u64>,
    cidx: Option<u64>,
    block: Option<AddressV1>,
  },
  RPrj {
    idx: Option<u64>,
    block: Option<AddressV1>,
  },
  IPrj {
    idx: Option<u64>,
    block: Option<AddressV1>,
  },
  DPrj {
    idx: Option<u64>,
    block: Option<AddressV1>,
  },
}

impl RevealConstantInfoV1 {
  pub fn put(&self, buf: &mut Vec<u8>) {
    match self {
      Self::Defn { kind, safety, lvls, typ, value, asserts } => {
        buf.push(0);
        let mask = compute_mask(&[
          kind.is_some(),
          safety.is_some(),
          lvls.is_some(),
          typ.is_some(),
          value.is_some(),
          asserts.is_some(),
        ]);
        TagN::put(0, 0, mask, buf);
        if let Some(k) = kind {
          put_def_kind(*k, buf);
        }
        if let Some(s) = safety {
          put_def_safety(*s, buf);
        }
        if let Some(n) = lvls {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = typ {
          put_addr_v1(a, buf);
        }
        if let Some(a) = value {
          put_addr_v1(a, buf);
        }
        if let Some(a) = asserts {
          let code = a.to_code();
          buf.push(code);
          if code & 8 != 0 {
            buf.push(a.ext_code());
          }
        }
      },
      Self::Axio { is_unsafe, lvls, typ } => {
        buf.push(2);
        let mask = compute_mask(&[is_unsafe.is_some(), lvls.is_some(), typ.is_some()]);
        TagN::put(0, 0, mask, buf);
        if let Some(b) = is_unsafe {
          buf.push(u8::from(*b));
        }
        if let Some(n) = lvls {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = typ {
          put_addr_v1(a, buf);
        }
      },
      Self::Quot { kind, lvls, typ } => {
        buf.push(3);
        let mask = compute_mask(&[kind.is_some(), lvls.is_some(), typ.is_some()]);
        TagN::put(0, 0, mask, buf);
        if let Some(k) = kind {
          put_quot_kind(*k, buf);
        }
        if let Some(n) = lvls {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = typ {
          put_addr_v1(a, buf);
        }
      },
      Self::CPrj { idx, cidx, block } => {
        buf.push(4);
        let mask = compute_mask(&[idx.is_some(), cidx.is_some(), block.is_some()]);
        TagN::put(0, 0, mask, buf);
        if let Some(n) = idx {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(n) = cidx {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = block {
          put_addr_v1(a, buf);
        }
      },
      Self::RPrj { idx, block } => {
        buf.push(5);
        let mask = compute_mask(&[idx.is_some(), block.is_some()]);
        TagN::put(0, 0, mask, buf);
        if let Some(n) = idx {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = block {
          put_addr_v1(a, buf);
        }
      },
      Self::IPrj { idx, block } => {
        buf.push(6);
        let mask = compute_mask(&[idx.is_some(), block.is_some()]);
        TagN::put(0, 0, mask, buf);
        if let Some(n) = idx {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = block {
          put_addr_v1(a, buf);
        }
      },
      Self::DPrj { idx, block } => {
        buf.push(7);
        let mask = compute_mask(&[idx.is_some(), block.is_some()]);
        TagN::put(0, 0, mask, buf);
        if let Some(n) = idx {
          TagN::put(0, 0, *n, buf);
        }
        if let Some(a) = block {
          put_addr_v1(a, buf);
        }
      },
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let variant = get_u8(buf)?;
    let mask = get_tagn0(buf)?;
    match variant {
      0 => {
        require_mask(mask, 6)?;
        Ok(Self::Defn {
          kind: if mask & 1 != 0 { Some(get_def_kind(buf)?) } else { None },
          safety: if mask & 2 != 0 { Some(get_def_safety(buf)?) } else { None },
          lvls: if mask & 4 != 0 { Some(get_tagn0(buf)?) } else { None },
          typ: if mask & 8 != 0 { Some(get_addr_v1(buf)?) } else { None },
          value: if mask & 16 != 0 { Some(get_addr_v1(buf)?) } else { None },
          asserts: if mask & 32 != 0 {
            let code = get_u8(buf)?;
            let ext = if code & 8 != 0 { get_u8(buf)? } else { 0 };
            Some(
              DefAsserts::of_codes(code, ext)
                .ok_or_else(|| format!("ClaimV1: invalid DefAsserts ({code}, {ext})"))?,
            )
          } else {
            None
          },
        })
      },
      2 => {
        require_mask(mask, 3)?;
        Ok(Self::Axio {
          is_unsafe: if mask & 1 != 0 { Some(get_bool(buf)?) } else { None },
          lvls: if mask & 2 != 0 { Some(get_tagn0(buf)?) } else { None },
          typ: if mask & 4 != 0 { Some(get_addr_v1(buf)?) } else { None },
        })
      },
      3 => {
        require_mask(mask, 3)?;
        Ok(Self::Quot {
          kind: if mask & 1 != 0 { Some(get_quot_kind(buf)?) } else { None },
          lvls: if mask & 2 != 0 { Some(get_tagn0(buf)?) } else { None },
          typ: if mask & 4 != 0 { Some(get_addr_v1(buf)?) } else { None },
        })
      },
      4 => {
        require_mask(mask, 3)?;
        Ok(Self::CPrj {
          idx: if mask & 1 != 0 { Some(get_tagn0(buf)?) } else { None },
          cidx: if mask & 2 != 0 { Some(get_tagn0(buf)?) } else { None },
          block: if mask & 4 != 0 { Some(get_addr_v1(buf)?) } else { None },
        })
      },
      5 => {
        require_mask(mask, 2)?;
        Ok(Self::RPrj {
          idx: if mask & 1 != 0 { Some(get_tagn0(buf)?) } else { None },
          block: if mask & 2 != 0 { Some(get_addr_v1(buf)?) } else { None },
        })
      },
      6 => {
        require_mask(mask, 2)?;
        Ok(Self::IPrj {
          idx: if mask & 1 != 0 { Some(get_tagn0(buf)?) } else { None },
          block: if mask & 2 != 0 { Some(get_addr_v1(buf)?) } else { None },
        })
      },
      7 => {
        require_mask(mask, 2)?;
        Ok(Self::DPrj {
          idx: if mask & 1 != 0 { Some(get_tagn0(buf)?) } else { None },
          block: if mask & 2 != 0 { Some(get_addr_v1(buf)?) } else { None },
        })
      },
      v => Err(format!("ClaimV1::RevealConstantInfoV1: unsupported variant {v}")),
    }
  }
}

/// Typing-claim context using 64-byte `B2M16` addresses.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClaimContextV1 {
  pub spec: AddressV1,
  pub binding: AddressV1,
  pub axioms: Option<AddressV1>,
  pub binding_assumed: bool,
  pub literal_class: bool,
}

impl ClaimContextV1 {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_addr_v1(&self.spec, buf);
    put_addr_v1(&self.binding, buf);
    put_opt_addr_v1(&self.axioms, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    Ok(Self {
      spec: get_addr_v1(buf)?,
      binding: get_addr_v1(buf)?,
      axioms: get_opt_addr_v1(buf)?,
      binding_assumed: false,
      literal_class: false,
    })
  }
}

/// Memory-management policy for `CompileClaimV1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompilePolicyV1 {
  Immortal = 0,
  ZeroRc = 1,
  PlainRc = 2,
}

impl CompilePolicyV1 {
  pub fn from_u8(v: u8) -> Result<Self, String> {
    match v {
      0 => Ok(Self::Immortal),
      1 => Ok(Self::ZeroRc),
      2 => Ok(Self::PlainRc),
      _ => Err(format!("CompilePolicyV1: invalid byte {v}")),
    }
  }
}

/// `Ix 1.0` certified compilation claim (`E8 05`) over 64-byte `B2M16` addresses.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CompileClaimV1 {
  pub env: AddressV1,
  pub role_table: Option<AddressV1>,
  pub target: AddressV1,
  pub policy: CompilePolicyV1,
  pub abi_arity: u64,
  pub elf_hash: AddressV1,
}

impl CompileClaimV1 {
  pub fn put(&self, buf: &mut Vec<u8>) {
    put_addr_v1(&self.env, buf);
    put_opt_addr_v1(&self.role_table, buf);
    put_addr_v1(&self.target, buf);
    buf.push(self.policy as u8);
    TagN::put(0, 0, self.abi_arity, buf);
    put_addr_v1(&self.elf_hash, buf);
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    Ok(Self {
      env: get_addr_v1(buf)?,
      role_table: get_opt_addr_v1(buf)?,
      target: get_addr_v1(buf)?,
      policy: CompilePolicyV1::from_u8(get_u8(buf)?)?,
      abi_arity: get_tagn0(buf)?,
      elf_hash: get_addr_v1(buf)?,
    })
  }
}

/// Output commitment kind for [`ElabClaimV1`] (`0..3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ElabOutputKindV1 {
  ParseOnly = 0,
  AlphaEnv = 1,
  IxonEnv = 2,
  SingleConst = 3,
}

impl ElabOutputKindV1 {
  pub fn from_u8(v: u8) -> Result<Self, String> {
    match v {
      0 => Ok(Self::ParseOnly),
      1 => Ok(Self::AlphaEnv),
      2 => Ok(Self::IxonEnv),
      3 => Ok(Self::SingleConst),
      _ => Err(format!("ElabClaimV1: invalid output kind {v}")),
    }
  }
}

/// `Ix 0.6.0` unified frontend elaboration claim (`E8 0B | 00 06 03`) over
/// 64-byte `B2M16` [`AddressV1`] digests.
///
/// Base wire size is `135 B` (`2 + 3 + 1 + 1 + 64 + 64`), plus `64 B` per
/// present optional address (`imports`, `syntax`, `exports`). Bits `0xF0`
/// (including retired `FLAG_FULL_COMPILER = 0x10`) are rejected fail-closed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ElabClaimV1 {
  pub kind: ElabOutputKindV1,
  pub seed_prelude: bool,
  pub source_addr: AddressV1,
  pub output_addr: AddressV1,
  pub imports_addr: Option<AddressV1>,
  pub syntax_addr: Option<AddressV1>,
  pub exports_addr: Option<AddressV1>,
}

impl ElabClaimV1 {
  pub const FLAG_SEED_PRELUDE: u8 = 0x01;
  pub const FLAG_HAS_IMPORTS: u8 = 0x02;
  pub const FLAG_HAS_SYNTAX: u8 = 0x04;
  pub const FLAG_HAS_EXPORTS: u8 = 0x08;
  pub const FLAG_RESERVED_MASK: u8 = 0xF0;
  pub const BASE_WIRE_SIZE: usize = 135;

  pub fn flags_byte(&self) -> u8 {
    (if self.seed_prelude { Self::FLAG_SEED_PRELUDE } else { 0 })
      | (if self.imports_addr.is_some() { Self::FLAG_HAS_IMPORTS } else { 0 })
      | (if self.syntax_addr.is_some() { Self::FLAG_HAS_SYNTAX } else { 0 })
      | (if self.exports_addr.is_some() { Self::FLAG_HAS_EXPORTS } else { 0 })
  }

  pub fn put(&self, buf: &mut Vec<u8>) {
    buf.push(self.kind as u8);
    buf.push(self.flags_byte());
    put_addr_v1(&self.source_addr, buf);
    put_addr_v1(&self.output_addr, buf);
    if let Some(ref a) = self.imports_addr {
      put_addr_v1(a, buf);
    }
    if let Some(ref a) = self.syntax_addr {
      put_addr_v1(a, buf);
    }
    if let Some(ref a) = self.exports_addr {
      put_addr_v1(a, buf);
    }
  }

  pub fn get(buf: &mut &[u8]) -> Result<Self, String> {
    let kind = ElabOutputKindV1::from_u8(get_u8(buf)?)?;
    let flags = get_u8(buf)?;
    if (flags & Self::FLAG_RESERVED_MASK) != 0 {
      return Err(format!(
        "ElabClaimV1: reserved/retired flag bits set in {flags:#x} (flags & 0xF0 must be 0)"
      ));
    }
    let source_addr = get_addr_v1(buf)?;
    let output_addr = get_addr_v1(buf)?;
    let imports_addr = if (flags & Self::FLAG_HAS_IMPORTS) != 0 {
      Some(get_addr_v1(buf)?)
    } else {
      None
    };
    let syntax_addr = if (flags & Self::FLAG_HAS_SYNTAX) != 0 {
      Some(get_addr_v1(buf)?)
    } else {
      None
    };
    let exports_addr = if (flags & Self::FLAG_HAS_EXPORTS) != 0 {
      Some(get_addr_v1(buf)?)
    } else {
      None
    };
    Ok(Self {
      kind,
      seed_prelude: (flags & Self::FLAG_SEED_PRELUDE) != 0,
      source_addr,
      output_addr,
      imports_addr,
      syntax_addr,
      exports_addr,
    })
  }
}

/// `Ix 0.6.0` claim with wire scope `[tag] [0x00, 0x06] [validator: TagN(0)]`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ClaimV1 {
  Eval {
    ctx: ClaimContextV1,
    input: AddressV1,
    output: AddressV1,
    assumptions: Option<AddressV1>,
  },
  Check {
    ctx: ClaimContextV1,
    const_addr: AddressV1,
    assumptions: Option<AddressV1>,
  },
  CheckEnv {
    ctx: ClaimContextV1,
    root: AddressV1,
    assumptions: Option<AddressV1>,
  },
  Reveal {
    comm: AddressV1,
    info: RevealConstantInfoV1,
    binders: Option<AddressV1>,
  },
  Contains {
    tree: AddressV1,
    const_addr: AddressV1,
  },
  Catalog {
    members: AddressV1,
  },
  Binding {
    spec: AddressV1,
    binding: AddressV1,
  },
  Compile(CompileClaimV1),
  Elab(ElabClaimV1),
}

fn validator_for_variant_v1(variant: u64) -> u8 {
  match variant {
    VARIANT_REVEAL_CLAIM | VARIANT_CONTAINS_CLAIM => VALIDATOR_STRUCTURAL,
    VARIANT_COMPILE_CLAIM => VALIDATOR_COMPILE_V2,
    _ => VALIDATOR_ERASED_LEAN,
  }
}

fn variant_may_assume_v1(variant: u64) -> bool {
  variant == VARIANT_CHECK_CLAIM || variant == VARIANT_CHECK_ENV_CLAIM
}

/// Write the `Ix 1.0` claim scope: `[major, minor] [validator: TagN(0)]`.
pub fn put_scope_v1(ver: IxVersion, validator: u8, buf: &mut Vec<u8>) {
  buf.extend_from_slice(&ver.to_bytes());
  TagN::put(0, 0, u64::from(validator), buf);
}

/// Read and strictly validate the `Ix 0.6.0` claim scope:
/// `[major, minor] [validator: TagN(0)]`. Rejects `0xFF.*` dev versions,
/// unsupported majors (including `0x01` and legacy `0x04`), `0.x` minor
/// mismatches, retired/reserved validators,
/// and validators invalid for `variant`.
pub fn get_scope_v1(
  variant: u64,
  buf: &mut &[u8],
  max_minor: Option<u8>,
) -> Result<(IxVersion, u8), String> {
  let ver = IxVersion::read_at(buf, 0).map_err(|e| format!("ClaimV1: {e}"))?;
  let ver = match max_minor {
    Some(m) => ver.validate_supported(m),
    None => ver.validate_production(),
  }
  .map_err(|e| format!("ClaimV1: {e}"))?;
  *buf = &buf[IxVersion::WIRE_SIZE..];

  let found_u64 = get_tagn0(buf)?;
  let found = u8::try_from(found_u64)
    .map_err(|e| format!("ClaimV1: validator {found_u64} out of u8 range: {e}"))?;
  let expected = validator_for_variant_v1(variant);
  if found == VALIDATOR_COMPILE_V2 && variant == VARIANT_COMPILE_CLAIM {
    return Ok((ver, found));
  }
  if found == VALIDATOR_ERASED_LEAN_RETIRED {
    return Err("ClaimV1: validator erased-lean-v1 is retired".into());
  }
  if found == VALIDATOR_RESOURCE_RETIRED {
    return Err("ClaimV1: validator resource-v1 is retired".into());
  }
  if matches!(
    found,
    VALIDATOR_COMPILE_V1_RESERVED
      | VALIDATOR_COMPILE_V2_RESERVED
      | VALIDATOR_ERASED_LEAN_MODES_RESERVED
      | VALIDATOR_COMPILE_V3_RESERVED
  ) {
    return Err(format!("ClaimV1: validator {found} is reserved, not read"));
  }
  validate_validator_id(found).map_err(|e| format!("ClaimV1: {e}"))?;
  if found == expected
    || (found == VALIDATOR_ERASED_LEAN_ASSUMED && variant_may_assume_v1(variant))
    || (found == VALIDATOR_ERASED_LEAN_CLASS
      && variant == VARIANT_CHECK_ENV_CLAIM)
  {
    return Ok((ver, found));
  }
  Err(format!("ClaimV1: wrong validator {found} for claim variant {variant}"))
}

impl ClaimV1 {
  pub fn variant(&self) -> u64 {
    match self {
      Self::Eval { .. } => VARIANT_EVAL_CLAIM,
      Self::Check { .. } => VARIANT_CHECK_CLAIM,
      Self::CheckEnv { .. } => VARIANT_CHECK_ENV_CLAIM,
      Self::Reveal { .. } => VARIANT_REVEAL_CLAIM,
      Self::Contains { .. } => VARIANT_CONTAINS_CLAIM,
      Self::Catalog { .. } => VARIANT_CATALOG_CLAIM,
      Self::Binding { .. } => VARIANT_BINDING_CLAIM,
      Self::Compile(_) => VARIANT_COMPILE_CLAIM,
      Self::Elab(_) => VARIANT_ELAB_CLAIM,
    }
  }

  pub fn validator(&self) -> u8 {
    match self {
      Self::CheckEnv { ctx, .. } => {
        if ctx.literal_class {
          VALIDATOR_ERASED_LEAN_CLASS
        } else if ctx.binding_assumed {
          VALIDATOR_ERASED_LEAN_ASSUMED
        } else {
          VALIDATOR_ERASED_LEAN
        }
      },
      Self::Check { ctx, .. } => {
        if ctx.binding_assumed {
          VALIDATOR_ERASED_LEAN_ASSUMED
        } else {
          VALIDATOR_ERASED_LEAN
        }
      },
      other => validator_for_variant_v1(other.variant()),
    }
  }

  /// Serialize with an explicit `IxVersion` (default callers use [`Self::put_v1`]).
  pub fn put_with_version(&self, ver: IxVersion, buf: &mut Vec<u8>) {
    TagN::put(4, FLAG_CLAIM, self.variant(), buf);
    put_scope_v1(ver, self.validator(), buf);
    match self {
      Self::Eval { ctx, input, output, assumptions } => {
        ctx.put(buf);
        put_addr_v1(input, buf);
        put_addr_v1(output, buf);
        put_opt_addr_v1(assumptions, buf);
      },
      Self::Check { ctx, const_addr, assumptions } => {
        ctx.put(buf);
        put_addr_v1(const_addr, buf);
        put_opt_addr_v1(assumptions, buf);
      },
      Self::CheckEnv { ctx, root, assumptions } => {
        ctx.put(buf);
        put_addr_v1(root, buf);
        put_opt_addr_v1(assumptions, buf);
      },
      Self::Reveal { comm, info, binders } => {
        put_addr_v1(comm, buf);
        info.put(buf);
        put_opt_addr_v1(binders, buf);
      },
      Self::Contains { tree, const_addr } => {
        put_addr_v1(tree, buf);
        put_addr_v1(const_addr, buf);
      },
      Self::Catalog { members } => {
        put_addr_v1(members, buf);
      },
      Self::Binding { spec, binding } => {
        put_addr_v1(spec, buf);
        put_addr_v1(binding, buf);
      },
      Self::Compile(cc) => cc.put(buf),
      Self::Elab(ec) => ec.put(buf),
    }
  }

  /// Serialize as canonical `Ix 0.6.0` (`[tag][0x00, 0x06][validator: TagN(0)][payload]`).
  pub fn put_v1(&self, buf: &mut Vec<u8>) {
    self.put_with_version(IxVersion::CURRENT, buf);
  }

  /// Encode to an owned canonical `Ix 1.0` byte vector.
  pub fn to_bytes_v1(&self) -> Vec<u8> {
    let mut buf = Vec::new();
    self.put_v1(&mut buf);
    buf
  }

  /// Decode from a cursor with optional `max_minor` cap.
  pub fn get_v1(
    buf: &mut &[u8],
    max_minor: Option<u8>,
  ) -> Result<Self, String> {
    let tag = TagN::get(4, buf)?;
    if tag.flag != FLAG_CLAIM {
      return Err(format!("ClaimV1::get_v1: expected flag 0xE, got {}", tag.flag));
    }
    if tag.value == VARIANT_RESOURCE_CLAIM_RETIRED {
      return Err(format!("ClaimV1: variant {} (resource claim) is retired", tag.value));
    }
    let (_, validator) = get_scope_v1(tag.value, buf, max_minor)?;
    let assumed = validator == VALIDATOR_ERASED_LEAN_ASSUMED;
    match tag.value {
      VARIANT_EVAL_CLAIM => Ok(Self::Eval {
        ctx: ClaimContextV1::get(buf)?,
        input: get_addr_v1(buf)?,
        output: get_addr_v1(buf)?,
        assumptions: get_opt_addr_v1(buf)?,
      }),
      VARIANT_CHECK_CLAIM => {
        let mut ctx = ClaimContextV1::get(buf)?;
        ctx.binding_assumed = assumed;
        Ok(Self::Check {
          ctx,
          const_addr: get_addr_v1(buf)?,
          assumptions: get_opt_addr_v1(buf)?,
        })
      },
      VARIANT_CHECK_ENV_CLAIM => {
        let mut ctx = ClaimContextV1::get(buf)?;
        ctx.binding_assumed = assumed;
        ctx.literal_class = validator == VALIDATOR_ERASED_LEAN_CLASS;
        Ok(Self::CheckEnv {
          ctx,
          root: get_addr_v1(buf)?,
          assumptions: get_opt_addr_v1(buf)?,
        })
      },
      VARIANT_REVEAL_CLAIM => Ok(Self::Reveal {
        comm: get_addr_v1(buf)?,
        info: RevealConstantInfoV1::get(buf)?,
        binders: get_opt_addr_v1(buf)?,
      }),
      VARIANT_CONTAINS_CLAIM => Ok(Self::Contains {
        tree: get_addr_v1(buf)?,
        const_addr: get_addr_v1(buf)?,
      }),
      VARIANT_CATALOG_CLAIM => Ok(Self::Catalog { members: get_addr_v1(buf)? }),
      VARIANT_BINDING_CLAIM => Ok(Self::Binding {
        spec: get_addr_v1(buf)?,
        binding: get_addr_v1(buf)?,
      }),
      VARIANT_COMPILE_CLAIM => Ok(Self::Compile(CompileClaimV1::get(buf)?)),
      VARIANT_ELAB_CLAIM => Ok(Self::Elab(ElabClaimV1::get(buf)?)),
      v => Err(format!("ClaimV1::get_v1: invalid claim variant {v}")),
    }
  }

  /// Strictly decode an entire byte slice, rejecting any trailing bytes.
  pub fn from_bytes_v1(
    bytes: &[u8],
    max_minor: Option<u8>,
  ) -> Result<Self, String> {
    let mut cursor = bytes;
    let claim = Self::get_v1(&mut cursor, max_minor)?;
    if !cursor.is_empty() {
      return Err(format!(
        "ClaimV1::from_bytes_v1: trailing bytes ({} remaining)",
        cursor.len()
      ));
    }
    Ok(claim)
  }

  /// Compute the 64-byte `B2M16` commitment digest of this `Ix 1.0` claim.
  #[inline]
  pub fn commit(&self) -> AddressV1 {
    AddressV1::hash(&self.to_bytes_v1())
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use ix_common::address::Address;

  fn a1(tag: &[u8]) -> AddressV1 {
    AddressV1::hash(tag)
  }

  fn ctx(binding_assumed: bool, literal_class: bool) -> ClaimContextV1 {
    ClaimContextV1 {
      spec: a1(b"spec"),
      binding: a1(b"binding"),
      axioms: Some(a1(b"axioms")),
      binding_assumed,
      literal_class,
    }
  }

  #[test]
  fn all_variants_roundtrip_and_scope_wire_bytes() {
    let cases = vec![
      ClaimV1::Eval {
        ctx: ctx(false, false),
        input: a1(b"in"),
        output: a1(b"out"),
        assumptions: None,
      },
      ClaimV1::Check {
        ctx: ctx(true, false),
        const_addr: a1(b"c"),
        assumptions: Some(a1(b"asm")),
      },
      ClaimV1::CheckEnv {
        ctx: ctx(false, true),
        root: a1(b"root"),
        assumptions: None,
      },
      ClaimV1::Reveal {
        comm: a1(b"comm"),
        info: RevealConstantInfoV1::Defn {
          kind: Some(DefKind::Definition),
          safety: Some(DefinitionSafety::Safe),
          lvls: Some(2),
          typ: Some(a1(b"ty")),
          value: None,
          asserts: None,
        },
        binders: Some(a1(b"binders")),
      },
      ClaimV1::Contains {
        tree: a1(b"tree"),
        const_addr: a1(b"leaf"),
      },
      ClaimV1::Catalog { members: a1(b"members") },
      ClaimV1::Binding {
        spec: a1(b"spec"),
        binding: a1(b"binding"),
      },
      ClaimV1::Compile(CompileClaimV1 {
        env: a1(b"env"),
        role_table: Some(a1(b"rt")),
        target: a1(b"target"),
        policy: CompilePolicyV1::ZeroRc,
        abi_arity: 3,
        elf_hash: a1(b"elf"),
      }),
      ClaimV1::Elab(ElabClaimV1 {
        kind: ElabOutputKindV1::IxonEnv,
        seed_prelude: true,
        source_addr: a1(b"elab-src"),
        output_addr: a1(b"elab-out"),
        imports_addr: Some(a1(b"elab-imp")),
        syntax_addr: Some(a1(b"elab-stx")),
        exports_addr: Some(a1(b"elab-exp")),
      }),
    ];

    for c in &cases {
      let bytes = c.to_bytes_v1();
      let decoded = ClaimV1::from_bytes_v1(&bytes, Some(IxVersion::MINOR_CURRENT)).unwrap();
      assert_eq!(&decoded, c);
      // Verify exact `[tag][0x00, 0x06][validator: TagN(0)]` header.
      let mut cur = bytes.as_slice();
      let tag = TagN::get(4, &mut cur).unwrap();
      assert_eq!(tag.flag, 0xE);
      assert_eq!(&cur[..2], &[0x00, 0x06]);
      assert_eq!(cur[2], c.validator());
      // Trailing byte rejected.
      let mut ext = bytes.clone();
      ext.push(0x00);
      assert!(ClaimV1::from_bytes_v1(&ext, None).is_err());
    }
  }

  #[test]
  fn rejects_legacy_v05_dev_version_and_retired_validators() {
    let c = ClaimV1::Catalog { members: a1(b"m") };
    let bytes = c.to_bytes_v1();
    assert_eq!(&bytes[..5], &[0xE8, 0x00, 0x00, 0x06, 0x03]);

    // Legacy 0x04 scope rejected by v1 decoder.
    let mut legacy = bytes.clone();
    legacy[2] = 0x04;
    assert!(ClaimV1::from_bytes_v1(&legacy, None).is_err());

    // Unsupported major 0x01 and 0.x minor mismatches (0x05, 0x07) rejected.
    let mut v10 = bytes.clone();
    v10[2] = 0x01;
    v10[3] = 0x00;
    assert!(ClaimV1::from_bytes_v1(&v10, None).is_err());
    for bad_minor in [0x05u8, 0x07] {
      let mut mismatch = bytes.clone();
      mismatch[3] = bad_minor;
      assert!(ClaimV1::from_bytes_v1(&mismatch, None).is_err());
      assert!(ClaimV1::from_bytes_v1(&mismatch, Some(IxVersion::MINOR_CURRENT)).is_err());
    }

    // Dev 0xFF.00 scope rejected.
    let mut dev = bytes.clone();
    dev[2] = 0xFF;
    assert!(ClaimV1::from_bytes_v1(&dev, None).is_err());

    // Retired validator 1, 2, 6, 8, 9 rejected.
    for bad_v in [1u8, 2, 6, 8, 9] {
      let mut bad = bytes.clone();
      bad[4] = bad_v;
      assert!(ClaimV1::from_bytes_v1(&bad, None).is_err());
    }

    // Legacy v0.5 claim remains readable via read_v05_readonly.
    let v05 = Claim::Catalog { members: Address::hash(b"m") };
    let mut v05_bytes = Vec::new();
    v05.put(&mut v05_bytes);
    assert_eq!(read_v05_readonly(&v05_bytes).unwrap(), v05);
  }
}
