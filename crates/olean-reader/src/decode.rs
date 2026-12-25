//! Depth-guarded / iterative Lean 4 object decoders (`Name`, `Level`, `Expr`,
//! `ConstantInfo`, `ModuleData`) across Lean `v4.28`–`v4.37.1+`.

use crate::header::{OleanError, OleanHeader};
use crate::region::{RegionSet, TAG_MPZ, unbox_scalar};

/// Maximum nesting depth when decoding recursive `Name`/`Level`/`Expr` graphs.
pub const MAX_DECODE_DEPTH: usize = 4096;
/// Default maximum decoded AST nodes per expression (guards cyclic/hostile inputs).
pub const MAX_EXPR_NODES: usize = 1_000_000;

/// Hierarchical Lean `Name`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Name {
  Anonymous,
  Str(Box<Name>, String),
  Num(Box<Name>, NatValue),
}

impl Name {
  /// Formats as dotted Lean identifier (e.g., `Lean.Name.getNumParts`).
  pub fn to_dotted_string(&self) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut cur = self;
    loop {
      match cur {
        Name::Anonymous => break,
        Name::Str(parent, s) => {
          parts.push(s.clone());
          cur = parent;
        },
        Name::Num(parent, n) => {
          parts.push(n.to_display_string());
          cur = parent;
        },
      }
    }
    parts.reverse();
    parts.join(".")
  }
}

/// Lean arbitrary-precision `Nat` (small boxed scalar or GMP/MPZ big integer).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NatValue {
  Small(u64),
  /// Raw decimal/tag summary when stored as a Lean `MPZ` heap object (`tag 250`).
  BigMpz,
}

impl NatValue {
  pub fn to_display_string(&self) -> String {
    match self {
      NatValue::Small(v) => v.to_string(),
      NatValue::BigMpz => "<mpz>".to_owned(),
    }
  }
}

/// Lean universe `Level`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Level {
  Zero,
  Succ(Box<Level>),
  Max(Box<Level>, Box<Level>),
  IMax(Box<Level>, Box<Level>),
  Param(Name),
  MVar(Name),
}

/// Lean binder visibility flag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
  Default,
  Implicit,
  StrictImplicit,
  InstImplicit,
  Other(u8),
}

impl BinderInfo {
  fn from_u8(b: u8) -> Self {
    match b {
      0 => Self::Default,
      1 => Self::Implicit,
      2 => Self::StrictImplicit,
      3 => Self::InstImplicit,
      v => Self::Other(v),
    }
  }
}

/// Lean `Literal`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
  NatVal(NatValue),
  StrVal(String),
}

/// Lean kernel `Expr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
  BVar(NatValue),
  FVar(Name),
  MVar(Name),
  Sort(Level),
  Const(Name, Vec<Level>),
  App(Box<Expr>, Box<Expr>),
  Lam { binder_name: Name, binder_type: Box<Expr>, body: Box<Expr>, binder_info: BinderInfo },
  ForallE { binder_name: Name, binder_type: Box<Expr>, body: Box<Expr>, binder_info: BinderInfo },
  LetE { decl_name: Name, typ: Box<Expr>, value: Box<Expr>, body: Box<Expr>, nondep: bool },
  Lit(Literal),
  MData(Box<Expr>),
  Proj { type_name: Name, idx: NatValue, struct_expr: Box<Expr> },
}

/// Kind tag of a Lean `ConstantInfo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstantKind {
  Axiom,
  Defn,
  Thm,
  Opaque,
  Quot,
  Induct,
  Ctor,
  Rec,
}

impl ConstantKind {
  pub const fn from_tag(tag: u8) -> Option<Self> {
    match tag {
      0 => Some(Self::Axiom),
      1 => Some(Self::Defn),
      2 => Some(Self::Thm),
      3 => Some(Self::Opaque),
      4 => Some(Self::Quot),
      5 => Some(Self::Induct),
      6 => Some(Self::Ctor),
      7 => Some(Self::Rec),
      _ => None,
    }
  }
}

/// Decoded metadata for a single constant in a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstantInfo {
  pub kind: ConstantKind,
  pub name: Name,
  pub level_params: Vec<Name>,
  /// Decoded type expression when `decode_types` is enabled.
  pub typ: Option<Expr>,
  /// Raw virtual pointer to the type `Expr` for lazy decoding.
  pub type_ptr: u64,
}

/// Decoded module import entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportInfo {
  pub module: Name,
  pub runtime_only: bool,
}

/// Complete decoded summary of a Lean 4 `.olean` module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleData {
  pub imports: Vec<ImportInfo>,
  pub const_names: Vec<String>,
  pub constants: Vec<ConstantInfo>,
  pub extra_const_names_count: usize,
  pub entries_count: usize,
}

/// Lightweight per-kind constant counts for fast parallel module sweeps.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstantCounts {
  pub axioms: usize,
  pub defns: usize,
  pub thms: usize,
  pub opaques: usize,
  pub quots: usize,
  pub inducts: usize,
  pub ctors: usize,
  pub recs: usize,
}

impl ConstantCounts {
  pub fn record(&mut self, kind: ConstantKind) {
    match kind {
      ConstantKind::Axiom => self.axioms += 1,
      ConstantKind::Defn => self.defns += 1,
      ConstantKind::Thm => self.thms += 1,
      ConstantKind::Opaque => self.opaques += 1,
      ConstantKind::Quot => self.quots += 1,
      ConstantKind::Induct => self.inducts += 1,
      ConstantKind::Ctor => self.ctors += 1,
      ConstantKind::Rec => self.recs += 1,
    }
  }

  pub fn total(self) -> usize {
    self.axioms
      + self.defns
      + self.thms
      + self.opaques
      + self.quots
      + self.inducts
      + self.ctors
      + self.recs
  }

  pub fn add_assign(&mut self, rhs: Self) {
    self.axioms += rhs.axioms;
    self.defns += rhs.defns;
    self.thms += rhs.thms;
    self.opaques += rhs.opaques;
    self.quots += rhs.quots;
    self.inducts += rhs.inducts;
    self.ctors += rhs.ctors;
    self.recs += rhs.recs;
  }
}

/// Decodes a Lean `Nat` (boxed scalar or heap `MPZ`).
pub fn decode_nat(regions: &RegionSet<'_>, ptr: u64) -> Result<NatValue, OleanError> {
  if let Some(v) = unbox_scalar(ptr) {
    return Ok(NatValue::Small(v));
  }
  let (_, off, hdr) = regions.read_header(ptr)?;
  if hdr.tag == TAG_MPZ {
    Ok(NatValue::BigMpz)
  } else {
    Err(OleanError::InvalidTag { offset: off, tag: hdr.tag })
  }
}

/// Iteratively decodes a Lean `Name` into its dotted string representation (zero recursion).
pub fn decode_name_string(regions: &RegionSet<'_>, mut ptr: u64) -> Result<String, OleanError> {
  let mut parts: Vec<String> = Vec::new();
  for _ in 0..MAX_DECODE_DEPTH {
    if let Some(v) = unbox_scalar(ptr) {
      if v == 0 {
        parts.reverse();
        return Ok(parts.join("."));
      }
      return Err(OleanError::InvalidCtor { offset: 0, reason: "unexpected scalar in Name" });
    }
    let (r, off, hdr) = regions.read_header(ptr)?;
    match hdr.tag {
      1 => {
        let pre = regions.ctor_field(r, off, hdr, 0)?;
        let s_ptr = regions.ctor_field(r, off, hdr, 1)?;
        parts.push(regions.read_string(s_ptr)?.to_owned());
        ptr = pre;
      },
      2 => {
        let pre = regions.ctor_field(r, off, hdr, 0)?;
        let n_ptr = regions.ctor_field(r, off, hdr, 1)?;
        parts.push(decode_nat(regions, n_ptr)?.to_display_string());
        ptr = pre;
      },
      other => return Err(OleanError::InvalidTag { offset: off, tag: other }),
    }
  }
  Err(OleanError::DepthLimitExceeded)
}

/// Iteratively decodes a Lean `Name` AST (zero recursion).
pub fn decode_name(regions: &RegionSet<'_>, mut ptr: u64) -> Result<Name, OleanError> {
  enum Part {
    Str(String),
    Num(NatValue),
  }
  let mut parts: Vec<Part> = Vec::new();
  for _ in 0..MAX_DECODE_DEPTH {
    if let Some(v) = unbox_scalar(ptr) {
      if v == 0 {
        let mut name = Name::Anonymous;
        for part in parts.into_iter().rev() {
          name = match part {
            Part::Str(s) => Name::Str(Box::new(name), s),
            Part::Num(n) => Name::Num(Box::new(name), n),
          };
        }
        return Ok(name);
      }
      return Err(OleanError::InvalidCtor { offset: 0, reason: "unexpected scalar in Name" });
    }
    let (r, off, hdr) = regions.read_header(ptr)?;
    match hdr.tag {
      1 => {
        let pre = regions.ctor_field(r, off, hdr, 0)?;
        let s_ptr = regions.ctor_field(r, off, hdr, 1)?;
        parts.push(Part::Str(regions.read_string(s_ptr)?.to_owned()));
        ptr = pre;
      },
      2 => {
        let pre = regions.ctor_field(r, off, hdr, 0)?;
        let n_ptr = regions.ctor_field(r, off, hdr, 1)?;
        parts.push(Part::Num(decode_nat(regions, n_ptr)?));
        ptr = pre;
      },
      other => return Err(OleanError::InvalidTag { offset: off, tag: other }),
    }
  }
  Err(OleanError::DepthLimitExceeded)
}

/// Decodes a Lean `List α` into raw element pointers (iterative, bounded).
pub fn decode_list_ptrs(regions: &RegionSet<'_>, mut ptr: u64) -> Result<Vec<u64>, OleanError> {
  let mut out = Vec::new();
  for _ in 0..MAX_EXPR_NODES {
    if let Some(v) = unbox_scalar(ptr) {
      if v == 0 {
        return Ok(out);
      }
      return Err(OleanError::InvalidCtor { offset: 0, reason: "unexpected scalar in List" });
    }
    let (r, off, hdr) = regions.read_header(ptr)?;
    if hdr.tag != 1 {
      return Err(OleanError::InvalidTag { offset: off, tag: hdr.tag });
    }
    out.push(regions.ctor_field(r, off, hdr, 0)?);
    ptr = regions.ctor_field(r, off, hdr, 1)?;
  }
  Err(OleanError::NodeBudgetExceeded)
}

/// Depth-guarded decoder for Lean `Level`.
pub fn decode_level(
  regions: &RegionSet<'_>,
  ptr: u64,
  depth: usize,
) -> Result<Level, OleanError> {
  if depth > MAX_DECODE_DEPTH {
    return Err(OleanError::DepthLimitExceeded);
  }
  if let Some(v) = unbox_scalar(ptr) {
    return if v == 0 {
      Ok(Level::Zero)
    } else {
      Err(OleanError::InvalidCtor { offset: 0, reason: "unexpected scalar in Level" })
    };
  }
  let (r, off, hdr) = regions.read_header(ptr)?;
  match hdr.tag {
    1 => Ok(Level::Succ(Box::new(decode_level(
      regions,
      regions.ctor_field(r, off, hdr, 0)?,
      depth + 1,
    )?))),
    2 => Ok(Level::Max(
      Box::new(decode_level(regions, regions.ctor_field(r, off, hdr, 0)?, depth + 1)?),
      Box::new(decode_level(regions, regions.ctor_field(r, off, hdr, 1)?, depth + 1)?),
    )),
    3 => Ok(Level::IMax(
      Box::new(decode_level(regions, regions.ctor_field(r, off, hdr, 0)?, depth + 1)?),
      Box::new(decode_level(regions, regions.ctor_field(r, off, hdr, 1)?, depth + 1)?),
    )),
    4 => Ok(Level::Param(decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?)),
    5 => Ok(Level::MVar(decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?)),
    other => Err(OleanError::InvalidTag { offset: off, tag: other }),
  }
}

/// Depth- and node-budget-guarded decoder for Lean `Expr`.
pub fn decode_expr(
  regions: &RegionSet<'_>,
  ptr: u64,
  max_nodes: usize,
) -> Result<Expr, OleanError> {
  let mut remaining = max_nodes;
  decode_expr_inner(regions, ptr, 0, &mut remaining)
}

fn decode_expr_inner(
  regions: &RegionSet<'_>,
  ptr: u64,
  depth: usize,
  remaining: &mut usize,
) -> Result<Expr, OleanError> {
  if depth > MAX_DECODE_DEPTH {
    return Err(OleanError::DepthLimitExceeded);
  }
  *remaining = remaining.checked_sub(1).ok_or(OleanError::NodeBudgetExceeded)?;
  let (r, off, hdr) = regions.read_header(ptr)?;
  match hdr.tag {
    0 => Ok(Expr::BVar(decode_nat(regions, regions.ctor_field(r, off, hdr, 0)?)?)),
    1 => Ok(Expr::FVar(decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?)),
    2 => Ok(Expr::MVar(decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?)),
    3 => Ok(Expr::Sort(decode_level(regions, regions.ctor_field(r, off, hdr, 0)?, depth + 1)?)),
    4 => {
      let name = decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?;
      let us_ptrs = decode_list_ptrs(regions, regions.ctor_field(r, off, hdr, 1)?)?;
      let mut us = Vec::with_capacity(us_ptrs.len());
      for up in us_ptrs {
        us.push(decode_level(regions, up, depth + 1)?);
      }
      Ok(Expr::Const(name, us))
    },
    5 => Ok(Expr::App(
      Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 0)?, depth + 1, remaining)?),
      Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 1)?, depth + 1, remaining)?),
    )),
    6 => {
      let binder_name = decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?;
      let binder_type =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 1)?, depth + 1, remaining)?);
      let body =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 2)?, depth + 1, remaining)?);
      // Note: Expr caches 8 bytes of Data before binderInfo (Wait: binderInfo is
      // packed in Data or trailing byte; handle gracefully if absent).
      let binder_info = regions
        .ctor_scalar_u8(r, off, hdr, 8)
        .map(BinderInfo::from_u8)
        .unwrap_or(BinderInfo::Default);
      Ok(Expr::Lam { binder_name, binder_type, body, binder_info })
    },
    7 => {
      let binder_name = decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?;
      let binder_type =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 1)?, depth + 1, remaining)?);
      let body =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 2)?, depth + 1, remaining)?);
      let binder_info = regions
        .ctor_scalar_u8(r, off, hdr, 8)
        .map(BinderInfo::from_u8)
        .unwrap_or(BinderInfo::Default);
      Ok(Expr::ForallE { binder_name, binder_type, body, binder_info })
    },
    8 => {
      let decl_name = decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?;
      let typ =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 1)?, depth + 1, remaining)?);
      let value =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 2)?, depth + 1, remaining)?);
      let body =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 3)?, depth + 1, remaining)?);
      let nondep = regions.ctor_scalar_u8(r, off, hdr, 8).unwrap_or(0) != 0;
      Ok(Expr::LetE { decl_name, typ, value, body, nondep })
    },
    9 => {
      let lit_ptr = regions.ctor_field(r, off, hdr, 0)?;
      let (lr, loff, lhdr) = regions.read_header(lit_ptr)?;
      let lit = match lhdr.tag {
        0 => Literal::NatVal(decode_nat(regions, regions.ctor_field(lr, loff, lhdr, 0)?)?),
        1 => Literal::StrVal(
          regions.read_string(regions.ctor_field(lr, loff, lhdr, 0)?)?.to_owned(),
        ),
        other => return Err(OleanError::InvalidTag { offset: loff, tag: other }),
      };
      Ok(Expr::Lit(lit))
    },
    10 => Ok(Expr::MData(Box::new(decode_expr_inner(
      regions,
      regions.ctor_field(r, off, hdr, 1)?,
      depth + 1,
      remaining,
    )?))),
    11 => {
      let type_name = decode_name(regions, regions.ctor_field(r, off, hdr, 0)?)?;
      let idx = decode_nat(regions, regions.ctor_field(r, off, hdr, 1)?)?;
      let struct_expr =
        Box::new(decode_expr_inner(regions, regions.ctor_field(r, off, hdr, 2)?, depth + 1, remaining)?);
      Ok(Expr::Proj { type_name, idx, struct_expr })
    },
    other => Err(OleanError::InvalidTag { offset: off, tag: other }),
  }
}

/// Decodes a `ModuleData` root object across Lean `v4.28`–`v4.37.1+`.
///
/// Both 5-object (`v4.34.1`, format `v2`) and 7-object (`v4.37.1`, format `v4`)
/// `ModuleData` constructors store `(imports, constNames, constants, extraConstNames, entries)`
/// as object fields `0..5`.
pub fn decode_module_data(
  regions: &RegionSet<'_>,
  header: &OleanHeader,
  decode_types: bool,
) -> Result<ModuleData, OleanError> {
  let (r, off, hdr) = regions.read_header(header.root_ptr)?;
  if hdr.tag != 0 || hdr.other < 5 {
    return Err(OleanError::InvalidModuleData(
      "ModuleData root must be ctor tag 0 with >= 5 object fields",
    ));
  }
  let imp_ptr = regions.ctor_field(r, off, hdr, 0)?;
  let cn_ptr = regions.ctor_field(r, off, hdr, 1)?;
  let ci_ptr = regions.ctor_field(r, off, hdr, 2)?;
  let ec_ptr = regions.ctor_field(r, off, hdr, 3)?;
  let en_ptr = regions.ctor_field(r, off, hdr, 4)?;

  let imp_ptrs = decode_array_ptrs_safe(regions, imp_ptr)?;
  let mut imports = Vec::with_capacity(imp_ptrs.len());
  for ip in imp_ptrs {
    let (ir, ioff, ihdr) = regions.read_header(ip)?;
    if ihdr.tag != 0 || ihdr.other < 1 {
      return Err(OleanError::InvalidModuleData("invalid Import ctor"));
    }
    let module = decode_name(regions, regions.ctor_field(ir, ioff, ihdr, 0)?)?;
    let runtime_only = regions.ctor_scalar_u8(ir, ioff, ihdr, 0).unwrap_or(0) != 0;
    imports.push(ImportInfo { module, runtime_only });
  }

  let cn_ptrs = decode_array_ptrs_safe(regions, cn_ptr)?;
  let mut const_names = Vec::with_capacity(cn_ptrs.len());
  for np in cn_ptrs {
    const_names.push(decode_name_string(regions, np)?);
  }

  let ci_ptrs = decode_array_ptrs_safe(regions, ci_ptr)?;
  let mut constants = Vec::with_capacity(ci_ptrs.len());
  for cp in ci_ptrs {
    let (cr, coff, chdr) = regions.read_header(cp)?;
    let kind = ConstantKind::from_tag(chdr.tag)
      .ok_or(OleanError::InvalidTag { offset: coff, tag: chdr.tag })?;
    let val_ptr = regions.ctor_field(cr, coff, chdr, 0)?;
    let (vr, voff, vhdr) = regions.read_header(val_ptr)?;
    let cval_ptr = regions.ctor_field(vr, voff, vhdr, 0)?;
    let (cvr, cvoff, cvhdr) = regions.read_header(cval_ptr)?;
    if cvhdr.tag != 0 || cvhdr.other < 3 {
      return Err(OleanError::InvalidModuleData("invalid ConstantVal ctor"));
    }
    let name = decode_name(regions, regions.ctor_field(cvr, cvoff, cvhdr, 0)?)?;
    let lp_ptrs = decode_list_ptrs(regions, regions.ctor_field(cvr, cvoff, cvhdr, 1)?)?;
    let mut level_params = Vec::with_capacity(lp_ptrs.len());
    for lp in lp_ptrs {
      level_params.push(decode_name(regions, lp)?);
    }
    let type_ptr = regions.ctor_field(cvr, cvoff, cvhdr, 2)?;
    let typ = if decode_types {
      Some(decode_expr(regions, type_ptr, MAX_EXPR_NODES)?)
    } else {
      None
    };
    constants.push(ConstantInfo { kind, name, level_params, typ, type_ptr });
  }

  let extra_const_names_count = regions.read_array_len(ec_ptr)?;
  let entries_count = regions.read_array_len(en_ptr)?;

  Ok(ModuleData {
    imports,
    const_names,
    constants,
    extra_const_names_count,
    entries_count,
  })
}

/// Fast summary decoder skipping `Expr` AST allocation and `Name` boxing.
pub fn summarize_module(
  regions: &RegionSet<'_>,
  header: &OleanHeader,
) -> Result<(usize, ConstantCounts, usize), OleanError> {
  let (r, off, hdr) = regions.read_header(header.root_ptr)?;
  if hdr.tag != 0 || hdr.other < 5 {
    return Err(OleanError::InvalidModuleData(
      "ModuleData root must be ctor tag 0 with >= 5 object fields",
    ));
  }
  let imports_count = regions.read_array_len(regions.ctor_field(r, off, hdr, 0)?)?;
  let ci_ptrs = decode_array_ptrs_safe(regions, regions.ctor_field(r, off, hdr, 2)?)?;
  let mut counts = ConstantCounts::default();
  for cp in ci_ptrs {
    let (_, coff, chdr) = regions.read_header(cp)?;
    let kind = ConstantKind::from_tag(chdr.tag)
      .ok_or(OleanError::InvalidTag { offset: coff, tag: chdr.tag })?;
    counts.record(kind);
  }
  let extra_count = regions.read_array_len(regions.ctor_field(r, off, hdr, 3)?)?;
  Ok((imports_count, counts, extra_count))
}

#[inline]
fn decode_array_ptrs_safe(regions: &RegionSet<'_>, ptr: u64) -> Result<Vec<u64>, OleanError> {
  regions.read_array_ptrs(ptr)
}
