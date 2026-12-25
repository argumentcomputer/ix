//! Ixon §7 Circuit Metadata: pure binary codec for operational `Ix.Circuit`
//! scheduling directives and Tier-2 `guess` specifications.
//!
//! Carried strictly in the unhashed trailer after §6 (`comms`) of an `.ixe`
//! environment (`TagN(4, 0xE, 24)` = `[0xE8, 0x10]`), never entering any
//! constant's bytes, constant content address, or the environment's constant
//! Merkle root. Omitted completely when absent so legacy `.ixe` files remain
//! byte-for-byte identical.
//!
//! Mirrors Lean `Ix/Ixon/CircuitMeta.lean` and `IxCCAiur/IxCCAiur/IxonSchedule.lean`
//! bit-for-bit.

use ix_common::address::Address;

use crate::serialize::get_u8;
use crate::tag::TagN;

/// TagN (`f = 4`) flag for the §7 circuit-metadata section (`0xE`).
pub const CIRCUIT_META_FLAG: u8 = 0xE;

/// TagN (`f = 4`) variant value for §7 circuit metadata (`24`, wire bytes `0xE8 0x10`).
pub const CIRCUIT_META_VARIANT: u64 = 24;

/// Inner payload schema version for §7 circuit metadata.
pub const CIRCUIT_META_VERSION: u8 = 1;

/// Per-function inlining directive, matching `Ixon.CircuitInlinePolicy`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CircuitInlinePolicy {
  #[default]
  Auto,
  Always,
  Never,
}

/// Range-check table strategy, matching `Ixon.CircuitRangeCheckMode`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CircuitRangeCheckMode {
  #[default]
  Auto,
  SmallTable,
  PairTable,
}

/// Advisory circuit value representation tag, matching `Ixon.CircuitRepr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CircuitRepr {
  Field,
  U32,
  U64,
  Limbs { count: u64, bits: u64 },
  FlatArray(u64),
  WordStream,
}

/// Per-function circuit scheduling directives, matching `Ixon.CircuitFnSchedule`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CircuitFnSchedule {
  pub inline: CircuitInlinePolicy,
  pub group: Option<String>,
  pub unroll: Option<u64>,
  pub lanes: Option<u64>,
  pub is_static: bool,
  pub repr: Option<CircuitRepr>,
  pub intrinsic: Option<String>,
  pub split_fastpath: bool,
  pub fuel_param: Option<String>,
  pub no_fuel: bool,
}

/// Fail-closed circuit compilation budget ceilings, matching `Ixon.CircuitBudget`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CircuitBudget {
  pub max_chips: Option<u64>,
  pub max_columns: Option<u64>,
  pub max_calls_per_chip: Option<u64>,
  pub max_memory_per_chip: Option<u64>,
  pub max_total_columns: Option<u64>,
}

/// Formal Aiur optimizer configuration, matching `Ixon.CircuitAiurConfig`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CircuitAiurConfig {
  pub max_degree: u64,
  pub share_auxiliaries: bool,
  pub eliminate_selectors: bool,
  pub propagate_scopes: bool,
  pub simplify_constraints: bool,
  pub propagate_values: bool,
  pub merge_lookups: bool,
  pub deduplicate: bool,
}

impl Default for CircuitAiurConfig {
  fn default() -> Self {
    Self {
      max_degree: 3,
      share_auxiliaries: true,
      eliminate_selectors: true,
      propagate_scopes: true,
      simplify_constraints: true,
      propagate_values: true,
      merge_lookups: true,
      deduplicate: true,
    }
  }
}

/// One address-keyed Tier-2 non-deterministic `guess f c θ [θc]` specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitGuessMeta {
  pub subject: Address,
  pub checker: Address,
  pub theorem_addr: Address,
  pub comp_addr: Option<Address>,
  /// Optional diagnostic subject name (omitted in `--anon` output).
  pub name: Option<String>,
}

/// Unhashed Ixon §7 circuit metadata payload: operational `CircuitSchedule`
/// plus Tier-2 `guess` specifications, keyed strictly by 32-byte `Address`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitMeta {
  pub range_check: CircuitRangeCheckMode,
  pub auto_inline: bool,
  pub inline_max_nodes: u64,
  pub filter_jp_captures: bool,
  pub demand_link: bool,
  pub by_address: Vec<(Address, CircuitFnSchedule)>,
  pub by_fun: Vec<(u64, CircuitFnSchedule)>,
  pub groups: Vec<(String, Vec<String>)>,
  pub aiur_config: CircuitAiurConfig,
  pub budget: CircuitBudget,
  pub guesses: Vec<CircuitGuessMeta>,
}

impl Default for CircuitMeta {
  fn default() -> Self {
    Self {
      range_check: CircuitRangeCheckMode::Auto,
      auto_inline: true,
      inline_max_nodes: 48,
      filter_jp_captures: true,
      demand_link: true,
      by_address: Vec::new(),
      by_fun: Vec::new(),
      groups: Vec::new(),
      aiur_config: CircuitAiurConfig::default(),
      budget: CircuitBudget::default(),
      guesses: Vec::new(),
    }
  }
}

fn put_u64(x: u64, buf: &mut Vec<u8>) {
  TagN::put(0, 0, x, buf);
}

fn get_u64(buf: &mut &[u8]) -> Result<u64, String> {
  Ok(TagN::get(0, buf)?.value)
}

fn put_len(len: usize, ctx: &str, buf: &mut Vec<u8>) -> Result<(), String> {
  let n = u64::try_from(len)
    .map_err(|e| format!("circuit_meta: {ctx} length overflow: {e}"))?;
  put_u64(n, buf);
  Ok(())
}

fn check_count(
  count: u64,
  min_bytes: usize,
  buf: &[u8],
  ctx: &str,
) -> Result<usize, String> {
  let max_entries = buf.len() / min_bytes;
  let max_u64 = u64::try_from(max_entries).unwrap_or(u64::MAX);
  if count > max_u64 {
    return Err(format!(
      "circuit_meta: {ctx} count {count} exceeds remaining {} bytes",
      buf.len()
    ));
  }
  usize::try_from(count)
    .map_err(|e| format!("circuit_meta: {ctx} count overflow: {e}"))
}

fn put_bin_str(s: &str, ctx: &str, buf: &mut Vec<u8>) -> Result<(), String> {
  put_len(s.len(), ctx, buf)?;
  buf.extend_from_slice(s.as_bytes());
  Ok(())
}

fn get_bin_str(ctx: &str, buf: &mut &[u8]) -> Result<String, String> {
  let len_u64 = get_u64(buf)?;
  let len = usize::try_from(len_u64)
    .map_err(|e| format!("circuit_meta: {ctx} string length overflow: {e}"))?;
  if len > buf.len() {
    return Err(format!(
      "circuit_meta: {ctx} string length {len} exceeds remaining {} bytes",
      buf.len()
    ));
  }
  let (bytes, rest) = buf.split_at(len);
  *buf = rest;
  String::from_utf8(bytes.to_vec())
    .map_err(|e| format!("circuit_meta: invalid UTF-8 in {ctx}: {e}"))
}

fn get_addr(ctx: &str, buf: &mut &[u8]) -> Result<Address, String> {
  if buf.len() < 64 {
    return Err(format!(
      "circuit_meta: {ctx} address needs 64 bytes, have {}",
      buf.len()
    ));
  }
  let (bytes, rest) = buf.split_at(64);
  *buf = rest;
  Address::from_slice(bytes)
    .map_err(|e| format!("circuit_meta: invalid {ctx} address: {e:?}"))
}

fn put_repr(r: CircuitRepr, buf: &mut Vec<u8>) -> Result<(), String> {
  match r {
    CircuitRepr::Field => buf.push(0),
    CircuitRepr::U32 => buf.push(1),
    CircuitRepr::U64 => buf.push(2),
    CircuitRepr::Limbs { count, bits } => {
      if count == 0 || bits == 0 {
        return Err(format!(
          "circuit_meta: limbs count ({count}) and bits ({bits}) must be >= 1"
        ));
      }
      buf.push(3);
      put_u64(count, buf);
      put_u64(bits, buf);
    },
    CircuitRepr::FlatArray(len) => {
      if len == 0 {
        return Err("circuit_meta: flatArray len must be >= 1".to_string());
      }
      buf.push(4);
      put_u64(len, buf);
    },
    CircuitRepr::WordStream => buf.push(5),
  }
  Ok(())
}

fn get_repr(buf: &mut &[u8]) -> Result<CircuitRepr, String> {
  match get_u8(buf)? {
    0 => Ok(CircuitRepr::Field),
    1 => Ok(CircuitRepr::U32),
    2 => Ok(CircuitRepr::U64),
    3 => {
      let count = get_u64(buf)?;
      let bits = get_u64(buf)?;
      if count == 0 || bits == 0 {
        return Err(format!(
          "circuit_meta: limbs count ({count}) and bits ({bits}) must be >= 1"
        ));
      }
      Ok(CircuitRepr::Limbs { count, bits })
    },
    4 => {
      let len = get_u64(buf)?;
      if len == 0 {
        return Err("circuit_meta: flatArray len must be >= 1".to_string());
      }
      Ok(CircuitRepr::FlatArray(len))
    },
    5 => Ok(CircuitRepr::WordStream),
    t => Err(format!("circuit_meta: invalid CircuitRepr tag {t}")),
  }
}

fn put_fn_schedule(
  fs: &CircuitFnSchedule,
  buf: &mut Vec<u8>,
) -> Result<(), String> {
  if let Some(g) = &fs.group
    && g.is_empty()
  {
    return Err("circuit_meta: FnSchedule.group must be non-empty".to_string());
  }
  if let Some(u) = fs.unroll
    && u == 0
  {
    return Err("circuit_meta: FnSchedule.unroll must be >= 1".to_string());
  }
  if let Some(l) = fs.lanes
    && l == 0
  {
    return Err("circuit_meta: FnSchedule.lanes must be >= 1".to_string());
  }
  if let Some(intr) = &fs.intrinsic
    && intr.is_empty()
  {
    return Err(
      "circuit_meta: FnSchedule.intrinsic must be non-empty".to_string(),
    );
  }
  if let Some(fp) = &fs.fuel_param
    && fp.is_empty()
  {
    return Err(
      "circuit_meta: FnSchedule.fuelParam must be non-empty".to_string(),
    );
  }
  if fs.fuel_param.is_some() && fs.no_fuel {
    return Err(
      "circuit_meta: FnSchedule cannot set both fuelParam and noFuel"
        .to_string(),
    );
  }
  let mut mask: u64 = match fs.inline {
    CircuitInlinePolicy::Auto => 0,
    CircuitInlinePolicy::Always => 1,
    CircuitInlinePolicy::Never => 2,
  };
  if fs.group.is_some() {
    mask |= 1 << 2;
  }
  if fs.unroll.is_some() {
    mask |= 1 << 3;
  }
  if fs.lanes.is_some() {
    mask |= 1 << 4;
  }
  if fs.is_static {
    mask |= 1 << 5;
  }
  if fs.repr.is_some() {
    mask |= 1 << 6;
  }
  if fs.intrinsic.is_some() {
    mask |= 1 << 7;
  }
  if fs.split_fastpath {
    mask |= 1 << 8;
  }
  if fs.fuel_param.is_some() {
    mask |= 1 << 9;
  }
  if fs.no_fuel {
    mask |= 1 << 10;
  }
  put_u64(mask, buf);
  if let Some(g) = &fs.group {
    put_bin_str(g, "FnSchedule.group", buf)?;
  }
  if let Some(u) = fs.unroll {
    put_u64(u, buf);
  }
  if let Some(l) = fs.lanes {
    put_u64(l, buf);
  }
  if let Some(r) = fs.repr {
    put_repr(r, buf)?;
  }
  if let Some(intr) = &fs.intrinsic {
    put_bin_str(intr, "FnSchedule.intrinsic", buf)?;
  }
  if let Some(fp) = &fs.fuel_param {
    put_bin_str(fp, "FnSchedule.fuelParam", buf)?;
  }
  Ok(())
}

fn get_fn_schedule(buf: &mut &[u8]) -> Result<CircuitFnSchedule, String> {
  let mask = get_u64(buf)?;
  if mask >= (1 << 11) {
    return Err(format!(
      "circuit_meta: reserved bits set in FnSchedule mask {mask}"
    ));
  }
  let inline = match mask & 3 {
    0 => CircuitInlinePolicy::Auto,
    1 => CircuitInlinePolicy::Always,
    2 => CircuitInlinePolicy::Never,
    x => {
      return Err(format!("circuit_meta: invalid inline policy tag {x}"));
    },
  };
  let group = if (mask & (1 << 2)) != 0 {
    let s = get_bin_str("FnSchedule.group", buf)?;
    if s.is_empty() {
      return Err(
        "circuit_meta: FnSchedule.group must be non-empty".to_string(),
      );
    }
    Some(s)
  } else {
    None
  };
  let unroll = if (mask & (1 << 3)) != 0 {
    let u = get_u64(buf)?;
    if u == 0 {
      return Err("circuit_meta: FnSchedule.unroll must be >= 1".to_string());
    }
    Some(u)
  } else {
    None
  };
  let lanes = if (mask & (1 << 4)) != 0 {
    let l = get_u64(buf)?;
    if l == 0 {
      return Err("circuit_meta: FnSchedule.lanes must be >= 1".to_string());
    }
    Some(l)
  } else {
    None
  };
  let is_static = (mask & (1 << 5)) != 0;
  let repr = if (mask & (1 << 6)) != 0 { Some(get_repr(buf)?) } else { None };
  let intrinsic = if (mask & (1 << 7)) != 0 {
    let s = get_bin_str("FnSchedule.intrinsic", buf)?;
    if s.is_empty() {
      return Err(
        "circuit_meta: FnSchedule.intrinsic must be non-empty".to_string(),
      );
    }
    Some(s)
  } else {
    None
  };
  let split_fastpath = (mask & (1 << 8)) != 0;
  let fuel_param = if (mask & (1 << 9)) != 0 {
    let s = get_bin_str("FnSchedule.fuelParam", buf)?;
    if s.is_empty() {
      return Err(
        "circuit_meta: FnSchedule.fuelParam must be non-empty".to_string(),
      );
    }
    Some(s)
  } else {
    None
  };
  let no_fuel = (mask & (1 << 10)) != 0;
  if fuel_param.is_some() && no_fuel {
    return Err(
      "circuit_meta: FnSchedule cannot set both fuelParam and noFuel"
        .to_string(),
    );
  }
  Ok(CircuitFnSchedule {
    inline,
    group,
    unroll,
    lanes,
    is_static,
    repr,
    intrinsic,
    split_fastpath,
    fuel_param,
    no_fuel,
  })
}

fn put_budget(b: &CircuitBudget, buf: &mut Vec<u8>) {
  let mut mask: u8 = 0;
  if b.max_chips.is_some() {
    mask |= 1;
  }
  if b.max_columns.is_some() {
    mask |= 2;
  }
  if b.max_calls_per_chip.is_some() {
    mask |= 4;
  }
  if b.max_memory_per_chip.is_some() {
    mask |= 8;
  }
  if b.max_total_columns.is_some() {
    mask |= 16;
  }
  buf.push(mask);
  if let Some(n) = b.max_chips {
    put_u64(n, buf);
  }
  if let Some(n) = b.max_columns {
    put_u64(n, buf);
  }
  if let Some(n) = b.max_calls_per_chip {
    put_u64(n, buf);
  }
  if let Some(n) = b.max_memory_per_chip {
    put_u64(n, buf);
  }
  if let Some(n) = b.max_total_columns {
    put_u64(n, buf);
  }
}

fn get_budget(buf: &mut &[u8]) -> Result<CircuitBudget, String> {
  let mask = get_u8(buf)?;
  if mask >= 32 {
    return Err(format!(
      "circuit_meta: reserved bits set in budget mask {mask}"
    ));
  }
  let max_chips = if (mask & 1) != 0 { Some(get_u64(buf)?) } else { None };
  let max_columns = if (mask & 2) != 0 { Some(get_u64(buf)?) } else { None };
  let max_calls_per_chip =
    if (mask & 4) != 0 { Some(get_u64(buf)?) } else { None };
  let max_memory_per_chip =
    if (mask & 8) != 0 { Some(get_u64(buf)?) } else { None };
  let max_total_columns =
    if (mask & 16) != 0 { Some(get_u64(buf)?) } else { None };
  Ok(CircuitBudget {
    max_chips,
    max_columns,
    max_calls_per_chip,
    max_memory_per_chip,
    max_total_columns,
  })
}

fn put_aiur_config(c: &CircuitAiurConfig, buf: &mut Vec<u8>) {
  put_u64(c.max_degree, buf);
  let mut bits: u8 = 0;
  if c.share_auxiliaries {
    bits |= 1;
  }
  if c.eliminate_selectors {
    bits |= 2;
  }
  if c.propagate_scopes {
    bits |= 4;
  }
  if c.simplify_constraints {
    bits |= 8;
  }
  if c.propagate_values {
    bits |= 16;
  }
  if c.merge_lookups {
    bits |= 32;
  }
  if c.deduplicate {
    bits |= 64;
  }
  buf.push(bits);
}

fn get_aiur_config(buf: &mut &[u8]) -> Result<CircuitAiurConfig, String> {
  let max_degree = get_u64(buf)?;
  let bits = get_u8(buf)?;
  if bits >= 128 {
    return Err(format!(
      "circuit_meta: reserved bit set in aiurConfig flags {bits}"
    ));
  }
  Ok(CircuitAiurConfig {
    max_degree,
    share_auxiliaries: (bits & 1) != 0,
    eliminate_selectors: (bits & 2) != 0,
    propagate_scopes: (bits & 4) != 0,
    simplify_constraints: (bits & 8) != 0,
    propagate_values: (bits & 16) != 0,
    merge_lookups: (bits & 32) != 0,
    deduplicate: (bits & 64) != 0,
  })
}

impl CircuitMeta {
  /// True iff every field matches the default empty circuit metadata.
  pub fn is_default(&self) -> bool {
    *self == Self::default()
  }

  /// Filter `by_address` and `guesses` down to addresses retained by `keep`.
  /// Returns `None` if the pruned metadata is completely default.
  pub fn prune_to_consts<F>(&self, keep: F) -> Option<Self>
  where
    F: Fn(&Address) -> bool,
  {
    let by_address: Vec<(Address, CircuitFnSchedule)> =
      self.by_address.iter().filter(|(addr, _)| keep(addr)).cloned().collect();
    let guesses: Vec<CircuitGuessMeta> = self
      .guesses
      .iter()
      .filter(|g| {
        keep(&g.subject)
          && keep(&g.checker)
          && keep(&g.theorem_addr)
          && g.comp_addr.as_ref().is_none_or(&keep)
      })
      .cloned()
      .collect();
    let pruned = Self {
      range_check: self.range_check,
      auto_inline: self.auto_inline,
      inline_max_nodes: self.inline_max_nodes,
      filter_jp_captures: self.filter_jp_captures,
      demand_link: self.demand_link,
      by_address,
      by_fun: self.by_fun.clone(),
      groups: self.groups.clone(),
      aiur_config: self.aiur_config,
      budget: self.budget,
      guesses,
    };
    if pruned.is_default() { None } else { Some(pruned) }
  }

  /// Serialize a `CircuitMeta` payload in canonical order (strictly ascending
  /// keys for `by_address`, `by_fun`, `groups`, and `guesses`).
  pub fn put_payload(&self, buf: &mut Vec<u8>) -> Result<(), String> {
    buf.push(CIRCUIT_META_VERSION);
    let mut flags: u8 = match self.range_check {
      CircuitRangeCheckMode::Auto => 0,
      CircuitRangeCheckMode::SmallTable => 1,
      CircuitRangeCheckMode::PairTable => 2,
    };
    if self.auto_inline {
      flags |= 4;
    }
    if self.filter_jp_captures {
      flags |= 8;
    }
    if self.demand_link {
      flags |= 16;
    }
    buf.push(flags);
    put_u64(self.inline_max_nodes, buf);
    put_aiur_config(&self.aiur_config, buf);
    put_budget(&self.budget, buf);

    // by_address: strictly ascending by Address bytes
    let mut by_addr: Vec<&(Address, CircuitFnSchedule)> =
      self.by_address.iter().collect();
    by_addr.sort_by(|a, b| a.0.cmp(&b.0));
    put_len(by_addr.len(), "byAddress", buf)?;
    let mut prev_addr: Option<&Address> = None;
    for (addr, fs) in by_addr {
      if let Some(prev) = prev_addr
        && prev >= addr
      {
        return Err(format!(
          "circuit_meta: duplicate byAddress key {}",
          addr.hex()
        ));
      }
      prev_addr = Some(addr);
      buf.extend_from_slice(addr.as_bytes());
      put_fn_schedule(fs, buf)?;
    }

    // by_fun: strictly ascending by funId
    let mut by_fun: Vec<&(u64, CircuitFnSchedule)> =
      self.by_fun.iter().collect();
    by_fun.sort_by_key(|(fid, _)| *fid);
    put_len(by_fun.len(), "byFun", buf)?;
    let mut prev_fun: Option<u64> = None;
    for (fid, fs) in by_fun {
      if let Some(prev) = prev_fun
        && prev >= *fid
      {
        return Err(format!("circuit_meta: duplicate byFun key {fid}"));
      }
      prev_fun = Some(*fid);
      put_u64(*fid, buf);
      put_fn_schedule(fs, buf)?;
    }

    // groups: strictly ascending by group name
    let mut groups: Vec<&(String, Vec<String>)> = self.groups.iter().collect();
    groups.sort_by(|a, b| a.0.cmp(&b.0));
    put_len(groups.len(), "groups", buf)?;
    let mut prev_group: Option<&str> = None;
    for (gname, chips) in groups {
      if gname.is_empty() {
        return Err("circuit_meta: group name must be non-empty".to_string());
      }
      if let Some(prev) = prev_group
        && prev >= gname.as_str()
      {
        return Err(format!("circuit_meta: duplicate group name '{gname}'"));
      }
      prev_group = Some(gname.as_str());
      put_bin_str(gname, "groups.name", buf)?;
      put_len(chips.len(), "groups.chips", buf)?;
      for chip in chips {
        put_bin_str(chip, "groups.chip", buf)?;
      }
    }

    // guesses: strictly ascending by subject address
    let mut guesses: Vec<&CircuitGuessMeta> = self.guesses.iter().collect();
    guesses.sort_by(|a, b| a.subject.cmp(&b.subject));
    put_len(guesses.len(), "guesses", buf)?;
    let mut prev_subj: Option<&Address> = None;
    for g in guesses {
      if let Some(prev) = prev_subj
        && prev >= &g.subject
      {
        return Err(format!(
          "circuit_meta: duplicate guess subject {}",
          g.subject.hex()
        ));
      }
      prev_subj = Some(&g.subject);
      if let Some(nm) = &g.name
        && nm.is_empty()
      {
        return Err(
          "circuit_meta: guess diagnostic name must be non-empty when present"
            .to_string(),
        );
      }
      let mut gflags: u8 = 0;
      if g.comp_addr.is_some() {
        gflags |= 1;
      }
      if g.name.is_some() {
        gflags |= 2;
      }
      buf.push(gflags);
      buf.extend_from_slice(g.subject.as_bytes());
      buf.extend_from_slice(g.checker.as_bytes());
      buf.extend_from_slice(g.theorem_addr.as_bytes());
      if let Some(ca) = &g.comp_addr {
        buf.extend_from_slice(ca.as_bytes());
      }
      if let Some(nm) = &g.name {
        put_bin_str(nm, "guess.name", buf)?;
      }
    }

    Ok(())
  }

  /// Deserialize a `CircuitMeta` payload (without the outer §7 tag/length header).
  pub fn get_payload(buf: &mut &[u8]) -> Result<Self, String> {
    let version = get_u8(buf)?;
    if version != CIRCUIT_META_VERSION {
      return Err(format!(
        "circuit_meta: unsupported version {version} (expected {CIRCUIT_META_VERSION})"
      ));
    }
    let flags = get_u8(buf)?;
    if flags >= 32 {
      return Err(format!(
        "circuit_meta: reserved bits set in header flags {flags}"
      ));
    }
    let range_check = match flags & 3 {
      0 => CircuitRangeCheckMode::Auto,
      1 => CircuitRangeCheckMode::SmallTable,
      2 => CircuitRangeCheckMode::PairTable,
      x => {
        return Err(format!("circuit_meta: invalid rangeCheck tag {x}"));
      },
    };
    let auto_inline = (flags & 4) != 0;
    let filter_jp_captures = (flags & 8) != 0;
    let demand_link = (flags & 16) != 0;
    let inline_max_nodes = get_u64(buf)?;
    let aiur_config = get_aiur_config(buf)?;
    let budget = get_budget(buf)?;

    // by_address
    let num_by_addr = check_count(get_u64(buf)?, 33, buf, "byAddress")?;
    let mut by_address: Vec<(Address, CircuitFnSchedule)> =
      Vec::with_capacity(num_by_addr);
    for _ in 0..num_by_addr {
      let addr = get_addr("byAddress", buf)?;
      if let Some((prev, _)) = by_address.last()
        && *prev >= addr
      {
        return Err(
          "circuit_meta: byAddress keys not strictly ascending".to_string(),
        );
      }
      let fs = get_fn_schedule(buf)?;
      by_address.push((addr, fs));
    }

    // by_fun
    let num_by_fun = check_count(get_u64(buf)?, 2, buf, "byFun")?;
    let mut by_fun: Vec<(u64, CircuitFnSchedule)> =
      Vec::with_capacity(num_by_fun);
    for _ in 0..num_by_fun {
      let fid = get_u64(buf)?;
      if let Some((prev, _)) = by_fun.last()
        && *prev >= fid
      {
        return Err(
          "circuit_meta: byFun keys not strictly ascending".to_string(),
        );
      }
      let fs = get_fn_schedule(buf)?;
      by_fun.push((fid, fs));
    }

    // groups
    let num_groups = check_count(get_u64(buf)?, 2, buf, "groups")?;
    let mut groups: Vec<(String, Vec<String>)> = Vec::with_capacity(num_groups);
    for _ in 0..num_groups {
      let gname = get_bin_str("groups.name", buf)?;
      if gname.is_empty() {
        return Err("circuit_meta: group name must be non-empty".to_string());
      }
      if let Some((prev, _)) = groups.last()
        && *prev >= gname
      {
        return Err(
          "circuit_meta: group names not strictly ascending".to_string(),
        );
      }
      let num_chips = check_count(get_u64(buf)?, 1, buf, "groups.chips")?;
      let mut chips = Vec::with_capacity(num_chips);
      for _ in 0..num_chips {
        chips.push(get_bin_str("groups.chip", buf)?);
      }
      groups.push((gname, chips));
    }

    // guesses
    let num_guesses = check_count(get_u64(buf)?, 97, buf, "guesses")?;
    let mut guesses: Vec<CircuitGuessMeta> = Vec::with_capacity(num_guesses);
    for _ in 0..num_guesses {
      let gflags = get_u8(buf)?;
      if gflags >= 4 {
        return Err(format!(
          "circuit_meta: reserved bits set in guess flags {gflags}"
        ));
      }
      let subject = get_addr("guess.subject", buf)?;
      if let Some(prev) = guesses.last()
        && prev.subject >= subject
      {
        return Err(
          "circuit_meta: guess subjects not strictly ascending".to_string(),
        );
      }
      let checker = get_addr("guess.checker", buf)?;
      let theorem_addr = get_addr("guess.theorem", buf)?;
      let comp_addr = if (gflags & 1) != 0 {
        Some(get_addr("guess.comp", buf)?)
      } else {
        None
      };
      let name = if (gflags & 2) != 0 {
        let s = get_bin_str("guess.name", buf)?;
        if s.is_empty() {
          return Err(
            "circuit_meta: guess diagnostic name must be non-empty".to_string(),
          );
        }
        Some(s)
      } else {
        None
      };
      guesses.push(CircuitGuessMeta {
        subject,
        checker,
        theorem_addr,
        comp_addr,
        name,
      });
    }

    Ok(Self {
      range_check,
      auto_inline,
      inline_max_nodes,
      filter_jp_captures,
      demand_link,
      by_address,
      by_fun,
      groups,
      aiur_config,
      budget,
      guesses,
    })
  }

  /// Write the framed §7 circuit-metadata section (`0xE8 0x10 <len> <payload>`).
  pub fn put_section(&self, buf: &mut Vec<u8>) -> Result<(), String> {
    let mut payload = Vec::new();
    self.put_payload(&mut payload)?;
    TagN::put(4, CIRCUIT_META_FLAG, CIRCUIT_META_VARIANT, buf);
    put_len(payload.len(), "section payload", buf)?;
    buf.extend_from_slice(&payload);
    Ok(())
  }

  /// Check whether `buf` begins with the §7 section header (`0xE8 0x10`).
  pub fn peek_has_section(buf: &[u8]) -> bool {
    buf.len() >= 2 && buf[0] == 0xE8 && buf[1] == 0x10
  }

  /// Read one framed §7 circuit-metadata section (`0xE8 0x10 <len> <payload>`),
  /// enforcing exact payload framing.
  pub fn get_section(buf: &mut &[u8]) -> Result<Self, String> {
    let tag = TagN::get(4, buf)?;
    if tag.flag != CIRCUIT_META_FLAG || tag.value != CIRCUIT_META_VARIANT {
      return Err(format!(
        "circuit_meta: expected section tag (0xE, {CIRCUIT_META_VARIANT}), got (0x{:X}, {})",
        tag.flag, tag.value
      ));
    }
    let payload_len_u64 = get_u64(buf)?;
    let payload_len = usize::try_from(payload_len_u64)
      .map_err(|e| format!("circuit_meta: section length overflow: {e}"))?;
    if payload_len > buf.len() {
      return Err(format!(
        "circuit_meta: section length {payload_len} exceeds remaining {} bytes",
        buf.len()
      ));
    }
    let (mut payload, rest) = buf.split_at(payload_len);
    *buf = rest;
    let cm = Self::get_payload(&mut payload)?;
    if !payload.is_empty() {
      return Err(format!(
        "circuit_meta: {} trailing bytes inside section payload",
        payload.len()
      ));
    }
    Ok(cm)
  }

  /// Read the optional §7 circuit-metadata section after §6 (`comms`).
  /// Returns `Ok(None)` when at EOF or when the remaining bytes do not begin
  /// with `0xE8 0x10` (so the caller's trailing-bytes check rejects arbitrary
  /// garbage uniformly).
  pub fn get_opt_section(buf: &mut &[u8]) -> Result<Option<Self>, String> {
    if Self::peek_has_section(buf) {
      Ok(Some(Self::get_section(buf)?))
    } else {
      Ok(None)
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn rep_addr(b: u8) -> Address {
    Address::from_slice(&[b; 64]).unwrap()
  }

  fn golden_meta() -> CircuitMeta {
    CircuitMeta {
      range_check: CircuitRangeCheckMode::PairTable,
      auto_inline: false,
      inline_max_nodes: 64,
      filter_jp_captures: true,
      demand_link: true,
      by_address: vec![
        (
          rep_addr(0x01),
          CircuitFnSchedule {
            inline: CircuitInlinePolicy::Always,
            group: Some("g".to_string()),
            unroll: Some(4),
            lanes: Some(2),
            is_static: true,
            repr: Some(CircuitRepr::Limbs { count: 4, bits: 64 }),
            intrinsic: Some("op".to_string()),
            split_fastpath: true,
            fuel_param: Some("n".to_string()),
            no_fuel: false,
          },
        ),
        (
          rep_addr(0x02),
          CircuitFnSchedule {
            inline: CircuitInlinePolicy::Never,
            group: None,
            unroll: None,
            lanes: None,
            is_static: false,
            repr: Some(CircuitRepr::FlatArray(8)),
            intrinsic: None,
            split_fastpath: false,
            fuel_param: None,
            no_fuel: true,
          },
        ),
      ],
      by_fun: vec![(
        0,
        CircuitFnSchedule {
          inline: CircuitInlinePolicy::Never,
          ..CircuitFnSchedule::default()
        },
      )],
      groups: vec![("g".to_string(), vec!["c0".to_string()])],
      aiur_config: CircuitAiurConfig {
        max_degree: 4,
        share_auxiliaries: true,
        eliminate_selectors: false,
        propagate_scopes: true,
        simplify_constraints: true,
        propagate_values: false,
        merge_lookups: true,
        deduplicate: true,
      },
      budget: CircuitBudget {
        max_chips: Some(16),
        max_columns: None,
        max_calls_per_chip: Some(64),
        max_memory_per_chip: None,
        max_total_columns: Some(200),
      },
      guesses: vec![CircuitGuessMeta {
        subject: rep_addr(0x10),
        checker: rep_addr(0x20),
        theorem_addr: rep_addr(0x30),
        comp_addr: Some(rep_addr(0x40)),
        name: Some("f".to_string()),
      }],
    }
  }

  fn expected_golden_section_bytes() -> Vec<u8> {
    let mut out = Vec::new();
    // Outer §7 header: TagN(4, 0xE, 24) + TagN0(427) = [0x81, 0x2B] (128 + 1*256 + 43 = 427)
    out.extend_from_slice(&[0xE8, 0x10, 0x81, 0x2B]);
    // Header + aiurConfig + budget
    out.extend_from_slice(&[
      0x01, // version = 1
      0x1A, // rangeCheck=pairTable(2) | filterJp(8) | demandLink(16)
      0x40, // inlineMaxNodes = 64
      0x04, 0x6D, // aiurConfig: maxDegree=4, bits=0x6D
      0x15, 0x10, 0x40, 0x80,
      0x48, // budget: chips=16, calls=64, totalCols=200
    ]);
    // byAddress (2 entries)
    out.push(0x02);
    out.extend_from_slice(&[0x01; 64]);
    out.extend_from_slice(&[
      0x83, 0x7D, // mask = 1021
      0x01, b'g', // group = "g"
      0x04, // unroll = 4
      0x02, // lanes = 2
      0x03, 0x04, 0x40, // repr = Limbs(4, 64)
      0x02, b'o', b'p', // intrinsic = "op"
      0x01, b'n', // fuelParam = "n"
    ]);
    out.extend_from_slice(&[0x02; 64]);
    out.extend_from_slice(&[
      0x83, 0xC2, // mask = 1090
      0x04, 0x08, // repr = FlatArray(8)
    ]);
    // byFun (1 entry)
    out.extend_from_slice(&[0x01, 0x00, 0x02]);
    // groups (1 entry)
    out.extend_from_slice(&[0x01, 0x01, b'g', 0x01, 0x02, b'c', b'0']);
    // guesses (1 entry)
    out.extend_from_slice(&[0x01, 0x03]);
    out.extend_from_slice(&[0x10; 64]);
    out.extend_from_slice(&[0x20; 64]);
    out.extend_from_slice(&[0x30; 64]);
    out.extend_from_slice(&[0x40; 64]);
    out.extend_from_slice(&[0x01, b'f']);
    out
  }

  #[test]
  fn golden_section_bytes_exact() {
    let cm = golden_meta();
    let mut buf = Vec::new();
    cm.put_section(&mut buf).unwrap();
    let expected = expected_golden_section_bytes();
    assert_eq!(expected.len(), 431);
    assert_eq!(
      buf, expected,
      "§7 wire bytes must match cross-language golden vector"
    );
    let mut slice: &[u8] = &buf;
    let decoded = CircuitMeta::get_opt_section(&mut slice).unwrap().unwrap();
    assert!(slice.is_empty());
    assert_eq!(decoded, cm);
  }

  #[test]
  fn default_meta_roundtrip() {
    let cm = CircuitMeta::default();
    assert!(cm.is_default());
    let mut buf = Vec::new();
    cm.put_section(&mut buf).unwrap();
    let mut slice: &[u8] = &buf;
    let decoded = CircuitMeta::get_section(&mut slice).unwrap();
    assert!(slice.is_empty());
    assert_eq!(decoded, cm);
  }

  #[test]
  fn writer_canonicalizes_and_rejects_duplicates() {
    let mut cm = golden_meta();
    cm.by_address.reverse();
    let mut buf = Vec::new();
    cm.put_section(&mut buf).unwrap();
    assert_eq!(buf, expected_golden_section_bytes());

    let mut dup = golden_meta();
    dup.by_address.push(dup.by_address[0].clone());
    assert!(dup.put_section(&mut Vec::new()).is_err());

    let mut dup_guess = golden_meta();
    dup_guess.guesses.push(dup_guess.guesses[0].clone());
    assert!(dup_guess.put_section(&mut Vec::new()).is_err());
  }

  #[test]
  fn rejects_malformed_sections() {
    let good = expected_golden_section_bytes();

    // Unsupported version
    let mut bad_ver = good.clone();
    bad_ver[4] = 2;
    assert!(CircuitMeta::get_section(&mut bad_ver.as_slice()).is_err());

    // Reserved header flags bit
    let mut bad_flags = good.clone();
    bad_flags[5] = 0x20;
    assert!(CircuitMeta::get_section(&mut bad_flags.as_slice()).is_err());

    // Invalid rangeCheck = 3
    let mut bad_rc = good.clone();
    bad_rc[5] = 0x03;
    assert!(CircuitMeta::get_section(&mut bad_rc.as_slice()).is_err());

    // Reserved aiurConfig bit (0x80)
    let mut bad_aiur = good.clone();
    bad_aiur[8] = 0x80;
    assert!(CircuitMeta::get_section(&mut bad_aiur.as_slice()).is_err());

    // Reserved budget mask bit (0x20)
    let mut bad_budget = good.clone();
    bad_budget[9] = 0x20;
    assert!(CircuitMeta::get_section(&mut bad_budget.as_slice()).is_err());

    // Truncated payload
    assert!(CircuitMeta::get_section(&mut &good[..good.len() - 1]).is_err());

    // Trailing byte inside framed payload length
    let mut padded = Vec::new();
    TagN::put(4, CIRCUIT_META_FLAG, CIRCUIT_META_VARIANT, &mut padded);
    let inner = &good[4..];
    put_u64(u64::try_from(inner.len() + 1).unwrap(), &mut padded);
    padded.extend_from_slice(inner);
    padded.push(0x00);
    assert!(CircuitMeta::get_section(&mut padded.as_slice()).is_err());

    // fuelParam + noFuel conflict rejected by writer and reader
    let mut conflict = CircuitMeta::default();
    conflict.by_address.push((
      rep_addr(0x01),
      CircuitFnSchedule {
        fuel_param: Some("n".to_string()),
        no_fuel: true,
        ..CircuitFnSchedule::default()
      },
    ));
    assert!(conflict.put_section(&mut Vec::new()).is_err());
  }

  #[cfg(not(target_arch = "riscv64"))]
  #[test]
  fn env_roundtrip_preserves_merkle_root_and_readers() {
    use crate::constant::{Constant, ConstantInfo, DefKind, Definition};
    use crate::env::Env;
    use crate::expr::Expr;
    use ix_common::env::DefinitionSafety;
    use rustc_hash::FxHashSet;

    let c1 = Constant::new(ConstantInfo::Defn(Definition {
      kind: DefKind::Definition,
      safety: DefinitionSafety::Safe,
      asserts: Default::default(),
      lvls: 0,
      typ: Expr::sort(0),
      value: Expr::var(0),
    }));
    let (a1, _) = c1.commit();

    let env_plain = Env::new();
    env_plain.store_const(a1.clone(), c1.clone());
    let mut plain_bytes = Vec::new();
    env_plain.put(&mut plain_bytes).unwrap();

    let mut env_meta = Env::new();
    env_meta.store_const(a1.clone(), c1);
    let mut cm = golden_meta();
    cm.by_address[0].0 = a1.clone();
    cm.by_address.sort_by(|a, b| a.0.cmp(&b.0));
    env_meta.circuit_meta = Some(cm.clone());

    let mut meta_bytes = Vec::new();
    env_meta.put(&mut meta_bytes).unwrap();

    // Header + §1..§6 prefix is byte-for-byte identical, including Merkle root!
    assert_eq!(&meta_bytes[..plain_bytes.len()], plain_bytes.as_slice());
    assert_eq!(&meta_bytes[1..33], &plain_bytes[1..33]);

    // Env::put_file produces byte-identical output to Env::put
    let tmp = std::env::temp_dir()
      .join(format!("ixon_circuit_meta_test_{}.ixe", std::process::id()));
    let written = env_meta.put_file(&tmp).unwrap();
    let file_bytes = std::fs::read(&tmp).unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert_eq!(written, u64::try_from(meta_bytes.len()).unwrap());
    assert_eq!(file_bytes, meta_bytes);

    // Env::get
    let dec = Env::get(&mut meta_bytes.as_slice()).unwrap();
    assert_eq!(dec.circuit_meta.as_ref(), Some(&cm));

    // Env::get_demoted_named
    let dec_demoted =
      Env::get_demoted_named(&mut meta_bytes.as_slice()).unwrap();
    assert_eq!(dec_demoted.circuit_meta.as_ref(), Some(&cm));

    // Env::parse_lazy_index + Env::from_lazy_index
    let (idx, names) = Env::parse_lazy_index_with_names(&meta_bytes).unwrap();
    assert_eq!(idx.circuit_meta.as_ref(), Some(&cm));
    let dec_lazy = Env::from_lazy_index(&idx, &meta_bytes).unwrap();
    assert_eq!(dec_lazy.circuit_meta.as_ref(), Some(&cm));

    // Env::get_anon still succeeds and ignores §4..§7
    let dec_anon = Env::get_anon(&mut meta_bytes.as_slice()).unwrap();
    assert!(dec_anon.circuit_meta.is_none());
    assert_eq!(dec_anon.const_count(), 1);

    // prune_to_closure matches prune_to_closure_streaming byte-for-byte
    let assumed = FxHashSet::default();
    let pruned_full = dec.prune_to_closure(&a1, &assumed).unwrap();
    let pruned_stream = dec_lazy
      .prune_to_closure_streaming(&idx, &meta_bytes, &names, &a1, &assumed)
      .unwrap();
    let mut b_full = Vec::new();
    let mut b_stream = Vec::new();
    pruned_full.put(&mut b_full).unwrap();
    pruned_stream.put(&mut b_stream).unwrap();
    assert_eq!(b_full, b_stream);
    let pruned_cm = pruned_full.circuit_meta.as_ref().unwrap();
    assert_eq!(pruned_cm.by_address.len(), 1);
    assert_eq!(pruned_cm.by_address[0].0, a1);
    assert!(pruned_cm.guesses.is_empty());
  }
}
