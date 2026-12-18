//! Self-contained Channel-8 lazy-assumed demand extraction for compiled `IxVM`.
//!
//! Extracts the exact set of assumed constants demanded by compiled `IxCK`
//! (`CoreFinal`) directly from one eager execution of the compiled `IxVM`
//! artifact — with **zero** dependency on hand-written `IxVM`, zero `.ixlazy`
//! sidecars, zero circuit/VK changes, and zero TCB expansion.
//!
//! ## How it works
//! 1. [`FinalTrieLocator::locate`] inspects the compiled `aiur::Program`'s
//!    static call graph starting from the linked intrinsic
//!    `"BytesPrim::byte_crumbs4"` to locate `Ix.Kernel.AddrTrie.findGo`,
//!    `Ix.Kernel.KeyTrie.find?`, and `Ix.Kernel.RoleTrie.findGo` without
//!    hardcoding any `Prog::f<fid>` numbers or enum tag orderings. Hand-written
//!    `IxVM`, recursive verifier, and aggregation programs lack
//!    `"BytesPrim::byte_crumbs4"`, so `locate` returns `None` cleanly.
//! 2. [`FinalTrieLocator::extract_needed_assumed`] scans the recorded query
//!    table of `KeyTrie.find?` on the shard-wide immutable `FinalTrie` pointer
//!    (plus checker overlays when an owned inductive is checked) and subtracts
//!    the exact `advanceAssumedListFinal` baseline lookup counts (`indexedFind?`,
//!    `slotAdvance?`, `addedNoBackAuxOneIdx`, `addedRecCtorsOkIdx`). Any
//!    constant exceeding its baseline was actually queried by compiled `IxCK`.
//! 3. [`close_compiled_demanded`] is a pure, standalone structural closure over
//!    `ixon::Env` (owned blocks, projection owners, `Prop`-struct field sorts,
//!    recursor major inductives, and modeled-inductive dependencies), kept
//!    isolated from `aiur` execution details so it can be mirrored directly in
//!    pure Lean (`Ix/IxVM/DemandTrace.lean`) for future native compilation.

use aiur::{
  DemandExecution, DemandPlan, Execution,
  bytecode::{CheckedProgram, Enum, Instruction, Type},
  field::FieldBackend,
  memory::Memory,
  query::QueryMap,
};
use ix_common::{address::Address, env::DefinitionSafety};
use ixon::{
  constant::{
    BinderNode, Constant, ConstantInfo, DefKind, Definition, Inductive,
    MutConst, Recursor, defn_proj_address,
  },
  expr::Expr,
  lazy::LazyConstant,
  model_advice::carries_model,
  role_table::{Evidence, Role, RoleTable},
  shard_claim::check_block,
  univ::Univ,
};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{HashMap, HashSet};

/// Env-var toggle for automatic self-contained Channel-8 demand pre-pass in
/// `ix prove --aggregate` and single-leaf `tools` runs. Enabled by default for
/// compiled `IxVM` artifacts (`FinalTrieLocator::locate == Some`); set
/// `IX_LAZY_ASSUMED_AUTO=0` to disable.
pub const AUTO_LAZY_ASSUMED_ENV: &str = "IX_LAZY_ASSUMED_AUTO";

/// Returns `true` unless `IX_LAZY_ASSUMED_AUTO` is explicitly `"0"`.
pub fn auto_lazy_assumed_enabled() -> bool {
  std::env::var(AUTO_LAZY_ASSUMED_ENV).ok().as_deref() != Some("0")
}

/// Env-var toggle for untrusted fast Pass-1 demand mode (native BLAKE3 /
/// codec / bytes / IO fast paths + minimal query/ROM records).
///
/// Values:
/// - unset or `"auto"`: enabled on genuinely sparse claims (`owned /
///   scope_constants < AUTO_FAST_DEMAND_MAX_OWNED_PCT`%, e.g. `20..=153+`
///   shards and Mathlib), while dense/medium claims (`>= 20%` owned, e.g. 1–9
///   shard `Init+Std` where `85%–100%` of installed constants remain closed)
///   run 1-pass sound eager execution directly to avoid paying a second full
///   pass;
/// - `"0"` / `"false"` / `"off"`: disabled everywhere (full eager Pass 1);
/// - `"1"` / `"true"` / `"force"`: explicitly enabled everywhere regardless of
///   claim density.
pub const FAST_DEMAND_ENV: &str = "IX_FAST_DEMAND";

/// Maximum `owned / scope_constants` percentage (exclusive) for which
/// [`FastDemandMode::Auto`] selects 2-pass untrusted fast-demand + sound
/// re-execution over 1-pass sound eager execution.
///
/// Empirically calibrated against Blackwell `Init+Std` and 31-shard `Mathlib`
/// A/B runs after native executor optimizations:
/// - `1..=9` shard `Init+Std` (`owned / scope ≈ 24%..100%`) and `24..=31` shard
///   `Mathlib` (`owned / scope ≈ 12%..94%`, where `72%..97%` of installed
///   constants remain closed after structural closure): 1-pass sound eager
///   avoids paying a second full native execution pass (`-28 CPU-m` and
///   `-5m 52s` wall clock on 31-shard `Mathlib` for only `+5%` GPU cells);
/// - ultra-sparse `50..=153+` shards (`owned / scope ≈ 1%..9%`): 2-pass fast
///   demand cuts Pass-1 RAM ~45% and prunes substantial assumed-constant
///   overhead.
pub const AUTO_FAST_DEMAND_MAX_OWNED_PCT: usize = 10;

/// Maximum `closed / installed` percentage (exclusive) below which a completed
/// 1-pass sound eager execution is discarded and re-executed with the pruned
/// Channel-8 assumed set.
///
/// Re-executing from scratch after a sound eager pass has already finished
/// doubles CPU execution time and holds an executor slot for another full pass.
/// On 31-shard `Mathlib`, claims closing `72%..75%` of installed constants
/// spent `+450s` re-executing (causing `3.2 min` of downstream GPU starvation)
/// to prune `< 8%` of trace cells. Only discarding the completed eager record
/// when pruning removes more than half of installed constants (`< 50%` closed)
/// preserves aggressive pruning on ultra-sparse shards without double-executing
/// medium-density claims.
pub const EAGER_REEXEC_MAX_CLOSED_PCT: usize = 50;

/// Parsed [`FAST_DEMAND_ENV`] mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FastDemandMode {
  Disabled,
  Auto,
  Force,
}

impl FastDemandMode {
  pub fn parse(raw: Option<&str>) -> Self {
    match raw {
      Some("0" | "false" | "FALSE" | "off" | "OFF") => Self::Disabled,
      Some("1" | "true" | "TRUE" | "force" | "FORCE") => Self::Force,
      _ => Self::Auto,
    }
  }

  pub fn enabled_for_executor(self, _is_native: bool) -> bool {
    match self {
      Self::Disabled => false,
      Self::Auto | Self::Force => true,
    }
  }

  /// Returns whether fast Pass-1 demand execution should run for a claim owning
  /// `owned_count` constants out of `scope_constants` total constants in its
  /// advice scope (`CONSTANT_CHANNEL`).
  pub fn enabled_for_claim(
    self,
    is_native: bool,
    owned_count: usize,
    scope_constants: usize,
  ) -> bool {
    match self {
      Self::Disabled => false,
      Self::Force => true,
      Self::Auto => {
        self.enabled_for_executor(is_native)
          && scope_constants > 0
          && owned_count.saturating_mul(100)
            < scope_constants.saturating_mul(AUTO_FAST_DEMAND_MAX_OWNED_PCT)
      },
    }
  }
}

/// Active [`FAST_DEMAND_ENV`] mode from the process environment.
pub fn fast_demand_mode() -> FastDemandMode {
  FastDemandMode::parse(std::env::var(FAST_DEMAND_ENV).ok().as_deref())
}

/// Returns whether untrusted fast Pass-1 demand execution should run for an
/// executor whose native-kernel status is `is_native`.
pub fn fast_demand_for_executor(is_native: bool) -> bool {
  fast_demand_mode().enabled_for_executor(is_native)
}

/// Returns whether untrusted fast Pass-1 demand execution should run for a
/// claim with `owned_count` owned constants and `scope_constants` total
/// constants in its advice scope.
pub fn fast_demand_for_claim(
  is_native: bool,
  owned_count: usize,
  scope_constants: usize,
) -> bool {
  fast_demand_mode().enabled_for_claim(is_native, owned_count, scope_constants)
}

/// Returns `true` for interpreter-only callers (`fft-compare`) unless
/// `IX_FAST_DEMAND` disables fast demand.
pub fn fast_demand_enabled() -> bool {
  fast_demand_for_executor(false)
}

/// Env-var enabling concise fast-demand intercept/eviction/profile diagnostics
/// on `stderr` (`IX_DEMAND_STATS=1`).
pub const DEMAND_STATS_ENV: &str = "IX_DEMAND_STATS";

/// Returns `true` when `IX_DEMAND_STATS` or `IX_DEMAND_PROFILE` is enabled.
pub fn demand_stats_enabled() -> bool {
  matches!(
    std::env::var(DEMAND_STATS_ENV).ok().as_deref(),
    Some("1" | "true" | "TRUE")
  ) || matches!(
    std::env::var("IX_DEMAND_PROFILE").ok().as_deref(),
    Some("1" | "true" | "TRUE")
  )
}

/// Env-var toggle asserting bit-identical `needed` parity between fast Pass-1
/// demand execution and full eager Pass 1 (`IX_VERIFY_FAST_DEMAND=1`).
pub const VERIFY_FAST_DEMAND_ENV: &str = "IX_VERIFY_FAST_DEMAND";

/// Returns `true` when `IX_VERIFY_FAST_DEMAND` is set to `"1"` or `"true"`.
pub fn verify_fast_demand_enabled() -> bool {
  matches!(
    std::env::var(VERIFY_FAST_DEMAND_ENV).ok().as_deref(),
    Some("1" | "true" | "TRUE")
  )
}

/// Verify bit-identical parity between a fast Pass-1 demand extract and a
/// full eager Pass-1 demand extract.
pub fn verify_demand_parity(
  fast: &DemandExtract,
  eager: &DemandExtract,
) -> Result<(), String> {
  if fast.needed == eager.needed
    && fast.demanded_raw == eager.demanded_raw
    && fast.installed_count == eager.installed_count
    && fast.final_lookups == eager.final_lookups
    && fast.overlay_hits == eager.overlay_hits
  {
    return Ok(());
  }
  let only_fast = fast.needed.difference(&eager.needed).count();
  let only_eager = eager.needed.difference(&fast.needed).count();
  Err(format!(
    "fast-demand parity mismatch: needed(fast={}, eager={}, only_fast={only_fast}, only_eager={only_eager}), \
     demanded_raw(fast={}, eager={}), installed(fast={}, eager={}), \
     final_lookups(fast={}, eager={}), overlay_hits(fast={}, eager={})",
    fast.needed.len(),
    eager.needed.len(),
    fast.demanded_raw,
    eager.demanded_raw,
    fast.installed_count,
    eager.installed_count,
    fast.final_lookups,
    eager.final_lookups,
    fast.overlay_hits,
    eager.overlay_hits,
  ))
}

/// Decoded role-table bidirectional maps from `env.role_binding` (at most 108
/// roles; takes `< 0.1 ms`).
#[derive(Clone, Debug, Default)]
pub struct RoleMaps {
  pub role_by_addr: HashMap<[u8; 32], Role>,
  pub addr_by_role: HashMap<Role, [u8; 32]>,
  pub ev_proofs_by_role: HashMap<Role, Vec<[u8; 32]>>,
}

impl RoleMaps {
  pub fn extract(env: &ixon::Env) -> Self {
    let mut role_by_addr = HashMap::new();
    let mut addr_by_role = HashMap::new();
    let mut ev_proofs_by_role: HashMap<Role, Vec<[u8; 32]>> = HashMap::new();
    if let Some(binding) = &env.role_binding
      && let Ok(table) = RoleTable::from_bytes(&binding.bytes)
    {
      for (role, addr) in &table.bound {
        let raw = *addr.as_bytes();
        role_by_addr.insert(raw, *role);
        addr_by_role.insert(*role, raw);
      }
      for (role, entries) in &table.evidence {
        let proofs: Vec<[u8; 32]> = entries
          .iter()
          .filter_map(|entry| match entry {
            Evidence::Proof(addr) => Some(*addr.as_bytes()),
            Evidence::DefEq => None,
          })
          .collect();
        if !proofs.is_empty() {
          ev_proofs_by_role.insert(*role, proofs);
        }
      }
    }
    Self { role_by_addr, addr_by_role, ev_proofs_by_role }
  }
}

/// Summary returned by [`FinalTrieLocator::extract_needed_assumed`].
#[derive(Clone, Debug)]
pub struct DemandExtract {
  /// Closed Channel-8 allowlist ready for `ixvm::prepare_advice_with_shared_and_lazy`.
  pub needed: HashSet<[u8; 32]>,
  /// Distinct assumed/owned constants strictly demanded by compiled `IxCK`
  /// before structural closure.
  pub demanded_raw: usize,
  /// Total distinct base constants installed in `FinalTrie` during the eager run.
  pub installed_count: usize,
  /// Total multiplicity of `KeyTrie.find?` calls on the shard-wide `FinalTrie`.
  pub final_lookups: u64,
  /// Additional constants surfaced from checker overlay tries (owned inductives).
  pub overlay_hits: usize,
}

/// Result of checking a completed 1-pass sound eager execution for Channel-8
/// pruning eligibility (`closed_count < max_closed_pct% * installed_count`).
#[derive(Clone, Debug)]
pub enum EagerExtractOutcome {
  /// A provable lower bound on closed constants (`(demanded_raw ∪ owned).len()`)
  /// already meets or exceeds `max_closed_pct%` of `installed_count`, so
  /// discarding the completed sound eager record is impossible.
  KeepEager {
    demanded_raw: usize,
    installed_count: usize,
    lower_bound_closed: usize,
  },
  /// Prunable candidate: full closed allowlist was computed.
  Prunable(DemandExtract),
}

/// One matched `(KeyTrie.find?, RoleTrie.findGo)` specialization handle.
#[derive(Clone, Debug)]
struct KeyTrieHandle {
  key_find_fn: usize,
  role_find_fn: usize,
  key_find_prefix_width: usize,
  key_find_trie_ty: Type,
  key_find_key_ty: Type,
  key_find_result_ty: Type,
  key_find_trie_width: usize,
  key_find_key_width: usize,
  role_find_idx_ty: Type,
  role_find_role_ty: Type,
  role_find_trie_ty: Type,
  role_find_idx_width: usize,
  role_find_role_width: usize,
  role_find_trie_width: usize,
}

/// Structural handles into a compiled `--params-entry` (`PureVerify`) program's
/// fail-closed `Store` collector loops.
///
/// All located targets are self-recursive (never inlined by `--inline-fuse`)
/// and identified solely by their `Store` / `LoadedEnv` / `ConstTrie` type
/// shapes without hardcoding any `Prog::f<fid>` indices or enum tag orders.
#[derive(Clone, Debug)]
struct PureVerifyStoreHandle {
  /// `LoadedEnv` type (contains `consts : ConstTrie` and `blobs : BlobTrie`).
  loaded_env_ty: Type,
  /// `ConstTrie` type (`empty | leaf | branch | bucket`).
  const_trie_ty: Type,
  /// `PureVerify.collectOwnedSetEnvStoreFuel`: returns
  /// `Option (AddrNatTrie × LoadedEnv)`. Its output `st.consts` captures every
  /// constant read by `collectOwnedSetEnvStoreFuel`, `loadOneEvConstStore`,
  /// `loadModelAdviceStore`, and `preloadIndRefsStore`.
  collect_owned_fn: Option<(usize, Type)>,
  /// `PureVerify.verifyModelWitnessesStore`: returns
  /// `Option (AddrNatTrie × ConstTrie)`. Its output `consts` captures every
  /// constant read by `verifyPromotedBlockStore`,
  /// `verifyOneModelWitnessStore`, `walkModelDepPathAuxStore`,
  /// `recMatchesBlockStore`, and `loadConstForWitStore`.
  verify_witnesses_fn: Option<(usize, Type)>,
  /// `PureVerify.preloadBlockRefsStore`: `(Store, LoadedEnv, List DigestWords)
  /// -> LoadedEnv`. Every `Cons(head, _)` in its `List DigestWords` parameter
  /// is a constant preloaded for `blockIsModeledWithPreloadStore`.
  preload_block_refs_fn: Option<(usize, usize, Type, usize)>,
}

/// Structural handles into a compiled `IxVM` program's `KeyTrie.find?`,
/// `AddrTrie.findGo`, `RoleTrie.findGo`, and (for `--params-entry` `PureVerify`
/// artifacts) `Store` collector tables.
///
/// Polymorphic specialization can emit multiple `(KeyTrie.find?, RoleTrie.findGo)`
/// copies (e.g. a generic copy alongside a monomorphized copy). Non-`Unit`
/// `FinalTrie` handles are retained and aggregated in
/// [`Self::extract_needed_assumed`].
#[derive(Clone, Debug)]
pub struct FinalTrieLocator {
  handles: Vec<KeyTrieHandle>,
  pure_verify_store: Option<PureVerifyStoreHandle>,
  enums: Vec<Enum>,
  enum_index: FxHashMap<String, usize>,
  enum_widths: Vec<usize>,
  demand_plan: DemandPlan,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum RootKey {
  Id([u8; 32]),
  Role(u8),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum DecodedKey {
  Id([u8; 32]),
  Role(u8),
  Aux { base: Box<DecodedKey>, derived: Option<(u64, Option<u64>)> },
}

impl DecodedKey {
  fn root(&self) -> RootKey {
    match self {
      Self::Id(raw) => RootKey::Id(*raw),
      Self::Role(r) => RootKey::Role(*r),
      Self::Aux { base, .. } => base.root(),
    }
  }
}

fn is_helper_fn_name(name: &str) -> bool {
  name.contains("::j") || name.ends_with("_slow")
}

fn compute_enum_widths(
  enums: &[Enum],
) -> (FxHashMap<String, usize>, Vec<usize>) {
  let enum_index: FxHashMap<String, usize> =
    enums.iter().enumerate().map(|(i, e)| (e.name.clone(), i)).collect();
  let mut widths = vec![0usize; enums.len()];
  let field_width = |ty: &Type, widths: &[usize]| -> usize {
    fn go(
      ty: &Type,
      idx: &FxHashMap<String, usize>,
      widths: &[usize],
    ) -> usize {
      match ty {
        Type::Field | Type::Ptr { .. } => 1,
        Type::Tuple { items } => items.iter().map(|t| go(t, idx, widths)).sum(),
        Type::Enum { name } => idx.get(name).map_or(1, |&i| widths[i]),
      }
    }
    go(ty, &enum_index, widths)
  };
  for _ in 0..enums.len().max(1) + 2 {
    let mut changed = false;
    for (i, e) in enums.iter().enumerate() {
      let payload = e
        .constructors
        .iter()
        .map(|c| {
          c.fields.iter().map(|t| field_width(t, &widths)).sum::<usize>()
        })
        .max()
        .unwrap_or(0);
      let w = payload + usize::from(e.constructors.len() > 1);
      if widths[i] != w {
        widths[i] = w;
        changed = true;
      }
    }
    if !changed {
      break;
    }
  }
  (enum_index, widths)
}

fn type_width_with(
  ty: &Type,
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> usize {
  match ty {
    Type::Field | Type::Ptr { .. } => 1,
    Type::Tuple { items } => {
      items.iter().map(|t| type_width_with(t, enum_index, enum_widths)).sum()
    },
    Type::Enum { name } => enum_index.get(name).map_or(1, |&i| enum_widths[i]),
  }
}

/// Maximum live payload width across constructors of an `Option`-like result
/// type. Returns `0` for `Option Unit` (whose `some` payload is 0-width `Unit`,
/// or a tag-only `Field`) and `>= 1` for `Option (Nat × ConstantInfo)` / boxed
/// payloads.
fn option_some_payload_width<'a>(
  mut ty: &'a Type,
  enums: &'a [Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> usize {
  for _ in 0..16 {
    match ty {
      Type::Ptr { target } => ty = target.as_ref(),
      Type::Tuple { items } => {
        let mut live = items
          .iter()
          .filter(|t| type_width_with(t, enum_index, enum_widths) > 0);
        match (live.next(), live.next()) {
          (Some(only), None) => ty = only,
          _ => return type_width_with(ty, enum_index, enum_widths),
        }
      },
      Type::Enum { name } => {
        let Some(&idx) = enum_index.get(name) else {
          return 1;
        };
        let def = &enums[idx];
        if def.constructors.len() == 1 {
          let mut live = def.constructors[0]
            .fields
            .iter()
            .filter(|t| type_width_with(t, enum_index, enum_widths) > 0);
          match (live.next(), live.next()) {
            (Some(only), None) => ty = only,
            _ => {
              return def.constructors[0]
                .fields
                .iter()
                .map(|t| type_width_with(t, enum_index, enum_widths))
                .sum();
            },
          }
        } else {
          return def
            .constructors
            .iter()
            .map(|c| {
              c.fields
                .iter()
                .map(|t| type_width_with(t, enum_index, enum_widths))
                .sum::<usize>()
            })
            .max()
            .unwrap_or(0);
        }
      },
      Type::Field => return 0,
    }
  }
  type_width_with(ty, enum_index, enum_widths)
}

/// Ascend from a lifted join-point (`Prog::j*`) or `*_slow` helper to its
/// owning top-level function(s).
fn owning_parents<W>(
  functions: &[aiur::bytecode::Function<W>],
  callers: &[Vec<usize>],
  start: usize,
) -> Vec<usize> {
  let mut out = Vec::new();
  let mut visited = FxHashSet::default();
  let mut stack = vec![start];
  while let Some(f) = stack.pop() {
    if !visited.insert(f) {
      continue;
    }
    if !is_helper_fn_name(&functions[f].name) {
      out.push(f);
      continue;
    }
    for &c in &callers[f] {
      if c != f {
        stack.push(c);
      }
    }
  }
  out.sort_unstable();
  out.dedup();
  out
}

/// True iff `f` can reach itself via a non-empty path through `f` and its own
/// lifted helpers (`Prog::j*` / `*_slow`).
fn is_self_recursive<W>(
  functions: &[aiur::bytecode::Function<W>],
  callees: &[Vec<usize>],
  f: usize,
) -> bool {
  let mut visited = FxHashSet::default();
  let mut stack = Vec::new();
  for &c in &callees[f] {
    if c == f {
      return true;
    }
    if is_helper_fn_name(&functions[c].name) {
      stack.push(c);
    }
  }
  while let Some(cur) = stack.pop() {
    if !visited.insert(cur) {
      continue;
    }
    for &c in &callees[cur] {
      if c == f {
        return true;
      }
      if is_helper_fn_name(&functions[c].name) {
        stack.push(c);
      }
    }
  }
  false
}

/// All non-helper functions directly called by `f` or its lifted helpers.
fn direct_callees_through_helpers<W>(
  functions: &[aiur::bytecode::Function<W>],
  callees: &[Vec<usize>],
  f: usize,
) -> Vec<usize> {
  let mut out = Vec::new();
  let mut visited = FxHashSet::default();
  let mut stack = vec![f];
  while let Some(cur) = stack.pop() {
    if !visited.insert(cur) {
      continue;
    }
    for &c in &callees[cur] {
      if is_helper_fn_name(&functions[c].name) {
        stack.push(c);
      } else {
        out.push(c);
      }
    }
  }
  out.sort_unstable();
  out.dedup();
  out
}

fn strip_ptr(mut ty: &Type) -> &Type {
  for _ in 0..8 {
    match ty {
      Type::Ptr { target } => ty = target.as_ref(),
      _ => break,
    }
  }
  ty
}

fn unwrap_single_wrappers_with<'a>(
  mut ty: &'a Type,
  enums: &'a [Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> &'a Type {
  for _ in 0..16 {
    match ty {
      Type::Ptr { target } => ty = target.as_ref(),
      Type::Tuple { items } => {
        let mut live = items
          .iter()
          .filter(|t| type_width_with(t, enum_index, enum_widths) > 0);
        match (live.next(), live.next()) {
          (Some(only), None) => ty = only,
          _ => break,
        }
      },
      Type::Enum { name } => {
        let Some(&idx) = enum_index.get(name) else {
          break;
        };
        let def = &enums[idx];
        if def.constructors.len() != 1 {
          break;
        }
        let mut live = def.constructors[0]
          .fields
          .iter()
          .filter(|t| type_width_with(t, enum_index, enum_widths) > 0);
        match (live.next(), live.next()) {
          (Some(only), None) => ty = only,
          _ => break,
        }
      },
      Type::Field => break,
    }
  }
  ty
}

fn struct_live_fields_with<'a>(
  ty: &'a Type,
  enums: &'a [Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> Option<Vec<&'a Type>> {
  let core = unwrap_single_wrappers_with(ty, enums, enum_index, enum_widths);
  match core {
    Type::Tuple { items } => Some(
      items
        .iter()
        .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
        .collect(),
    ),
    Type::Enum { name } => {
      let def = enums.get(*enum_index.get(name)?)?;
      if def.constructors.len() != 1 {
        return None;
      }
      Some(
        def.constructors[0]
          .fields
          .iter()
          .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
          .collect(),
      )
    },
    _ => None,
  }
}

fn is_scalar_nat_ty_with(
  ty: &Type,
  enums: &[Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> bool {
  let core = unwrap_single_wrappers_with(ty, enums, enum_index, enum_widths);
  match core {
    Type::Field => true,
    Type::Enum { name } => {
      let Some(def) = enum_index.get(name).and_then(|&i| enums.get(i)) else {
        return false;
      };
      // Accepts `BigNat` (`small(Field) | big(Ptr)`) or Peano `Nat` (`zero | succ`).
      def.constructors.len() == 2
        && def.constructors.iter().all(|c| {
          c.fields
            .iter()
            .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
            .count()
            <= 1
        })
        && def.constructors.iter().any(|c| {
          let mut live = c
            .fields
            .iter()
            .filter(|t| type_width_with(t, enum_index, enum_widths) > 0);
          matches!((live.next(), live.next()), (None | Some(Type::Field), None))
        })
    },
    _ => false,
  }
}

fn is_nat_val_ty_with(
  ty: &Type,
  enums: &[Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> bool {
  if is_scalar_nat_ty_with(ty, enums, enum_index, enum_widths) {
    return true;
  }
  // Compiled IxCCAiur `BigNat` (`Lists::Node<[field; k]>`): a 2-ctor recursive
  // list whose element is a fixed-width tuple of `Field`s (`k >= 2`).
  let core = strip_ptr(ty);
  let Type::Enum { name } = core else {
    return false;
  };
  let Some(def) = enum_index.get(name).and_then(|&i| enums.get(i)) else {
    return false;
  };
  if def.constructors.len() != 2 {
    return false;
  }
  let mut has_nil = false;
  let mut has_cons = false;
  for ctor in &def.constructors {
    let live: Vec<&Type> = ctor
      .fields
      .iter()
      .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
      .collect();
    match live.as_slice() {
      [] => has_nil = true,
      [head, tail] if strip_ptr(tail) == core => {
        if let Type::Tuple { items } = strip_ptr(head)
          && items.len() >= 2
          && items.iter().all(|it| matches!(it, Type::Field))
        {
          has_cons = true;
        }
      },
      _ => {},
    }
  }
  has_nil && has_cons
}

fn is_digest_words_ty_with(
  ty: &Type,
  enums: &[Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> bool {
  let Some(fields) =
    struct_live_fields_with(ty, enums, enum_index, enum_widths)
  else {
    return false;
  };
  fields.len() == 8
    && fields
      .iter()
      .all(|f| is_scalar_nat_ty_with(f, enums, enum_index, enum_widths))
}

/// If `ty` is a 4-constructor `DigestWords`-keyed radix trie (`empty`,
/// `leaf(DigestWords, V)`, `branch(4x self)`, `bucket`), returns `Some(V)`.
fn radix_trie_leaf_val_ty_with<'a>(
  ty: &'a Type,
  enums: &'a [Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> Option<&'a Type> {
  let core = strip_ptr(ty);
  let Type::Enum { name } = core else {
    return None;
  };
  let def = enums.get(*enum_index.get(name)?)?;
  if def.constructors.len() != 4 {
    return None;
  }
  let mut has_empty = false;
  let mut has_bucket = false;
  let mut leaf_val: Option<&'a Type> = None;
  let mut has_branch = false;
  for ctor in &def.constructors {
    let live: Vec<&Type> = ctor
      .fields
      .iter()
      .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
      .collect();
    match live.as_slice() {
      [] => has_empty = true,
      [_bucket] => has_bucket = true,
      [k_ty, v_ty] => {
        if is_digest_words_ty_with(k_ty, enums, enum_index, enum_widths) {
          leaf_val = Some(*v_ty);
        } else if is_digest_words_ty_with(v_ty, enums, enum_index, enum_widths)
        {
          leaf_val = Some(*k_ty);
        }
      },
      [c0, c1, c2, c3] => {
        if [c0, c1, c2, c3].iter().all(|c| strip_ptr(c) == core) {
          has_branch = true;
        }
      },
      _ => return None,
    }
  }
  (has_empty && has_bucket && has_branch).then_some(leaf_val?)
}

fn is_digest_list_ty_with(
  ty: &Type,
  enums: &[Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> bool {
  let core = strip_ptr(ty);
  let Type::Enum { name } = core else {
    return false;
  };
  let Some(def) = enum_index.get(name).and_then(|&i| enums.get(i)) else {
    return false;
  };
  if def.constructors.len() != 2 {
    return false;
  }
  let mut has_nil = false;
  let mut has_cons = false;
  for ctor in &def.constructors {
    let live: Vec<&Type> = ctor
      .fields
      .iter()
      .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
      .collect();
    match live.as_slice() {
      [] => has_nil = true,
      [head, tail]
        if is_digest_words_ty_with(head, enums, enum_index, enum_widths)
          && strip_ptr(tail) == core =>
      {
        has_cons = true;
      },
      _ => {},
    }
  }
  has_nil && has_cons
}

/// If `ty` is a 2-constructor `Option`-like enum (`none` 0-field / `some` >=1
/// live fields), returns the live fields of the `some` constructor.
fn option_some_fields_with<'a>(
  ty: &'a Type,
  enums: &'a [Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> Option<Vec<&'a Type>> {
  let core = unwrap_single_wrappers_with(ty, enums, enum_index, enum_widths);
  let Type::Enum { name } = core else {
    return None;
  };
  let def = enums.get(*enum_index.get(name)?)?;
  if def.constructors.len() != 2 {
    return None;
  }
  let mut has_none = false;
  let mut some_fields: Option<Vec<&'a Type>> = None;
  for ctor in &def.constructors {
    let live: Vec<&Type> = ctor
      .fields
      .iter()
      .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
      .collect();
    if live.is_empty() {
      has_none = true;
    } else if some_fields.is_none() {
      some_fields = Some(live);
    }
  }
  has_none.then_some(some_fields?)
}

/// Unwrap an `Option (A × B)` return type into `(A, B)`.
fn option_pair_fields_with<'a>(
  ty: &'a Type,
  enums: &'a [Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> Option<(&'a Type, &'a Type)> {
  let some_fields =
    option_some_fields_with(ty, enums, enum_index, enum_widths)?;
  match some_fields.as_slice() {
    [only] => {
      let pair = struct_live_fields_with(only, enums, enum_index, enum_widths)?;
      if pair.len() == 2 { Some((pair[0], pair[1])) } else { None }
    },
    [a, b] => Some((*a, *b)),
    _ => None,
  }
}

/// Structurally locate `PureVerify`'s `Store`, `LoadedEnv`, `ConstTrie`, and
/// fail-closed self-recursive `Store` collector functions (`collectOwnedSetEnvStoreFuel`,
/// `verifyModelWitnessesStore`, `preloadBlockRefsStore`) without hardcoding any
/// function IDs or enum tag orderings.
fn locate_pure_verify_store<W>(
  functions: &[aiur::bytecode::Function<W>],
  callees: &[Vec<usize>],
  enums: &[Enum],
  enum_index: &FxHashMap<String, usize>,
  enum_widths: &[usize],
) -> Option<PureVerifyStoreHandle> {
  let uses_params = functions.iter().any(|f| {
    f.code.iter().any(|op| {
      matches!(op, Instruction::Hint { channel, .. } if channel.starts_with("ixvm.params."))
    })
  });
  if !uses_params {
    return None;
  }

  // Step 1: find `Store` — a 1-ctor struct with >=6 live fields containing
  // 5 identical `BlobTrie` fields (`consts, blobs, roles, trees, advice`) and
  // 1 distinct `AddrNatTrie` field (`hints`) whose leaf value is scalar `Nat`.
  let mut store_match: Option<(Type, Type, Type)> = None;
  for e in enums {
    if e.constructors.len() != 1 {
      continue;
    }
    let live: Vec<&Type> = e.constructors[0]
      .fields
      .iter()
      .filter(|t| type_width_with(t, enum_index, enum_widths) > 0)
      .collect();
    if live.len() < 6 {
      continue;
    }
    let mut trie_counts: Vec<(Type, Type, usize)> = Vec::new();
    for &fty in &live {
      if let Some(val_ty) =
        radix_trie_leaf_val_ty_with(fty, enums, enum_index, enum_widths)
      {
        let core = strip_ptr(fty).clone();
        if let Some(slot) = trie_counts.iter_mut().find(|(c, _, _)| *c == core)
        {
          slot.2 += 1;
        } else {
          trie_counts.push((core, val_ty.clone(), 1));
        }
      }
    }
    let blob_trie = trie_counts
      .iter()
      .find(|(_, _, cnt)| *cnt == 5)
      .map(|(core, _, _)| core.clone());
    let addr_nat_trie = trie_counts
      .iter()
      .find(|(core, val_ty, cnt)| {
        *cnt == 1
          && Some(core) != blob_trie.as_ref()
          && is_nat_val_ty_with(val_ty, enums, enum_index, enum_widths)
      })
      .map(|(core, _, _)| core.clone());
    if let (Some(bt), Some(ant)) = (blob_trie, addr_nat_trie) {
      store_match = Some((Type::Enum { name: e.name.clone() }, bt, ant));
      break;
    }
  }
  let (store_core, blob_trie_core, addr_nat_trie_core) = store_match?;

  // Collect all non-helper self-recursive functions taking `Store`.
  let store_rec_fns: Vec<usize> = (0..functions.len())
    .filter(|&f| {
      !is_helper_fn_name(&functions[f].name)
        && is_self_recursive(functions, callees, f)
        && functions[f].params.iter().any(|p| strip_ptr(p) == &store_core)
    })
    .collect();

  // Step 2: locate `collectOwnedSetEnvStoreFuel` returning
  // `Option (AddrNatTrie × LoadedEnv)` and extract `LoadedEnv` + `ConstTrie`.
  let mut loaded_env_ty: Option<Type> = None;
  let mut const_trie_ty: Option<Type> = None;
  let mut collect_owned_fn: Option<(usize, Type)> = None;
  for &f in &store_rec_fns {
    let func = &functions[f];
    let Some((p0, p1)) =
      option_pair_fields_with(&func.result, enums, enum_index, enum_widths)
    else {
      continue;
    };
    let candidate_env = if strip_ptr(p0) == &addr_nat_trie_core {
      Some(p1)
    } else if strip_ptr(p1) == &addr_nat_trie_core {
      Some(p0)
    } else {
      None
    };
    let Some(env_ty) = candidate_env else {
      continue;
    };
    let Some(env_fields) =
      struct_live_fields_with(env_ty, enums, enum_index, enum_widths)
    else {
      continue;
    };
    if env_fields.len() < 7 {
      continue;
    }
    let n_blob =
      env_fields.iter().filter(|t| strip_ptr(t) == &blob_trie_core).count();
    let n_addr_nat =
      env_fields.iter().filter(|t| strip_ptr(t) == &addr_nat_trie_core).count();
    if n_blob < 1 || n_addr_nat < 3 {
      continue;
    }
    // `consts : ConstTrie` is the unique 4-ctor radix trie field in `LoadedEnv`
    // whose leaf value is `LoadedConst` (a 1-ctor struct with >=4 live fields
    // starting with `DigestWords`).
    let ct_field = env_fields.iter().copied().find(|ft| {
      let core = strip_ptr(ft);
      if core == &blob_trie_core || core == &addr_nat_trie_core {
        return false;
      }
      let Some(val_ty) =
        radix_trie_leaf_val_ty_with(ft, enums, enum_index, enum_widths)
      else {
        return false;
      };
      let Some(val_fields) =
        struct_live_fields_with(val_ty, enums, enum_index, enum_widths)
      else {
        return false;
      };
      val_fields.len() >= 4
        && val_fields
          .iter()
          .any(|vf| is_digest_words_ty_with(vf, enums, enum_index, enum_widths))
    });
    if let Some(ct) = ct_field {
      loaded_env_ty = Some(env_ty.clone());
      const_trie_ty = Some(ct.clone());
      collect_owned_fn = Some((f, func.result.clone()));
      break;
    }
  }
  let (loaded_env_ty, const_trie_ty) = (loaded_env_ty?, const_trie_ty?);
  let loaded_env_core = strip_ptr(&loaded_env_ty).clone();
  let const_trie_core = strip_ptr(&const_trie_ty).clone();

  // Step 3: locate `verifyModelWitnessesStore` returning
  // `Option (AddrNatTrie × ConstTrie)` and `preloadBlockRefsStore` taking
  // `(Store, LoadedEnv, List DigestWords) -> LoadedEnv`.
  let mut verify_witnesses_fn: Option<(usize, Type)> = None;
  let mut preload_block_refs_fn: Option<(usize, usize, Type, usize)> = None;
  for &f in &store_rec_fns {
    let func = &functions[f];
    if verify_witnesses_fn.is_none()
      && func.params.iter().any(|p| strip_ptr(p) == &const_trie_core)
      && let Some((p0, p1)) =
        option_pair_fields_with(&func.result, enums, enum_index, enum_widths)
      && ((strip_ptr(p0) == &addr_nat_trie_core
        && strip_ptr(p1) == &const_trie_core)
        || (strip_ptr(p1) == &addr_nat_trie_core
          && strip_ptr(p0) == &const_trie_core))
    {
      verify_witnesses_fn = Some((f, func.result.clone()));
    }
    // `preloadBlockRefsStore` takes exactly 3 live params
    // `(Store, LoadedEnv, List DigestWords)` and returns `LoadedEnv` (pre-Wave 18)
    // or `Option LoadedEnv` (Wave 18 Stage 1+). Requiring `live_param_count == 3`
    // avoids confusing it with `preloadIndRefsStore` (5 params) or
    // `promoteAssumedModeledLoopStore` (11 params), which also return `Option LoadedEnv`.
    let live_param_count = func
      .params
      .iter()
      .filter(|p| type_width_with(p, enum_index, enum_widths) > 0)
      .count();
    let returns_loaded_env = strip_ptr(&func.result) == &loaded_env_core
      || option_some_fields_with(&func.result, enums, enum_index, enum_widths)
        .is_some_and(|fs| {
          fs.len() == 1 && strip_ptr(fs[0]) == &loaded_env_core
        });
    if preload_block_refs_fn.is_none()
      && live_param_count == 3
      && returns_loaded_env
      && func.params.iter().any(|p| strip_ptr(p) == &loaded_env_core)
    {
      let mut off = 0usize;
      let mut found_list: Option<(usize, Type)> = None;
      for p in &func.params {
        let pw = type_width_with(p, enum_index, enum_widths);
        if pw > 0
          && found_list.is_none()
          && is_digest_list_ty_with(p, enums, enum_index, enum_widths)
        {
          found_list = Some((off, p.clone()));
        }
        off += pw;
      }
      if let Some((list_off, list_ty)) = found_list {
        preload_block_refs_fn = Some((f, list_off, list_ty, off));
      }
    }
  }

  Some(PureVerifyStoreHandle {
    loaded_env_ty,
    const_trie_ty,
    collect_owned_fn,
    verify_witnesses_fn,
    preload_block_refs_fn,
  })
}

impl FinalTrieLocator {
  /// Inspect `program` to locate compiled `IxCK`'s `KeyTrie.find?`,
  /// `AddrTrie.findGo`, and `RoleTrie.findGo` callables. Returns `None` for
  /// programs that do not use `IxCK`'s `KeyTrie` (e.g. hand-written `IxVM`,
  /// recursive verifier, or aggregation circuits).
  pub fn locate<B: FieldBackend>(program: &CheckedProgram<B>) -> Option<Self> {
    Self::locate_verbose(program).ok()
  }

  /// Like [`Self::locate`], returning a concise diagnostic reason on failure.
  pub fn locate_verbose<B: FieldBackend>(
    program: &CheckedProgram<B>,
  ) -> Result<Self, String> {
    let raw = program.program();
    let functions = &raw.functions;
    let n_fns = functions.len();
    let Some(crumbs_fn) =
      functions.iter().position(|f| f.name == "BytesPrim::byte_crumbs4")
    else {
      return Err("no BytesPrim::byte_crumbs4 function".into());
    };

    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); n_fns];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n_fns];
    for (f, func) in functions.iter().enumerate() {
      for instr in &func.code {
        if let Instruction::Call { function: callee, .. } = *instr
          && callee < n_fns
        {
          callees[f].push(callee);
          callers[callee].push(f);
        }
      }
      callees[f].sort_unstable();
      callees[f].dedup();
    }
    for c in &mut callers {
      c.sort_unstable();
      c.dedup();
    }

    let enums = raw.enums.clone();
    let (enum_index, enum_widths) = compute_enum_widths(&enums);

    // Filter out erased 0-width `Rep.irr` (`Type::Tuple { items: [] }`)
    // parameters that `TypedLower` retains for erased `{α : Type}` binders.
    let live_params = |f: usize| -> Vec<&Type> {
      functions[f]
        .params
        .iter()
        .filter(|t| type_width_with(t, &enum_index, &enum_widths) > 0)
        .collect()
    };

    let is_single_ctor_type = |ty: &Type| -> bool {
      match ty {
        Type::Enum { name } => enum_index
          .get(name)
          .and_then(|&i| enums.get(i))
          .is_some_and(|e| e.constructors.len() == 1),
        Type::Ptr { target } => match target.as_ref() {
          Type::Enum { name } => enum_index
            .get(name)
            .and_then(|&i| enums.get(i))
            .is_some_and(|e| e.constructors.len() == 1),
          _ => false,
        },
        Type::Tuple { .. } => true,
        Type::Field => false,
      }
    };

    // Step 1: walk upward from `BytesPrim::byte_crumbs4` through non-recursive
    // 1-live-param wrappers (handling `Ix.Kernel.byteCrumbs4` adapter +
    // `ByteCursor.next`, whether inlined or kept separate) to find
    // self-recursive 3-live-param `AddrTrie.findGo` candidates.
    let mut addr_candidates = Vec::new();
    let mut visited_up = FxHashSet::default();
    let mut frontier: Vec<(usize, usize)> = vec![(crumbs_fn, 0)];
    visited_up.insert(crumbs_fn);
    while let Some((cur, depth)) = frontier.pop() {
      if depth >= 4 {
        continue;
      }
      for &c in &callers[cur] {
        for owner in owning_parents(functions, &callers, c) {
          let live_n = live_params(owner).len();
          let self_rec = is_self_recursive(functions, &callees, owner);
          if live_n == 3 && self_rec {
            addr_candidates.push(owner);
          } else if live_n == 1 && !self_rec && visited_up.insert(owner) {
            frontier.push((owner, depth + 1));
          }
        }
      }
    }
    addr_candidates.sort_unstable();
    addr_candidates.dedup();
    if addr_candidates.is_empty() {
      let mut trace = Vec::new();
      for &c1 in &callers[crumbs_fn] {
        let up2: Vec<String> = callers[c1]
          .iter()
          .take(8)
          .map(|&c2| {
            format!(
              "{}({}/{}:rec={})",
              functions[c2].name,
              live_params(c2).len(),
              functions[c2].params.len(),
              is_self_recursive(functions, &callees, c2)
            )
          })
          .collect();
        trace.push(format!(
          "{}({}/{}) <- [{}]",
          functions[c1].name,
          live_params(c1).len(),
          functions[c1].params.len(),
          up2.join(", ")
        ));
      }
      return Err(format!(
        "0 AddrTrie.findGo candidates above byte_crumbs4 (callers: [{}])",
        trace.join("; ")
      ));
    }

    // Step 2 & 3: locate `(KeyTrie.find?, RoleTrie.findGo)` paired with
    // `AddrTrie.findGo`. `KeyTrie.find?` calls `AddrTrie.findGo` directly (hop 1)
    // or through `IdTrie.find?` (hop 2), takes 2 (`(t, k)`) or 3 (`(md, t, k)`)
    // live params, and calls a self-recursive 3-live-param `RoleTrie.findGo`
    // with matching `Option` return type (excluding `splitKeyAux` which returns
    // a pair).
    let mut pairs: Vec<(usize, usize, bool)> = Vec::new();
    for &addr_fn in &addr_candidates {
      let mut hop1 = Vec::new();
      for &c in &callers[addr_fn] {
        for owner in owning_parents(functions, &callers, c) {
          if owner != addr_fn && !is_self_recursive(functions, &callees, owner)
          {
            hop1.push(owner);
          }
        }
      }
      hop1.sort_unstable();
      hop1.dedup();

      let mut key_cands = Vec::new();
      for &w in &hop1 {
        let arity = live_params(w).len();
        if arity == 2 || arity == 3 {
          key_cands.push(w);
          for &c in &callers[w] {
            for owner in owning_parents(functions, &callers, c) {
              let o_arity = live_params(owner).len();
              if owner != addr_fn
                && owner != w
                && !is_self_recursive(functions, &callees, owner)
                && (o_arity == 2 || o_arity == 3)
              {
                key_cands.push(owner);
              }
            }
          }
        }
      }
      key_cands.sort_unstable();
      key_cands.dedup();

      for &kfn in &key_cands {
        let k_live = live_params(kfn);
        let k_key_ty = k_live.last().copied();
        let direct = direct_callees_through_helpers(functions, &callees, kfn);
        let mut role_hits: Vec<(usize, bool)> = Vec::new();
        let mut inspect_callee = |c: usize, is_direct: bool| {
          if c == addr_fn || c == kfn {
            return;
          }
          let fc = &functions[c];
          let fc_live = live_params(c);
          if fc_live.len() == 3
            && is_self_recursive(functions, &callees, c)
            && (fc.result == functions[addr_fn].result
              || (!is_single_ctor_type(&fc.result)
                && k_key_ty != Some(fc_live[1])))
          {
            role_hits.push((c, is_direct));
          }
        };
        for &c in &direct {
          inspect_callee(c, true);
          let c_arity = live_params(c).len();
          if (c_arity == 2 || c_arity == 3)
            && !is_self_recursive(functions, &callees, c)
          {
            for sub in direct_callees_through_helpers(functions, &callees, c) {
              inspect_callee(sub, false);
            }
          }
        }
        // Prefer direct `RoleTrie.findGo` calls over indirect wrapper calls.
        let has_direct = role_hits.iter().any(|&(_, d)| d);
        if has_direct {
          role_hits.retain(|&(_, d)| d);
        }
        role_hits.sort_unstable();
        role_hits.dedup_by_key(|(r, _)| *r);
        if role_hits.len() == 1 {
          pairs.push((kfn, role_hits[0].0, role_hits[0].1));
        }
      }
    }
    pairs.sort_unstable_by(|a, b| {
      a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| b.2.cmp(&a.2))
    });
    pairs.dedup_by_key(|(k, r, _)| (*k, *r));

    // If a wrapper (e.g. `KeyTrie.contains`) calls `KeyTrie.find?`, keep only
    // call-graph-minimal `KeyTrie.find?` candidates (preferring direct role calls).
    if pairs.len() > 1 {
      let all_k: FxHashSet<usize> = pairs.iter().map(|&(k, _, _)| k).collect();
      let minimal: Vec<(usize, usize, bool)> = pairs
        .iter()
        .copied()
        .filter(|&(k, _, _)| {
          direct_callees_through_helpers(functions, &callees, k)
            .into_iter()
            .all(|c| c == k || !all_k.contains(&c))
        })
        .collect();
      if !minimal.is_empty() {
        pairs = minimal;
      }
      if pairs.len() > 1 && pairs.iter().any(|&(_, _, d)| d) {
        pairs.retain(|&(_, _, d)| d);
      }
      // Exclude `KeyTrie md Unit` (e.g. `EvidencePure`) whose `Option Unit`
      // result has a 0-width `some` payload when at least one non-Unit
      // `FinalTrie` `KeyTrie.find?` pair is present.
      if pairs.len() > 1
        && pairs.iter().any(|&(k, _, _)| {
          option_some_payload_width(
            &functions[k].result,
            &enums,
            &enum_index,
            &enum_widths,
          ) > 0
        })
      {
        pairs.retain(|&(k, _, _)| {
          option_some_payload_width(
            &functions[k].result,
            &enums,
            &enum_index,
            &enum_widths,
          ) > 0
        });
      }
    }

    if pairs.is_empty() {
      let addr_desc: Vec<String> = addr_candidates
        .iter()
        .map(|&f| {
          format!(
            "{}({}/{})",
            functions[f].name,
            live_params(f).len(),
            functions[f].params.len()
          )
        })
        .collect();
      return Err(format!(
        "0 (KeyTrie.find?, RoleTrie.findGo) pairs found (addr=[{}])",
        addr_desc.join(", "),
      ));
    }

    let mut handles = Vec::with_capacity(pairs.len());
    for (key_find_fn, role_find_fn, _) in pairs {
      let key_live = live_params(key_find_fn);
      let n_kp = key_live.len();
      let key_find_prefix_width = if n_kp == 3 {
        type_width_with(key_live[0], &enum_index, &enum_widths)
      } else {
        0
      };
      let key_find_trie_ty = key_live[n_kp - 2].clone();
      let key_find_key_ty = key_live[n_kp - 1].clone();
      let key_find_result_ty = functions[key_find_fn].result.clone();
      let key_find_trie_width =
        type_width_with(&key_find_trie_ty, &enum_index, &enum_widths);
      let key_find_key_width =
        type_width_with(&key_find_key_ty, &enum_index, &enum_widths);

      let role_live = live_params(role_find_fn);
      let role_find_idx_ty = role_live[0].clone();
      let role_find_role_ty = role_live[1].clone();
      let role_find_trie_ty = role_live[2].clone();
      let role_find_idx_width =
        type_width_with(&role_find_idx_ty, &enum_index, &enum_widths);
      let role_find_role_width =
        type_width_with(&role_find_role_ty, &enum_index, &enum_widths);
      let role_find_trie_width =
        type_width_with(&role_find_trie_ty, &enum_index, &enum_widths);

      handles.push(KeyTrieHandle {
        key_find_fn,
        role_find_fn,
        key_find_prefix_width,
        key_find_trie_ty,
        key_find_key_ty,
        key_find_result_ty,
        key_find_trie_width,
        key_find_key_width,
        role_find_idx_ty,
        role_find_role_ty,
        role_find_trie_ty,
        role_find_idx_width,
        role_find_role_width,
        role_find_trie_width,
      });
    }

    let uses_params = functions.iter().any(|f| {
      f.code.iter().any(|op| {
        matches!(op, Instruction::Hint { channel, .. } if channel.starts_with("ixvm.params."))
      })
    });
    let pure_verify_store = if uses_params {
      locate_pure_verify_store(
        functions,
        &callees,
        &enums,
        &enum_index,
        &enum_widths,
      )
    } else {
      None
    };
    let pv_count = pure_verify_store.as_ref().map_or(0, |pv| {
      usize::from(pv.collect_owned_fn.is_some())
        + usize::from(pv.verify_witnesses_fn.is_some())
        + usize::from(pv.preload_block_refs_fn.is_some())
    });
    let pv_desc = || match &pure_verify_store {
      Some(pv) => format!(
        "collect_owned={}, verify_witnesses={}, preload_block_refs={}",
        pv.collect_owned_fn
          .as_ref()
          .map_or("none", |(f, _)| functions[*f].name.as_str()),
        pv.verify_witnesses_fn
          .as_ref()
          .map_or("none", |(f, _)| functions[*f].name.as_str()),
        pv.preload_block_refs_fn
          .as_ref()
          .map_or("none", |(f, _, _, _)| functions[*f].name.as_str()),
      ),
      None => "none".to_string(),
    };
    if uses_params && pv_count < 3 {
      eprintln!(
        "[lazy-assumed] warning: ixvm.params.* program matched only {pv_count}/3 PureVerify Store collector handles ({}); lean pass may fall back to eager",
        pv_desc(),
      );
    } else if demand_stats_enabled() {
      eprintln!(
        "[lazy-assumed] FinalTrieLocator: {} KeyTrie handle(s), pure_verify_store=({})",
        handles.len(),
        pv_desc(),
      );
    }

    let mut retain_functions = Vec::with_capacity(handles.len() * 2 + 3);
    for h in &handles {
      retain_functions.push(h.key_find_fn);
      retain_functions.push(h.role_find_fn);
    }
    if let Some(pv) = &pure_verify_store {
      if let Some((f, _)) = pv.collect_owned_fn {
        retain_functions.push(f);
      }
      if let Some((f, _)) = pv.verify_witnesses_fn {
        retain_functions.push(f);
      }
      if let Some((f, _, _, _)) = pv.preload_block_refs_fn {
        retain_functions.push(f);
      }
    }
    let demand_plan = DemandPlan::prepare(program, &retain_functions);
    Ok(Self {
      handles,
      pure_verify_store,
      enums,
      enum_index,
      enum_widths,
      demand_plan,
    })
  }

  /// Number of matched non-`Unit` `(KeyTrie.find?, RoleTrie.findGo)` handles.
  pub fn handle_count(&self) -> usize {
    self.handles.len()
  }

  /// Number of matched `--params-entry` (`PureVerify`) fail-closed `Store`
  /// collector handles (`0..=3`: `collectOwnedSetEnvStoreFuel`,
  /// `verifyModelWitnessesStore`, `preloadBlockRefsStore`).
  pub fn pure_verify_store_handle_count(&self) -> usize {
    let Some(pv) = &self.pure_verify_store else {
      return 0;
    };
    usize::from(pv.collect_owned_fn.is_some())
      + usize::from(pv.verify_witnesses_fn.is_some())
      + usize::from(pv.preload_block_refs_fn.is_some())
  }

  /// Precomputed untrusted Pass-1 demand-execution plan retaining every
  /// matched `(KeyTrie.find?, RoleTrie.findGo)` handle and its transitive
  /// callers.
  pub fn demand_plan(&self) -> &DemandPlan {
    &self.demand_plan
  }

  fn type_width(&self, ty: &Type) -> usize {
    type_width_with(ty, &self.enum_index, &self.enum_widths)
  }

  fn enum_def(&self, name: &str) -> Option<&Enum> {
    let &idx = self.enum_index.get(name)?;
    self.enums.get(idx)
  }

  /// Follow pointers and unwrap single-constructor single-field wrapper enums
  /// (`Address`, `ByteArray`, `Array`, `UInt8`, `Fin`, etc.).
  fn deref_and_unwrap<'a, B: FieldBackend<Word = u64>>(
    &'a self,
    field: B,
    mem: &'a Memory<B::Element>,
    mut ty: &'a Type,
    mut words: &'a [B::Element],
  ) -> Option<(&'a Type, &'a [B::Element])> {
    for _ in 0..16 {
      match ty {
        Type::Ptr { target } => {
          let ptr =
            usize::try_from(field.try_to_u64(*words.first()?).ok()?).ok()?;
          let w = self.type_width(target);
          words = mem.cell_words(w, ptr)?;
          ty = target.as_ref();
        },
        Type::Enum { name } => {
          let def = self.enum_def(name)?;
          if def.constructors.len() == 1 {
            let live: Vec<&Type> = def.constructors[0]
              .fields
              .iter()
              .filter(|t| self.type_width(t) > 0)
              .collect();
            if live.len() == 1 {
              let inner = live[0];
              let iw = self.type_width(inner);
              if words.len() < iw {
                return None;
              }
              words = &words[..iw];
              ty = inner;
              continue;
            }
          }
          return Some((ty, words));
        },
        _ => return Some((ty, words)),
      }
    }
    Some((ty, words))
  }

  /// Decode a scalar word (field element or nullary enum tag), unwrapping any
  /// pointer or single-field wrapper.
  fn decode_scalar_u64<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    mem: &Memory<B::Element>,
    ty: &Type,
    words: &[B::Element],
  ) -> Option<u64> {
    let (ty, words) = self.deref_and_unwrap(field, mem, ty, words)?;
    match ty {
      Type::Field => field.try_to_u64(*words.first()?).ok(),
      Type::Enum { name } => {
        let def = self.enum_def(name)?;
        if def.constructors.len() > 1 {
          let tag = field.try_to_u64(*words.first()?).ok()?;
          let ctor = def.constructors.get(usize::try_from(tag).ok()?)?;
          if ctor.fields.is_empty() {
            return Some(tag);
          }
          if ctor.fields.len() == 1 {
            let fw = self.type_width(&ctor.fields[0]);
            if words.len() > fw {
              return self.decode_scalar_u64(
                field,
                mem,
                &ctor.fields[0],
                &words[1..1 + fw],
              );
            }
          }
          None
        } else {
          None
        }
      },
      _ => None,
    }
  }

  /// Decode an `IxCK` 32-byte `Address` (`Bytes::AddressRef` = `&[UInt8::U8; 32]`,
  /// `DigestWords` 8-u32 tuple/struct, or `List UInt8` / `Bytes::Stream` spine)
  /// from `mem`.
  fn decode_address<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    mem: &Memory<B::Element>,
    ty: &Type,
    words: &[B::Element],
  ) -> Option<[u8; 32]> {
    let (mut cur_ty, mut cur_words) =
      self.deref_and_unwrap(field, mem, ty, words)?;

    // Fast path: flat 32-byte (`[UInt8::U8; 32]` / `[Field; 32]`) or 8x32-bit
    // (`[Field; 8]` / 1-ctor `DigestWords`) representation.
    let flat_fields: Option<&[Type]> = match cur_ty {
      Type::Tuple { items } => Some(items.as_slice()),
      Type::Enum { name } => self
        .enum_def(name)
        .filter(|d| d.constructors.len() == 1)
        .map(|d| d.constructors[0].fields.as_slice()),
      _ => None,
    };
    if let Some(items) = flat_fields {
      let live_items: Vec<&Type> =
        items.iter().filter(|t| self.type_width(t) > 0).collect();
      if live_items.len() == 32
        && live_items.iter().all(|t| self.type_width(t) == 1)
      {
        if cur_words.len() < 32 {
          return None;
        }
        let mut out = [0u8; 32];
        for (i, item_ty) in live_items.iter().enumerate() {
          let v = self.decode_scalar_u64(
            field,
            mem,
            item_ty,
            &cur_words[i..i + 1],
          )?;
          out[i] = u8::try_from(v).ok()?;
        }
        return Some(out);
      }
      if live_items.len() == 8 {
        let mut off = 0usize;
        let mut out = [0u8; 32];
        let mut ok = true;
        for (i, item_ty) in live_items.iter().enumerate() {
          let iw = self.type_width(item_ty);
          if iw == 0 || cur_words.len() < off + iw {
            ok = false;
            break;
          }
          let Some(raw_v) = self.decode_scalar_u64(
            field,
            mem,
            item_ty,
            &cur_words[off..off + iw],
          ) else {
            ok = false;
            break;
          };
          let Ok(v) = u32::try_from(raw_v) else {
            ok = false;
            break;
          };
          out[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
          off += iw;
        }
        if ok {
          return Some(out);
        }
      }
    }

    // Standard `List UInt8` spine (works for both typed `D<d>` and `Prog::Obj`).
    let mut bytes = [0u8; 32];
    let mut len = 0usize;
    loop {
      let (ty_now, words_now) =
        self.deref_and_unwrap(field, mem, cur_ty, cur_words)?;
      let Type::Enum { name } = ty_now else {
        return None;
      };
      let def = self.enum_def(name)?;
      let (ctor, payload) = if def.constructors.len() == 1 {
        (&def.constructors[0], words_now)
      } else {
        let tag =
          usize::try_from(field.try_to_u64(*words_now.first()?).ok()?).ok()?;
        (def.constructors.get(tag)?, words_now.get(1..)?)
      };
      match ctor.fields.len() {
        0 => {
          return (len == 32).then_some(bytes);
        },
        1 => {
          // Single-field constructor inside a multi-ctor enum (e.g. `Prog::Obj`).
          let w0 = self.type_width(&ctor.fields[0]);
          if payload.len() < w0 {
            return None;
          }
          cur_ty = &ctor.fields[0];
          cur_words = &payload[..w0];
        },
        2 => {
          if len >= 32 {
            return None;
          }
          let w0 = self.type_width(&ctor.fields[0]);
          let w1 = self.type_width(&ctor.fields[1]);
          if payload.len() < w0 + w1 {
            return None;
          }
          let byte_u64 = self.decode_scalar_u64(
            field,
            mem,
            &ctor.fields[0],
            &payload[..w0],
          )?;
          bytes[len] = u8::try_from(byte_u64).ok()?;
          len += 1;
          cur_ty = &ctor.fields[1];
          cur_words = &payload[w0..w0 + w1];
        },
        _ => return None,
      }
    }
  }

  /// Decode a `Derived` (or scalar aux tag) into `(tag, optional_nat_arg)` so
  /// `.aux` key multiplicities can be summed accurately across multiple
  /// specialized `KeyTrie.find?` handles without conflating distinct tags
  /// under the same base key.
  fn decode_derived<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    mem: &Memory<B::Element>,
    ty: &Type,
    words: &[B::Element],
  ) -> Option<(u64, Option<u64>)> {
    let (ty, words) = self.deref_and_unwrap(field, mem, ty, words)?;
    match ty {
      Type::Field => {
        let v = field.try_to_u64(*words.first()?).ok()?;
        Some((v, None))
      },
      Type::Enum { name } => {
        let def = self.enum_def(name)?;
        let (tag, ctor, payload) = if def.constructors.len() == 1 {
          (0u64, &def.constructors[0], words)
        } else {
          let raw_tag = field.try_to_u64(*words.first()?).ok()?;
          let idx = usize::try_from(raw_tag).ok()?;
          (raw_tag, def.constructors.get(idx)?, words.get(1..)?)
        };
        let live: Vec<&Type> =
          ctor.fields.iter().filter(|t| self.type_width(t) > 0).collect();
        match live.as_slice() {
          [] => Some((tag, None)),
          [only] => {
            let w0 = self.type_width(only);
            if payload.len() < w0 {
              return None;
            }
            let arg =
              self.decode_scalar_u64(field, mem, only, &payload[..w0])?;
            Some((tag, Some(arg)))
          },
          _ => None,
        }
      },
      _ => None,
    }
  }

  /// Decode an `Ix.Kernel.Key .anon` value (`.id`, `.role`, or `.aux`) using
  /// `role_map` (learned directly from `RoleTrie.findGo` root calls).
  fn decode_key<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    mem: &Memory<B::Element>,
    ty: &Type,
    words: &[B::Element],
    role_map: &FxHashMap<u64, u8>,
    depth: usize,
  ) -> Option<DecodedKey> {
    if depth >= 16 {
      return None;
    }
    let (ty, words) = self.deref_and_unwrap(field, mem, ty, words)?;
    let Type::Enum { name } = ty else {
      return None;
    };
    let def = self.enum_def(name)?;
    let (ctor, payload) = if def.constructors.len() == 1 {
      (&def.constructors[0], words)
    } else {
      let tag =
        usize::try_from(field.try_to_u64(*words.first()?).ok()?).ok()?;
      (def.constructors.get(tag)?, words.get(1..)?)
    };
    let live_fields: Vec<&Type> =
      ctor.fields.iter().filter(|t| self.type_width(t) > 0).collect();
    match live_fields.len() {
      1 => {
        let w0 = self.type_width(live_fields[0]);
        if payload.len() < w0 {
          return None;
        }
        let field_words = &payload[..w0];
        if let Some(addr) =
          self.decode_address(field, mem, live_fields[0], field_words)
        {
          return Some(DecodedKey::Id(addr));
        }
        if let Some(role_word) =
          self.decode_scalar_u64(field, mem, live_fields[0], field_words)
          && let Some(&role_idx) = role_map.get(&role_word)
        {
          return Some(DecodedKey::Role(role_idx));
        }
        None
      },
      2 => {
        let w0 = self.type_width(live_fields[0]);
        let w1 = self.type_width(live_fields[1]);
        if payload.len() < w0 + w1 {
          return None;
        }
        let base = self.decode_key(
          field,
          mem,
          live_fields[0],
          &payload[..w0],
          role_map,
          depth + 1,
        )?;
        let derived = self.decode_derived(
          field,
          mem,
          live_fields[1],
          &payload[w0..w0 + w1],
        );
        Some(DecodedKey::Aux { base: Box::new(base), derived })
      },
      _ => None,
    }
  }

  /// Whether a `KeyTrie.find?` output represents `Option.some _` (vs `none`).
  fn option_is_some<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    mem: &Memory<B::Element>,
    result_ty: &Type,
    out_words: &[B::Element],
  ) -> Option<bool> {
    let (ty, words) =
      self.deref_and_unwrap(field, mem, result_ty, out_words)?;
    let Type::Enum { name } = ty else {
      return None;
    };
    let def = self.enum_def(name)?;
    if def.constructors.len() <= 1 {
      return Some(true);
    }
    let tag = usize::try_from(field.try_to_u64(*words.first()?).ok()?).ok()?;
    let ctor = def.constructors.get(tag)?;
    Some(!ctor.fields.is_empty())
  }

  /// Extract the `RoleTrie` field slice from a `KeyTrie` (`params[0]` of
  /// `KeyTrie.find?`). Matches by `role_find_trie_ty`, falling back to field 0.
  fn extract_roles_trie_words<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    mem: &Memory<B::Element>,
    handle: &KeyTrieHandle,
    trie_words: &[B::Element],
  ) -> Option<Vec<B::Element>> {
    let (ty, words) = self.deref_and_unwrap(
      field,
      mem,
      &handle.key_find_trie_ty,
      trie_words,
    )?;
    let fields: &[Type] = match ty {
      Type::Tuple { items } => items.as_slice(),
      Type::Enum { name } => {
        let def = self.enum_def(name)?;
        if def.constructors.len() == 1 {
          def.constructors[0].fields.as_slice()
        } else {
          let tag =
            usize::try_from(field.try_to_u64(*words.first()?).ok()?).ok()?;
          let ctor = def.constructors.get(tag)?;
          let payload = words.get(1..)?;
          let mut off = 0usize;
          for fty in &ctor.fields {
            let fw = self.type_width(fty);
            if *fty == handle.role_find_trie_ty && payload.len() >= off + fw {
              return Some(payload[off..off + fw].to_vec());
            }
            off += fw;
          }
          let first = ctor.fields.iter().find(|t| self.type_width(t) > 0)?;
          let fw = self.type_width(first);
          return (payload.len() >= fw).then(|| payload[..fw].to_vec());
        }
      },
      _ => return None,
    };
    let mut off = 0usize;
    for fty in fields {
      let fw = self.type_width(fty);
      if *fty == handle.role_find_trie_ty && words.len() >= off + fw {
        return Some(words[off..off + fw].to_vec());
      }
      off += fw;
    }
    let first = fields.iter().find(|t| self.type_width(t) > 0)?;
    let fw = self.type_width(first);
    (words.len() >= fw).then(|| words[..fw].to_vec())
  }

  /// Decode an `Option (A × B)` value into its two `(field_ty, field_words)`
  /// components when `some`, returning `None` for `none` or malformed values.
  fn decode_option_some_pair<'a, B: FieldBackend<Word = u64>>(
    &'a self,
    field: B,
    mem: &'a Memory<B::Element>,
    ty: &'a Type,
    words: &'a [B::Element],
  ) -> Option<((&'a Type, &'a [B::Element]), (&'a Type, &'a [B::Element]))> {
    let (opt_ty, opt_words) = self.deref_and_unwrap(field, mem, ty, words)?;
    let Type::Enum { name } = opt_ty else {
      return None;
    };
    let def = self.enum_def(name)?;
    if def.constructors.len() != 2 {
      return None;
    }
    let tag =
      usize::try_from(field.try_to_u64(*opt_words.first()?).ok()?).ok()?;
    let ctor = def.constructors.get(tag)?;
    let payload = opt_words.get(1..)?;
    let live: Vec<&Type> =
      ctor.fields.iter().filter(|t| self.type_width(t) > 0).collect();
    match live.as_slice() {
      [only] => {
        let pw = self.type_width(only);
        if payload.len() < pw {
          return None;
        }
        let (pair_ty, pair_words) =
          self.deref_and_unwrap(field, mem, only, &payload[..pw])?;
        let pair_fields: &[Type] = match pair_ty {
          Type::Tuple { items } => items.as_slice(),
          Type::Enum { name } => {
            let pdef = self.enum_def(name)?;
            if pdef.constructors.len() != 1 {
              return None;
            }
            pdef.constructors[0].fields.as_slice()
          },
          _ => return None,
        };
        let pair_live: Vec<&Type> =
          pair_fields.iter().filter(|t| self.type_width(t) > 0).collect();
        if pair_live.len() != 2 {
          return None;
        }
        let w0 = self.type_width(pair_live[0]);
        let w1 = self.type_width(pair_live[1]);
        if pair_words.len() < w0 + w1 {
          return None;
        }
        Some((
          (pair_live[0], &pair_words[..w0]),
          (pair_live[1], &pair_words[w0..w0 + w1]),
        ))
      },
      [f0, f1] => {
        let w0 = self.type_width(f0);
        let w1 = self.type_width(f1);
        if payload.len() < w0 + w1 {
          return None;
        }
        Some(((*f0, &payload[..w0]), (*f1, &payload[w0..w0 + w1])))
      },
      _ => None,
    }
  }

  /// Extract the first live field of a 1-ctor struct/tuple whose stripped core
  /// type matches `target_core`.
  fn extract_struct_field_by_core<'a, B: FieldBackend<Word = u64>>(
    &'a self,
    field: B,
    mem: &'a Memory<B::Element>,
    struct_ty: &'a Type,
    struct_words: &'a [B::Element],
    target_core: &Type,
  ) -> Option<(&'a Type, &'a [B::Element])> {
    let (ty, words) =
      self.deref_and_unwrap(field, mem, struct_ty, struct_words)?;
    let fields: &[Type] = match ty {
      Type::Tuple { items } => items.as_slice(),
      Type::Enum { name } => {
        let def = self.enum_def(name)?;
        if def.constructors.len() != 1 {
          return None;
        }
        def.constructors[0].fields.as_slice()
      },
      _ => return None,
    };
    let mut off = 0usize;
    for fty in fields {
      let fw = self.type_width(fty);
      if fw == 0 {
        continue;
      }
      if words.len() < off + fw {
        return None;
      }
      if strip_ptr(fty) == target_core {
        return Some((fty, &words[off..off + fw]));
      }
      off += fw;
    }
    None
  }

  /// Walk a 4-constructor `DigestWords`-keyed radix trie (`ConstTrie` or
  /// `BlobTrie`) in `mem`, inserting every stored 32-byte key into `out`.
  /// Uses `visited_ptrs` (`(target_width, ptr)`) to visit shared subtrees once.
  fn collect_radix_trie_keys<'a, B: FieldBackend<Word = u64>>(
    &'a self,
    field: B,
    mem: &'a Memory<B::Element>,
    root_ty: &'a Type,
    root_words: &'a [B::Element],
    visited_ptrs: &mut FxHashSet<(usize, usize)>,
    out: &mut HashSet<[u8; 32]>,
  ) {
    const MAX_STEPS: usize = 2_000_000;
    let mut stack: Vec<(&'a Type, &'a [B::Element])> =
      vec![(root_ty, root_words)];
    let mut steps = 0usize;
    while let Some((mut cur_ty, mut cur_words)) = stack.pop() {
      steps += 1;
      if steps > MAX_STEPS {
        break;
      }
      let mut skip = false;
      for _ in 0..16 {
        match cur_ty {
          Type::Ptr { target } => {
            let Some(&first) = cur_words.first() else {
              skip = true;
              break;
            };
            let Ok(raw_ptr) = field.try_to_u64(first) else {
              skip = true;
              break;
            };
            let Ok(ptr) = usize::try_from(raw_ptr) else {
              skip = true;
              break;
            };
            let w = self.type_width(target);
            if !visited_ptrs.insert((w, ptr)) {
              skip = true;
              break;
            }
            let Some(cell) = mem.cell_words(w, ptr) else {
              skip = true;
              break;
            };
            cur_ty = target.as_ref();
            cur_words = cell;
          },
          Type::Enum { name } => {
            let Some(def) = self.enum_def(name) else {
              skip = true;
              break;
            };
            if def.constructors.len() == 1 {
              let live: Vec<&Type> = def.constructors[0]
                .fields
                .iter()
                .filter(|t| self.type_width(t) > 0)
                .collect();
              if live.len() == 1 {
                let iw = self.type_width(live[0]);
                if cur_words.len() < iw {
                  skip = true;
                  break;
                }
                cur_ty = live[0];
                cur_words = &cur_words[..iw];
                continue;
              }
            }
            break;
          },
          _ => break,
        }
      }
      if skip {
        continue;
      }
      let Type::Enum { name } = cur_ty else {
        continue;
      };
      let Some(def) = self.enum_def(name) else {
        continue;
      };
      if def.constructors.len() != 4 {
        continue;
      }
      let Some(&tag_word) = cur_words.first() else {
        continue;
      };
      let Ok(tag_u64) = field.try_to_u64(tag_word) else {
        continue;
      };
      let Ok(tag) = usize::try_from(tag_u64) else {
        continue;
      };
      let Some(ctor) = def.constructors.get(tag) else {
        continue;
      };
      let Some(payload) = cur_words.get(1..) else {
        continue;
      };
      let live: Vec<&Type> =
        ctor.fields.iter().filter(|t| self.type_width(t) > 0).collect();
      match live.as_slice() {
        [bucket_ty] => {
          let bw = self.type_width(bucket_ty);
          if payload.len() >= bw {
            self.collect_bucket_keys(
              field,
              mem,
              bucket_ty,
              &payload[..bw],
              visited_ptrs,
              out,
            );
          }
        },
        [f0, f1] => {
          let w0 = self.type_width(f0);
          let w1 = self.type_width(f1);
          if payload.len() >= w0 + w1 {
            if let Some(addr) =
              self.decode_address(field, mem, f0, &payload[..w0])
            {
              out.insert(addr);
            } else if let Some(addr) =
              self.decode_address(field, mem, f1, &payload[w0..w0 + w1])
            {
              out.insert(addr);
            }
          }
        },
        [c0, c1, c2, c3] => {
          let w0 = self.type_width(c0);
          let w1 = self.type_width(c1);
          let w2 = self.type_width(c2);
          let w3 = self.type_width(c3);
          if payload.len() >= w0 + w1 + w2 + w3 {
            stack.push((c3, &payload[w0 + w1 + w2..w0 + w1 + w2 + w3]));
            stack.push((c2, &payload[w0 + w1..w0 + w1 + w2]));
            stack.push((c1, &payload[w0..w0 + w1]));
            stack.push((c0, &payload[..w0]));
          }
        },
        _ => {},
      }
    }
  }

  /// Walk a 2-constructor collision bucket list (`nil | cons(key, val, rest)`)
  /// inside a radix trie and insert every 32-byte `DigestWords` key into `out`.
  fn collect_bucket_keys<'a, B: FieldBackend<Word = u64>>(
    &'a self,
    field: B,
    mem: &'a Memory<B::Element>,
    mut cur_ty: &'a Type,
    mut cur_words: &'a [B::Element],
    visited_ptrs: &mut FxHashSet<(usize, usize)>,
    out: &mut HashSet<[u8; 32]>,
  ) {
    let bucket_core = strip_ptr(cur_ty).clone();
    for _ in 0..4096 {
      let mut skip = false;
      for _ in 0..16 {
        match cur_ty {
          Type::Ptr { target } => {
            let Some(&first) = cur_words.first() else {
              return;
            };
            let Ok(raw_ptr) = field.try_to_u64(first) else {
              return;
            };
            let Ok(ptr) = usize::try_from(raw_ptr) else {
              return;
            };
            let w = self.type_width(target);
            if !visited_ptrs.insert((w, ptr)) {
              skip = true;
              break;
            }
            let Some(cell) = mem.cell_words(w, ptr) else {
              return;
            };
            cur_ty = target.as_ref();
            cur_words = cell;
          },
          _ => break,
        }
      }
      if skip {
        return;
      }
      let Type::Enum { name } = cur_ty else {
        return;
      };
      let Some(def) = self.enum_def(name) else {
        return;
      };
      let Some(&tag_word) = cur_words.first() else {
        return;
      };
      let Ok(tag_u64) = field.try_to_u64(tag_word) else {
        return;
      };
      let Ok(tag) = usize::try_from(tag_u64) else {
        return;
      };
      let Some(ctor) = def.constructors.get(tag) else {
        return;
      };
      let Some(payload) = cur_words.get(1..) else {
        return;
      };
      let live: Vec<&Type> =
        ctor.fields.iter().filter(|t| self.type_width(t) > 0).collect();
      if live.is_empty() {
        return;
      }
      let mut off = 0usize;
      let mut next: Option<(&'a Type, &'a [B::Element])> = None;
      let mut decoded_key = false;
      for fty in live {
        let fw = self.type_width(fty);
        if payload.len() < off + fw {
          return;
        }
        let slice = &payload[off..off + fw];
        if strip_ptr(fty) == &bucket_core {
          next = Some((fty, slice));
        } else if !decoded_key
          && let Some(addr) = self.decode_address(field, mem, fty, slice)
        {
          out.insert(addr);
          decoded_key = true;
        }
        off += fw;
      }
      match next {
        Some((nt, nw)) => {
          cur_ty = nt;
          cur_words = nw;
        },
        None => return,
      }
    }
  }

  /// Extract all constants loaded during Pass 1 by `PureVerify`'s fail-closed
  /// non-`collectStoreFuel` `Store` collector loops:
  /// - `collectOwnedSetEnvStoreFuel` (`st.consts`: owned, advice, promoted,
  ///   `loadOneEvConstStore` proofs + `.dPrj` parent blocks, `loadModelAdviceStore`
  ///   `recBlock`, and `preloadIndRefsStore` 1-inductive assumed refs);
  /// - `verifyModelWitnessesStore` (`consts`: `verifyPromotedBlockStore`,
  ///   `verifyOneModelWitnessStore`, `walkModelDepPathAuxStore`,
  ///   `recMatchesBlockStore`, and `loadConstForWitStore`);
  /// - `preloadBlockRefsStore` (`List DigestWords` refs preloaded by
  ///   `blockIsModeledWithPreloadStore` during `findAssumedModeledMajorsStore`).
  fn extract_pure_verify_collector_consts<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    queries: &QueryMap<B>,
    memory: &Memory<B::Element>,
  ) -> HashSet<[u8; 32]> {
    let mut out = HashSet::new();
    let Some(pv) = &self.pure_verify_store else {
      return out;
    };
    let loaded_env_core = strip_ptr(&pv.loaded_env_ty).clone();
    let const_trie_core = strip_ptr(&pv.const_trie_ty).clone();
    let mut visited_ptrs: FxHashSet<(usize, usize)> = FxHashSet::default();
    let mut collect_owned_calls = 0usize;
    let mut verify_witnesses_calls = 0usize;
    let mut preload_block_refs_calls = 0usize;

    let mut in_buf: Vec<B::Element> = Vec::new();
    let mut out_buf: Vec<B::Element> = Vec::new();
    if let Some((fn_idx, result_ty)) = &pv.collect_owned_fn {
      queries.for_each_row_in(
        *fn_idx,
        &mut in_buf,
        &mut out_buf,
        |_, out_words, _| {
          collect_owned_calls += 1;
          let Some(((t0, w0), (t1, w1))) =
            self.decode_option_some_pair(field, memory, result_ty, out_words)
          else {
            return;
          };
          let env_pair = if strip_ptr(t0) == &loaded_env_core {
            Some((t0, w0))
          } else if strip_ptr(t1) == &loaded_env_core {
            Some((t1, w1))
          } else {
            None
          };
          let Some((env_ty, env_words)) = env_pair else {
            return;
          };
          if let Some((ct_ty, ct_words)) = self.extract_struct_field_by_core(
            field,
            memory,
            env_ty,
            env_words,
            &const_trie_core,
          ) {
            self.collect_radix_trie_keys(
              field,
              memory,
              ct_ty,
              ct_words,
              &mut visited_ptrs,
              &mut out,
            );
          }
        },
      );
    }
    let after_collect_owned = out.len();

    if let Some((fn_idx, result_ty)) = &pv.verify_witnesses_fn {
      queries.for_each_row_in(
        *fn_idx,
        &mut in_buf,
        &mut out_buf,
        |_, out_words, _| {
          verify_witnesses_calls += 1;
          let Some(((t0, w0), (t1, w1))) =
            self.decode_option_some_pair(field, memory, result_ty, out_words)
          else {
            return;
          };
          let ct_pair = if strip_ptr(t0) == &const_trie_core {
            Some((t0, w0))
          } else if strip_ptr(t1) == &const_trie_core {
            Some((t1, w1))
          } else {
            None
          };
          if let Some((ct_ty, ct_words)) = ct_pair {
            self.collect_radix_trie_keys(
              field,
              memory,
              ct_ty,
              ct_words,
              &mut visited_ptrs,
              &mut out,
            );
          }
        },
      );
    }
    let after_verify_witnesses = out.len();

    if let Some((fn_idx, list_off, list_ty, total_args_w)) =
      &pv.preload_block_refs_fn
    {
      let list_w = self.type_width(list_ty);
      let list_core = strip_ptr(list_ty).clone();
      queries.for_each_row_in(
        *fn_idx,
        &mut in_buf,
        &mut out_buf,
        |args, _, _| {
          preload_block_refs_calls += 1;
          if args.len() != *total_args_w {
            return;
          }
          let Some((ty_now, words_now)) = self.deref_and_unwrap(
            field,
            memory,
            list_ty,
            &args[*list_off..*list_off + list_w],
          ) else {
            return;
          };
          let Type::Enum { name } = ty_now else {
            return;
          };
          let Some(def) = self.enum_def(name) else {
            return;
          };
          let Some(&tag_word) = words_now.first() else {
            return;
          };
          let Ok(tag_u64) = field.try_to_u64(tag_word) else {
            return;
          };
          let Ok(tag) = usize::try_from(tag_u64) else {
            return;
          };
          let Some(ctor) = def.constructors.get(tag) else {
            return;
          };
          let Some(payload) = words_now.get(1..) else {
            return;
          };
          let live: Vec<&Type> =
            ctor.fields.iter().filter(|t| self.type_width(t) > 0).collect();
          if live.len() != 2 {
            return;
          }
          let w0 = self.type_width(live[0]);
          let w1 = self.type_width(live[1]);
          if payload.len() < w0 + w1 {
            return;
          }
          let head = if strip_ptr(live[0]) == &list_core {
            (live[1], &payload[w0..w0 + w1])
          } else {
            (live[0], &payload[..w0])
          };
          if let Some(addr) = self.decode_address(field, memory, head.0, head.1)
          {
            out.insert(addr);
          }
        },
      );
    }
    if demand_stats_enabled() {
      eprintln!(
        "[lazy-assumed] pure_verify collector demand: total={} (collect_owned={} from {} calls, +verify_witnesses={} from {} calls, +preload_block_refs={} from {} calls)",
        out.len(),
        after_collect_owned,
        collect_owned_calls,
        after_verify_witnesses.saturating_sub(after_collect_owned),
        verify_witnesses_calls,
        out.len().saturating_sub(after_verify_witnesses),
        preload_block_refs_calls,
      );
    }

    out
  }

  /// Extract the exact closed Channel-8 allowlist from one eager compiled
  /// execution record (`needed_assumed = None`).
  pub fn extract_needed_assumed<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    env: &ixon::Env,
    roles: &RoleMaps,
    owned: &[Address],
    record: &Execution<B>,
  ) -> DemandExtract {
    match self.extract_needed_assumed_from_tables(
      field,
      env,
      roles,
      owned,
      &record.queries,
      &record.memory,
      None,
    ) {
      EagerExtractOutcome::Prunable(extract) => extract,
      EagerExtractOutcome::KeepEager { .. } => unreachable!(),
    }
  }

  /// Like [`Self::extract_needed_assumed`], but short-circuits before the
  /// collector-trie walk and structural closure fixpoint whenever a provable
  /// lower bound on closed constants already reaches `max_closed_pct`% of
  /// `installed_count` (making re-execution impossible).
  pub fn extract_needed_assumed_if_prunable<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    env: &ixon::Env,
    roles: &RoleMaps,
    owned: &[Address],
    record: &Execution<B>,
    max_closed_pct: usize,
  ) -> EagerExtractOutcome {
    self.extract_needed_assumed_from_tables(
      field,
      env,
      roles,
      owned,
      &record.queries,
      &record.memory,
      Some(max_closed_pct),
    )
  }

  /// Extract the exact closed Channel-8 allowlist from an untrusted Pass-1
  /// [`DemandExecution`] (`needed_assumed = None`).
  pub fn extract_needed_assumed_demand<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    env: &ixon::Env,
    roles: &RoleMaps,
    owned: &[Address],
    record: &DemandExecution<B>,
  ) -> DemandExtract {
    match self.extract_needed_assumed_from_tables(
      field,
      env,
      roles,
      owned,
      &record.queries,
      &record.memory,
      None,
    ) {
      EagerExtractOutcome::Prunable(extract) => extract,
      EagerExtractOutcome::KeepEager { .. } => unreachable!(),
    }
  }

  #[allow(clippy::too_many_arguments)]
  fn extract_needed_assumed_from_tables<B: FieldBackend<Word = u64>>(
    &self,
    field: B,
    env: &ixon::Env,
    roles: &RoleMaps,
    owned: &[Address],
    queries: &QueryMap<B>,
    memory: &Memory<B::Element>,
    eager_keep_pct: Option<usize>,
  ) -> EagerExtractOutcome {
    // Pass 1: for each active `KeyTrie.find?` handle, find its shard-wide
    // immutable `FinalTrie` pointer (highest total `KeyTrie.find?` multiplicity).
    let mut in_buf: Vec<B::Element> = Vec::new();
    let mut out_buf: Vec<B::Element> = Vec::new();
    let mut active_handles: Vec<(usize, Vec<B::Element>, u64)> = Vec::new();
    for (h_idx, handle) in self.handles.iter().enumerate() {
      let prefix_w = handle.key_find_prefix_width;
      let trie_w = handle.key_find_trie_width;
      let key_w = handle.key_find_key_width;
      let total_key_args = prefix_w + trie_w + key_w;
      let mut trie_totals: FxHashMap<Vec<B::Element>, u64> =
        FxHashMap::default();
      queries.for_each_row_in(
        handle.key_find_fn,
        &mut in_buf,
        &mut out_buf,
        |args, _, mult| {
          if args.len() != total_key_args {
            return;
          }
          let trie_slice = &args[prefix_w..prefix_w + trie_w];
          if let Some(total) = trie_totals.get_mut(trie_slice) {
            *total += mult;
          } else {
            trie_totals.insert(trie_slice.to_vec(), mult);
          }
        },
      );
      if let Some((final_trie_words, handle_lookups)) =
        trie_totals.into_iter().max_by_key(|(_, total)| *total)
      {
        active_handles.push((h_idx, final_trie_words, handle_lookups));
      }
    }
    if active_handles.is_empty() {
      let collector_consts =
        self.extract_pure_verify_collector_consts(field, queries, memory);
      let needed =
        close_compiled_demanded(env, roles, owned, &collector_consts);
      return EagerExtractOutcome::Prunable(DemandExtract {
        needed,
        demanded_raw: 0,
        installed_count: 0,
        final_lookups: 0,
        overlay_hits: 0,
      });
    }
    let final_lookups: u64 =
      active_handles.iter().map(|(_, _, n)| *n).fold(0u64, u64::saturating_add);

    // Pass 2: learn the exact `role_enum_word -> Role::toIdx (0..107)` map
    // directly from each active handle's `RoleTrie.findGo` root calls, sharing
    // mappings across handles that share the same `role_find_role_ty`.
    let mut handle_role_maps: Vec<FxHashMap<u64, u8>> =
      Vec::with_capacity(active_handles.len());
    for (h_idx, final_trie_words, _) in &active_handles {
      let handle = &self.handles[*h_idx];
      let final_roles_words = self
        .extract_roles_trie_words(field, memory, handle, final_trie_words)
        .or_else(|| {
          let mut totals: FxHashMap<Vec<B::Element>, u64> =
            FxHashMap::default();
          let off = handle.role_find_idx_width + handle.role_find_role_width;
          let expected = off + handle.role_find_trie_width;
          queries.for_each_row_in(
            handle.role_find_fn,
            &mut in_buf,
            &mut out_buf,
            |args, _, mult| {
              if args.len() == expected {
                let slice = &args[off..];
                if let Some(total) = totals.get_mut(slice) {
                  *total += mult;
                } else {
                  totals.insert(slice.to_vec(), mult);
                }
              }
            },
          );
          totals.into_iter().max_by_key(|(_, total)| *total).map(|(k, _)| k)
        });

      let mut role_map: FxHashMap<u64, u8> = FxHashMap::default();
      if let Some(final_roles) = final_roles_words {
        let idx_w = handle.role_find_idx_width;
        let role_w = handle.role_find_role_width;
        let off = idx_w + role_w;
        let expected = off + handle.role_find_trie_width;
        queries.for_each_row_in(
          handle.role_find_fn,
          &mut in_buf,
          &mut out_buf,
          |args, _, _| {
            if args.len() != expected || args[off..] != final_roles[..] {
              return;
            }
            if let Some(idx_u64) = self.decode_scalar_u64(
              field,
              memory,
              &handle.role_find_idx_ty,
              &args[..idx_w],
            ) && let Ok(idx_u8) = u8::try_from(idx_u64)
              && idx_u8 < 108
              && let Some(role_word) = self.decode_scalar_u64(
                field,
                memory,
                &handle.role_find_role_ty,
                &args[idx_w..off],
              )
            {
              role_map.insert(role_word, idx_u8);
            }
          },
        );
      }
      handle_role_maps.push(role_map);
    }
    let mut merged_role_maps: Vec<(&Type, FxHashMap<u64, u8>)> = Vec::new();
    for (pos, (h_idx, _, _)) in active_handles.iter().enumerate() {
      let role_ty = &self.handles[*h_idx].role_find_role_ty;
      if let Some((_, dst)) =
        merged_role_maps.iter_mut().find(|(ty, _)| *ty == role_ty)
      {
        for (&k, &v) in &handle_role_maps[pos] {
          dst.entry(k).or_insert(v);
        }
      } else {
        merged_role_maps.push((role_ty, handle_role_maps[pos].clone()));
      }
    }
    for (pos, (h_idx, _, _)) in active_handles.iter().enumerate() {
      let role_ty = &self.handles[*h_idx].role_find_role_ty;
      if let Some((_, src)) =
        merged_role_maps.iter().find(|(ty, _)| *ty == role_ty)
      {
        for (&k, &v) in src {
          handle_role_maps[pos].entry(k).or_insert(v);
        }
      }
    }

    // Check whether any owned declaration is an inductive block, standalone
    // recursor, projection into an inductive/recursor block, or projection
    // definition targeting an assumed modeled structure (which promotes its
    // assumed major/target block to owned, so `checkNativeFast` /
    // `checkModeledFO` runs on temporary overlay tries).
    let has_owned_indc = owned.iter().any(|addr| {
      env.consts.get(addr).and_then(|lazy| lazy.value().get().ok()).is_some_and(
        |c| match &c.info {
          ConstantInfo::Recr(_)
          | ConstantInfo::IPrj(_)
          | ConstantInfo::CPrj(_)
          | ConstantInfo::RPrj(_) => true,
          ConstantInfo::Muts(ms) => ms
            .iter()
            .any(|m| matches!(m, MutConst::Indc(_) | MutConst::Recr(_))),
          _ => false,
        },
      ) || !proj_defn_target_blocks(env, addr).is_empty()
    });

    // Pass 3: collect multiplicities on each active handle's `final_trie_words`
    // (summing base/aux multiplicities across specialized handles, unioning
    // overlay hits when owned inductives are checked, and recording all
    // `!on_final` `Some` hits in `overlay_queried` to guide Phase-1 planning
    // closure).
    let mut base_counts: FxHashMap<RootKey, u64> = FxHashMap::default();
    let mut aux_counts: FxHashMap<DecodedKey, u64> = FxHashMap::default();
    let mut aux_demanded: FxHashSet<RootKey> = FxHashSet::default();
    let mut direct_aux_installed: FxHashMap<RootKey, u64> =
      FxHashMap::default();
    let mut overlay_demanded: FxHashSet<RootKey> = FxHashSet::default();
    let mut overlay_queried: FxHashSet<[u8; 32]> = FxHashSet::default();

    for (pos, (h_idx, final_trie_words, _)) in active_handles.iter().enumerate()
    {
      let handle = &self.handles[*h_idx];
      let role_map = &handle_role_maps[pos];
      let prefix_w = handle.key_find_prefix_width;
      let trie_w = handle.key_find_trie_width;
      let key_w = handle.key_find_key_width;
      let total_key_args = prefix_w + trie_w + key_w;
      let mut handle_direct_aux: FxHashMap<RootKey, u64> = FxHashMap::default();

      queries.for_each_row_in(
        handle.key_find_fn,
        &mut in_buf,
        &mut out_buf,
        |args, out_words, mult| {
          if args.len() != total_key_args {
            return;
          }
          if self.option_is_some(
            field,
            memory,
            &handle.key_find_result_ty,
            out_words,
          ) != Some(true)
          {
            return;
          }
          let on_final =
            args[prefix_w..prefix_w + trie_w] == final_trie_words[..];
          let Some(key) = self.decode_key(
            field,
            memory,
            &handle.key_find_key_ty,
            &args[prefix_w + trie_w..],
            role_map,
            0,
          ) else {
            return;
          };
          if on_final {
            match &key {
              DecodedKey::Id(raw) => {
                *base_counts.entry(RootKey::Id(*raw)).or_default() += mult;
              },
              DecodedKey::Role(r) => {
                *base_counts.entry(RootKey::Role(*r)).or_default() += mult;
              },
              DecodedKey::Aux { base, derived } => {
                let root = base.root();
                if derived.is_some() {
                  *aux_counts.entry(key.clone()).or_default() += mult;
                } else if mult >= 3 {
                  aux_demanded.insert(root.clone());
                }
                if matches!(
                  base.as_ref(),
                  DecodedKey::Id(_) | DecodedKey::Role(_)
                ) {
                  *handle_direct_aux.entry(root).or_default() += 1;
                }
              },
            }
          } else {
            // Non-final trie hit: either a Phase-1 planning lookup on `acc.trie`
            // (`inferStructFieldSortsAssumed`, `piResultSortAssumed`,
            // `finalizeAssumedExpr`, `tryProjRewriteDefn`, `buildAssumedRecRules`)
            // or a Phase-2 temporary overlay trie (`checkNativeFast` /
            // `checkModeledFO`). Always record in `overlay_queried` so Phase-1
            // closure can follow arbitrary-depth chains strictly within keys
            // actually queried during Pass 1.
            let root = key.root();
            let resolved = root_to_addr(&root, roles);
            if let Some(raw) = resolved {
              overlay_queried.insert(raw);
            }
            // Exclude single-hit `CPrj` probes from `buildAssumedRecRules` on
            // `acc.trie` during planning.
            let is_planning_ctor_probe = mult == 1
              && resolved.is_some_and(|raw| {
                Address::from_slice(&raw).ok().is_some_and(|a| {
                  env
                    .consts
                    .get(&a)
                    .and_then(|l| l.value().get().ok())
                    .is_some_and(|c| matches!(c.info, ConstantInfo::CPrj(_)))
                })
              });
            if !is_planning_ctor_probe {
              overlay_demanded.insert(root);
            }
          }
        },
      );

      for (root, count) in handle_direct_aux {
        let slot = direct_aux_installed.entry(root).or_default();
        *slot = (*slot).max(count);
      }
    }
    for (key, mult) in &aux_counts {
      if *mult >= 3 {
        aux_demanded.insert(key.root());
      }
    }

    // Resolve all installed base keys to their 32-byte Ixon addresses.
    let mut installed_addrs: FxHashMap<[u8; 32], (RootKey, u64)> =
      FxHashMap::default();
    for (root, mult) in &base_counts {
      if let Some(raw) = root_to_addr(root, roles) {
        let entry =
          installed_addrs.entry(raw).or_insert_with(|| (root.clone(), 0));
        entry.1 = entry.1.saturating_add(*mult);
      }
    }
    let installed_count = installed_addrs.len();
    // An assumed projection definition targeting an assumed modeled structure
    // block also promotes that block to owned (`findAssumedModeledMajors*`),
    // triggering `checkModeledFO` overlay tries even when `owned` itself has
    // no inductives, recursors, or projection definitions.
    let has_owned_indc = has_owned_indc
      || installed_addrs.keys().any(|raw| {
        Address::from_slice(raw)
          .ok()
          .is_some_and(|a| !proj_defn_target_blocks(env, &a).is_empty())
      });

    // Compute exact lower-bound `addedRecCtorsOkIdx` bumps for constructors of
    // single-inductive blocks whose recursor was installed in `FinalTrie`.
    let rec_ctor_bumps = compute_rec_ctor_bumps(env, &installed_addrs);

    let mut demanded: HashSet<[u8; 32]> = HashSet::new();
    let mut overlay_hits = 0usize;
    for (&raw, (root, mult)) in &installed_addrs {
      let rec_bump = rec_ctor_bumps.get(&raw).copied().unwrap_or(0);
      let base_no_aux = 2u64 + rec_bump;
      // Only consult `env.consts` / `env.models` for `aux_bump` when the
      // multiplicity sits right on the `base_no_aux + 1` boundary and the key
      // has a single direct `.aux` entry; otherwise `aux_bump ∈ {0, 1}` cannot
      // change `*mult > baseline`.
      let aux_bump = if *mult == base_no_aux + 1
        && direct_aux_installed.get(root).copied() == Some(1)
      {
        let is_modeled = Address::from_slice(&raw).ok().is_some_and(|addr| {
          let addr_modeled = |a: &Address| {
            env.models.records.contains_key(a)
              || env.models.payloads.get(a).is_some_and(|v| carries_model(v))
              || env.models.deps.get(a).is_some_and(|v| !v.is_empty())
          };
          if addr_modeled(&addr) {
            return true;
          }
          env.consts.get(&addr).and_then(|l| l.value().get().ok()).is_some_and(
            |c| match &c.info {
              ConstantInfo::IPrj(ip) => addr_modeled(&ip.block),
              _ => false,
            },
          )
        });
        // For a non-modeled assumed 1-ctor structure (`IPrj`), `.projTable` is
        // the only direct `.aux` key `ClaimVerify` installs, contributing +1
        // lookup via `addedNoBackAuxOneIdx`. Suppress `aux_bump` for non-`IPrj`
        // constants present in `env` while preserving it for synthetic/empty envs.
        let may_have_proj_table = !is_modeled
          && Address::from_slice(&raw).ok().is_none_or(|addr| {
            env
              .consts
              .get(&addr)
              .and_then(|l| l.value().get().ok())
              .is_none_or(|c| matches!(c.info, ConstantInfo::IPrj(_)))
          });
        u64::from(may_have_proj_table)
      } else {
        0
      };
      let baseline = base_no_aux + aux_bump;

      if *mult > baseline || aux_demanded.contains(root) {
        demanded.insert(raw);
      } else if has_owned_indc && overlay_demanded.contains(root) {
        demanded.insert(raw);
        overlay_hits += 1;
      }
    }

    let demanded_raw = demanded.len();
    if let Some(max_pct) = eager_keep_pct
      && installed_count > 0
    {
      let mut extra_owned: FxHashSet<&[u8; 32]> = FxHashSet::default();
      for addr in owned {
        let raw = addr.as_bytes();
        if !demanded.contains(raw) {
          extra_owned.insert(raw);
        }
      }
      let lower_bound_closed = demanded_raw + extra_owned.len();
      if lower_bound_closed.saturating_mul(100)
        >= installed_count.saturating_mul(max_pct)
      {
        return EagerExtractOutcome::KeepEager {
          demanded_raw,
          installed_count,
          lower_bound_closed,
        };
      }
    }

    let collector_consts =
      self.extract_pure_verify_collector_consts(field, queries, memory);
    if !has_owned_indc
      && collector_consts.iter().any(|raw| {
        Address::from_slice(raw)
          .ok()
          .is_some_and(|a| !proj_defn_target_blocks(env, &a).is_empty())
      })
    {
      for (&raw, (root, _)) in &installed_addrs {
        if !demanded.contains(&raw) && overlay_demanded.contains(root) {
          demanded.insert(raw);
          overlay_hits += 1;
        }
      }
    }
    let demanded_raw = demanded.len();
    demanded.extend(collector_consts);
    if let Some(max_pct) = eager_keep_pct
      && installed_count > 0
    {
      let mut extra_owned: FxHashSet<&[u8; 32]> = FxHashSet::default();
      for addr in owned {
        let raw = addr.as_bytes();
        if !demanded.contains(raw) {
          extra_owned.insert(raw);
        }
      }
      let lower_bound_closed = demanded.len() + extra_owned.len();
      if lower_bound_closed.saturating_mul(100)
        >= installed_count.saturating_mul(max_pct)
      {
        return EagerExtractOutcome::KeepEager {
          demanded_raw,
          installed_count,
          lower_bound_closed,
        };
      }
    }
    let needed = close_compiled_demanded_for_params(
      env,
      roles,
      owned,
      &demanded,
      |raw| installed_addrs.contains_key(raw),
      &overlay_queried,
    );
    EagerExtractOutcome::Prunable(DemandExtract {
      needed,
      demanded_raw,
      installed_count,
      final_lookups,
      overlay_hits,
    })
  }
}

fn root_to_addr(root: &RootKey, roles: &RoleMaps) -> Option<[u8; 32]> {
  match root {
    RootKey::Id(raw) => Some(*raw),
    RootKey::Role(idx) => {
      let role = Role::from_index(*idx)?;
      roles.addr_by_role.get(&role).copied()
    },
  }
}

/// For every installed recursor (`Recr` or `RPrj`) targeting a single-inductive
/// mutual block whose rule count matches the inductive's constructor count,
/// `addedRecCtorsOkIdx` performs exactly one `KeyTrie.find?` lookup per
/// constructor. Multi-inductive or mismatched blocks return 0 (conservative
/// lower bound: never causes a false negative).
fn compute_rec_ctor_bumps(
  env: &ixon::Env,
  installed: &FxHashMap<[u8; 32], (RootKey, u64)>,
) -> FxHashMap<[u8; 32], u64> {
  let mut block_to_installed_cprjs: FxHashMap<[u8; 32], Vec<[u8; 32]>> =
    FxHashMap::default();
  for &raw in installed.keys() {
    if let Ok(addr) = Address::from_slice(&raw)
      && let Some(lazy) = env.consts.get(&addr)
      && let Ok(c) = lazy.value().get()
      && let ConstantInfo::CPrj(cp) = &c.info
    {
      block_to_installed_cprjs
        .entry(*cp.block.as_bytes())
        .or_default()
        .push(raw);
    }
  }

  let mut bumps: FxHashMap<[u8; 32], u64> = FxHashMap::default();
  for &raw in installed.keys() {
    let Ok(addr) = Address::from_slice(&raw) else {
      continue;
    };
    let Some(lazy) = env.consts.get(&addr) else {
      continue;
    };
    let Ok(c) = lazy.value().get() else {
      continue;
    };
    let (block_addr, rule_count) = match &c.info {
      ConstantInfo::RPrj(rp) => {
        let Some(blk_lazy) = env.consts.get(&rp.block) else {
          continue;
        };
        let Ok(blk_c) = blk_lazy.value().get() else {
          continue;
        };
        let ConstantInfo::Muts(ms) = &blk_c.info else {
          continue;
        };
        let Some(MutConst::Recr(r)) =
          usize::try_from(rp.idx).ok().and_then(|i| ms.get(i))
        else {
          continue;
        };
        (rp.block.clone(), r.rules.len())
      },
      ConstantInfo::Recr(r) => {
        let Some(major_block) = rec_major_block_of_rec(env, &c, r) else {
          continue;
        };
        (major_block, r.rules.len())
      },
      _ => continue,
    };
    if rule_count == 0 {
      continue;
    }
    let Some(blk_lazy) = env.consts.get(&block_addr) else {
      continue;
    };
    let Ok(blk_c) = blk_lazy.value().get() else {
      continue;
    };
    let ConstantInfo::Muts(ms) = &blk_c.info else {
      continue;
    };
    let mut inds = ms.iter().filter_map(|m| match m {
      MutConst::Indc(ind) => Some(ind),
      _ => None,
    });
    let Some(ind) = inds.next() else {
      continue;
    };
    if inds.next().is_some() || ind.ctors.len() != rule_count {
      continue;
    }
    if let Some(cprjs) = block_to_installed_cprjs.get(block_addr.as_bytes()) {
      for &cprj in cprjs {
        *bumps.entry(cprj).or_default() += 1;
      }
    }
  }
  bumps
}

// ============================================================================
// Pure structural demand closure (mirrorable directly in Lean `DemandTrace`)
// ============================================================================

fn const_exists(env: &ixon::Env, addr: &Address) -> bool {
  env.consts.contains_key(addr) || env.models.records.contains_key(addr)
}

fn expr_has_lits(
  sharing: &[std::sync::Arc<Expr>],
  roots: &[&Expr],
) -> (bool, bool) {
  let mut visited = vec![false; sharing.len()];
  let mut stack: Vec<&Expr> = roots.to_vec();
  let mut has_nat = false;
  let mut has_str = false;
  while let Some(e) = stack.pop() {
    match e {
      Expr::Nat(_) => has_nat = true,
      Expr::Str(_) => has_str = true,
      Expr::Share(idx) => {
        if let Ok(i) = usize::try_from(*idx)
          && let Some(slot) = visited.get_mut(i)
          && !*slot
        {
          *slot = true;
          stack.push(sharing[i].as_ref());
        }
      },
      Expr::App(a, b) | Expr::Lam(a, b) | Expr::All(a, b) => {
        stack.push(a.as_ref());
        stack.push(b.as_ref());
      },
      Expr::Let(_, _, t, v, b) => {
        stack.push(t.as_ref());
        stack.push(v.as_ref());
        stack.push(b.as_ref());
      },
      Expr::Prj(_, _, x) => stack.push(x.as_ref()),
      Expr::Sort(_) | Expr::Var(_) | Expr::Ref(_, _) | Expr::Rec(_, _) => {},
    }
    if has_nat && has_str {
      break;
    }
  }
  (has_nat, has_str)
}

fn const_has_lits(constant: &Constant) -> (bool, bool) {
  let mut roots: Vec<&Expr> = Vec::new();
  match &constant.info {
    ConstantInfo::Defn(d) => {
      roots.push(d.typ.as_ref());
      roots.push(d.value.as_ref());
    },
    ConstantInfo::Recr(r) => {
      roots.push(r.typ.as_ref());
      for rule in &r.rules {
        roots.push(rule.rhs.as_ref());
      }
    },
    ConstantInfo::Axio(a) => roots.push(a.typ.as_ref()),
    ConstantInfo::Quot(q) => roots.push(q.typ.as_ref()),
    ConstantInfo::Muts(ms) => {
      for m in ms {
        match m {
          MutConst::Defn(d) => {
            roots.push(d.typ.as_ref());
            roots.push(d.value.as_ref());
          },
          MutConst::Indc(ind) => {
            roots.push(ind.typ.as_ref());
            for ctor in &ind.ctors {
              roots.push(ctor.typ.as_ref());
            }
          },
          MutConst::Recr(r) => {
            roots.push(r.typ.as_ref());
            for rule in &r.rules {
              roots.push(rule.rhs.as_ref());
            }
          },
        }
      }
    },
    ConstantInfo::CPrj(_)
    | ConstantInfo::RPrj(_)
    | ConstantInfo::IPrj(_)
    | ConstantInfo::DPrj(_) => {},
  }
  expr_has_lits(&constant.sharing, &roots)
}

fn lit_implicit_roles(has_nat: bool, has_str: bool) -> &'static [Role] {
  const STR_ROLES: &[Role] = &[
    Role::Nat,
    Role::NatZero,
    Role::NatSucc,
    Role::String,
    Role::StringOfList,
    Role::List,
    Role::ListNil,
    Role::ListCons,
    Role::Char,
    Role::CharOfNat,
  ];
  const NAT_ROLES: &[Role] = &[Role::Nat, Role::NatZero, Role::NatSucc];
  if has_str {
    STR_ROLES
  } else if has_nat {
    NAT_ROLES
  } else {
    &[]
  }
}

fn univ_eval_one(u: &Univ) -> u64 {
  match u {
    Univ::Zero => 0,
    Univ::Succ(x) => univ_eval_one(x).saturating_add(1),
    Univ::Max(a, b) => univ_eval_one(a).max(univ_eval_one(b)),
    Univ::IMax(a, b) => {
      let bv = univ_eval_one(b);
      if bv == 0 { 0 } else { univ_eval_one(a).max(bv) }
    },
    Univ::Var(_) => 1,
  }
}

fn unwrap_share<'a>(
  sharing: &'a [std::sync::Arc<Expr>],
  mut e: &'a Expr,
) -> &'a Expr {
  for _ in 0..64 {
    let Expr::Share(idx) = e else {
      break;
    };
    let Some(next) = usize::try_from(*idx).ok().and_then(|i| sharing.get(i))
    else {
      break;
    };
    e = next.as_ref();
  }
  e
}

/// True iff an assumed 1-ctor inductive requires `FinalTrie` lookups during
/// `ClaimVerify.buildAssumedMutsIndCis` (`piResultSortAssumed` on a
/// `def`-hidden Pi/Sort return type, or `inferStructFieldSortsAssumed` on a
/// zero-index `Prop`-sorted structure).
fn indc_needs_env_lookup(constant: &Constant, ind: &Inductive) -> bool {
  if ind.ctors.len() != 1 {
    return false;
  }
  let Some(n_binders) = ind.params.checked_add(ind.indices) else {
    return true;
  };
  let mut cur = unwrap_share(&constant.sharing, ind.typ.as_ref());
  let mut rem = n_binders;
  while rem > 0 {
    match cur {
      Expr::All(_, body) => {
        cur = unwrap_share(&constant.sharing, body.as_ref());
        rem -= 1;
      },
      _ => return true,
    }
  }
  match cur {
    Expr::Sort(uidx) => {
      ind.indices == 0
        && usize::try_from(*uidx)
          .ok()
          .and_then(|i| constant.univs.get(i))
          .is_none_or(|u| univ_eval_one(u) == 0)
    },
    _ => true,
  }
}

fn expr_has_all_or_lam(
  sharing: &[std::sync::Arc<Expr>],
  roots: &[&Expr],
) -> bool {
  let mut visited = vec![false; sharing.len()];
  let mut stack: Vec<&Expr> = roots.to_vec();
  while let Some(e) = stack.pop() {
    match e {
      Expr::All(_, _) | Expr::Lam(_, _) => return true,
      Expr::Share(idx) => {
        if let Ok(i) = usize::try_from(*idx)
          && let Some(slot) = visited.get_mut(i)
          && !*slot
        {
          *slot = true;
          stack.push(sharing[i].as_ref());
        }
      },
      Expr::App(a, b) => {
        stack.push(a.as_ref());
        stack.push(b.as_ref());
      },
      Expr::Let(_, _, t, v, b) => {
        stack.push(t.as_ref());
        stack.push(v.as_ref());
        stack.push(b.as_ref());
      },
      Expr::Prj(_, _, x) => stack.push(x.as_ref()),
      Expr::Sort(_)
      | Expr::Var(_)
      | Expr::Ref(_, _)
      | Expr::Rec(_, _)
      | Expr::Nat(_)
      | Expr::Str(_) => {},
    }
  }
  false
}

fn const_has_all_or_lam(constant: &Constant) -> bool {
  let mut roots: Vec<&Expr> = Vec::new();
  match &constant.info {
    ConstantInfo::Defn(d) => {
      roots.push(d.typ.as_ref());
      if d.kind == DefKind::Definition {
        roots.push(d.value.as_ref());
      }
    },
    ConstantInfo::Recr(r) => {
      roots.push(r.typ.as_ref());
      for rule in &r.rules {
        roots.push(rule.rhs.as_ref());
      }
    },
    ConstantInfo::Axio(a) => roots.push(a.typ.as_ref()),
    ConstantInfo::Quot(q) => roots.push(q.typ.as_ref()),
    ConstantInfo::Muts(ms) => {
      for m in ms {
        match m {
          MutConst::Defn(d) => {
            roots.push(d.typ.as_ref());
            if d.kind == DefKind::Definition {
              roots.push(d.value.as_ref());
            }
          },
          MutConst::Indc(ind) => {
            roots.push(ind.typ.as_ref());
            for ctor in &ind.ctors {
              roots.push(ctor.typ.as_ref());
            }
          },
          MutConst::Recr(r) => {
            roots.push(r.typ.as_ref());
            for rule in &r.rules {
              roots.push(rule.rhs.as_ref());
            }
          },
        }
      }
    },
    ConstantInfo::CPrj(_)
    | ConstantInfo::RPrj(_)
    | ConstantInfo::IPrj(_)
    | ConstantInfo::DPrj(_) => {},
  }
  expr_has_all_or_lam(&constant.sharing, &roots)
}

fn const_has_undecided_or_unannot(constant: &Constant) -> bool {
  constant.binders.iter().any(|block| {
    block.nodes.iter().any(|n| matches!(n, BinderNode::Undecided(_)))
  }) || (constant.binders.is_empty() && const_has_all_or_lam(constant))
}

fn is_iprj_const(env: &ixon::Env, addr: &Address) -> bool {
  env
    .consts
    .get(addr)
    .and_then(|lazy| lazy.value().get().ok())
    .is_some_and(|c| matches!(c.info, ConstantInfo::IPrj(_)))
}

/// If `d` is a safe projection definition `fun p⃗ self => .proj T i self`
/// targeting a modeled 1-ctor zero-index structure block, return
/// `(iprj_addr, target_blk)` (mirroring `ClaimVerify.wProjDefnTarget?` and
/// `checkProjTargetAssumedModeledStore`).
fn proj_defn_target_of_def(
  env: &ixon::Env,
  constant: &Constant,
  d: &Definition,
) -> Option<(Address, Address)> {
  if d.kind != DefKind::Definition || d.safety != DefinitionSafety::Safe {
    return None;
  }
  let mut cur = unwrap_share(&constant.sharing, d.value.as_ref());
  for _ in 0..256 {
    let Expr::Lam(_, body) = cur else {
      break;
    };
    cur = unwrap_share(&constant.sharing, body.as_ref());
  }
  let Expr::Prj(ref_idx, fidx, inner) = cur else {
    return None;
  };
  if !matches!(unwrap_share(&constant.sharing, inner.as_ref()), Expr::Var(0)) {
    return None;
  }
  let iprj_addr =
    usize::try_from(*ref_idx).ok().and_then(|i| constant.refs.get(i))?;
  let iprj_c = env.consts.get(iprj_addr)?.value().get().ok()?;
  let ConstantInfo::IPrj(ip) = &iprj_c.info else {
    return None;
  };
  let blk = &ip.block;
  let is_modeled = env.models.deps.get(blk).is_some_and(|v| !v.is_empty())
    || env.models.payloads.get(blk).is_some_and(|v| carries_model(v));
  if !is_modeled {
    return None;
  }
  let blk_c = env.consts.get(blk)?.value().get().ok()?;
  let ConstantInfo::Muts(ms) = &blk_c.info else {
    return None;
  };
  let MutConst::Indc(ind) =
    usize::try_from(ip.idx).ok().and_then(|i| ms.get(i))?
  else {
    return None;
  };
  if ind.indices != 0 || d.lvls != ind.lvls || ind.ctors.len() != 1 {
    return None;
  }
  let ct = &ind.ctors[0];
  if ct.params != ind.params || *fidx >= ct.fields {
    return None;
  }
  Some((iprj_addr.clone(), blk.clone()))
}

/// Return all `(iprj_addr, blk)` pairs for assumed/modeled structure blocks
/// targeted by projection definitions in `addr` (singleton `Defn`, `DPrj`, or
/// `Muts` definition block), mirroring
/// `findAssumedModeledMajorsStore`.
fn proj_defn_target_blocks(
  env: &ixon::Env,
  addr: &Address,
) -> Vec<(Address, Address)> {
  let Some(constant) =
    env.consts.get(addr).and_then(|lazy| lazy.value().get().ok())
  else {
    return Vec::new();
  };
  match &constant.info {
    ConstantInfo::Defn(d) => {
      proj_defn_target_of_def(env, &constant, d).into_iter().collect()
    },
    ConstantInfo::DPrj(dp) => {
      let Some(blk_c) =
        env.consts.get(&dp.block).and_then(|lazy| lazy.value().get().ok())
      else {
        return Vec::new();
      };
      let ConstantInfo::Muts(ms) = &blk_c.info else {
        return Vec::new();
      };
      let Some(MutConst::Defn(d)) =
        usize::try_from(dp.idx).ok().and_then(|i| ms.get(i))
      else {
        return Vec::new();
      };
      proj_defn_target_of_def(env, &blk_c, d).into_iter().collect()
    },
    ConstantInfo::Muts(ms) => {
      let mut out = Vec::new();
      for m in ms {
        if let MutConst::Defn(d) = m
          && let Some(pair) = proj_defn_target_of_def(env, &constant, d)
          && !out.contains(&pair)
        {
          out.push(pair);
        }
      }
      out
    },
    _ => Vec::new(),
  }
}

/// Collect all constants directly reachable from `addr` during Phase-1
/// planning (`inferFinal` / `whnfFinal` / `isDefEqFinal` / `annotateFinal` /
/// `tryProjRewriteDefn`): direct `refs`, parent block `refs` and sibling
/// projections for projections (`DPrj`/`IPrj`/`CPrj`/`RPrj`), member
/// projections for `Muts`, literal implicit roles, `Quot -> Eq`, and modeled
/// projection target blocks/deps.
fn overlay_edges_of(
  env: &ixon::Env,
  roles: &RoleMaps,
  addr: &Address,
) -> Vec<[u8; 32]> {
  let mut out: Vec<[u8; 32]> = Vec::new();
  let Some(constant) = env
    .consts
    .get(addr)
    .and_then(|l| l.value().get().ok())
    .or_else(|| env.models.records.get(addr).and_then(|l| l.get().ok()))
  else {
    return out;
  };
  let collect_const_edges =
    |owner_addr: &Address, c: &Constant, out: &mut Vec<[u8; 32]>| {
      let mut edges = Vec::new();
      ixon::Env::closure_edges(owner_addr, c, &mut edges);
      for e in &edges {
        if const_exists(env, e) {
          out.push(*e.as_bytes());
        }
      }
      let (has_nat, has_str) = const_has_lits(c);
      for &imp in lit_implicit_roles(has_nat, has_str) {
        if let Some(&imp_raw) = roles.addr_by_role.get(&imp) {
          out.push(imp_raw);
        }
      }
      if matches!(c.info, ConstantInfo::Quot(_))
        && let Some(&eq_raw) = roles.addr_by_role.get(&Role::Eq)
      {
        out.push(eq_raw);
      }
      if let Some(&role) = roles.role_by_addr.get(owner_addr.as_bytes()) {
        for &imp in assumed_role_implicit_roles(role) {
          if let Some(&imp_raw) = roles.addr_by_role.get(&imp) {
            out.push(imp_raw);
          }
        }
      }
    };
  let proj_block = match &constant.info {
    ConstantInfo::DPrj(p) => Some((&p.block, false)),
    ConstantInfo::IPrj(p) => Some((&p.block, true)),
    ConstantInfo::CPrj(p) => Some((&p.block, true)),
    ConstantInfo::RPrj(p) => Some((&p.block, true)),
    _ => None,
  };
  if let Some((blk, include_block)) = proj_block {
    if include_block && const_exists(env, blk) {
      out.push(*blk.as_bytes());
    }
    if let Some(blk_c) = env.consts.get(blk).and_then(|l| l.value().get().ok())
    {
      collect_const_edges(blk, &blk_c, &mut out);
    }
  } else {
    collect_const_edges(addr, &constant, &mut out);
  }
  for (iprj, blk) in proj_defn_target_blocks(env, addr) {
    if const_exists(env, &iprj) {
      out.push(*iprj.as_bytes());
    }
    if const_exists(env, &blk) {
      out.push(*blk.as_bytes());
    }
    if let Some(deps) = env.models.deps.get(&blk) {
      for dep in deps {
        if const_exists(env, dep) {
          out.push(*dep.as_bytes());
        }
      }
    }
  }
  out
}

/// Extract the major inductive block address targeted by a standalone recursor
/// `r` (mirroring `ClaimVerify.wRecMajorIndAddr?` + `IPrj.block`).
fn rec_major_block_of_rec(
  env: &ixon::Env,
  constant: &Constant,
  r: &Recursor,
) -> Option<Address> {
  let major_idx = r
    .params
    .checked_add(r.motives)?
    .checked_add(r.minors)?
    .checked_add(r.indices)?;
  let mut cur = unwrap_share(&constant.sharing, r.typ.as_ref());
  for _ in 0..major_idx {
    let Expr::All(_, body) = cur else {
      return None;
    };
    cur = unwrap_share(&constant.sharing, body.as_ref());
  }
  let Expr::All(dom, _) = cur else {
    return None;
  };
  let mut head = unwrap_share(&constant.sharing, dom.as_ref());
  for _ in 0..128 {
    let Expr::App(f, _) = head else {
      break;
    };
    head = unwrap_share(&constant.sharing, f.as_ref());
  }
  let Expr::Ref(idx, _) = head else {
    return None;
  };
  let iprj_addr =
    usize::try_from(*idx).ok().and_then(|i| constant.refs.get(i))?;
  let iprj_c = env.consts.get(iprj_addr)?.value().get().ok()?;
  match &iprj_c.info {
    ConstantInfo::IPrj(ip) => Some(ip.block.clone()),
    _ => None,
  }
}

/// For a standalone `Recr` or pure-recursor `Muts` block, return its major
/// inductive block address (if any), mirroring `ClaimVerify`'s `D2′`
/// promotion of the major block so `IxCK` kernel-checks the recursor.
fn rec_major_block(env: &ixon::Env, addr: &Address) -> Option<Address> {
  let constant = env.consts.get(addr)?.value().get().ok()?;
  match &constant.info {
    ConstantInfo::Recr(r) => rec_major_block_of_rec(env, &constant, r),
    ConstantInfo::Muts(ms)
      if !ms.is_empty()
        && ms.iter().all(|m| matches!(m, MutConst::Recr(_))) =>
    {
      ms.iter().find_map(|m| match m {
        MutConst::Recr(r) => rec_major_block_of_rec(env, &constant, r),
        _ => None,
      })
    },
    _ => None,
  }
}

struct ClosureMeta {
  owner_block: Option<Address>,
  refs: Vec<Address>,
  closure_edges: Vec<Address>,
  walk_edges: Vec<Address>,
  is_recr_or_has_recr: bool,
  is_modeled_indc: bool,
  has_prop_struct_indc: bool,
  has_undecided_binders: bool,
  needs_unannot_fallback: bool,
  is_unfoldable_defn: bool,
  is_dprj: bool,
  is_rprj: bool,
  is_model_record: bool,
  has_nat_lit: bool,
  has_str_lit: bool,
}

fn extract_meta(
  addr: &Address,
  lazy: &LazyConstant,
  is_model_record: bool,
  is_modeled_indc: bool,
  want_full_edges: bool,
) -> ClosureMeta {
  let owner_block = check_block(addr, lazy).ok();
  let Ok(constant) = lazy.get() else {
    return ClosureMeta {
      owner_block,
      refs: Vec::new(),
      closure_edges: Vec::new(),
      walk_edges: Vec::new(),
      is_recr_or_has_recr: false,
      is_modeled_indc,
      has_prop_struct_indc: false,
      has_undecided_binders: false,
      needs_unannot_fallback: false,
      is_unfoldable_defn: false,
      is_dprj: false,
      is_rprj: false,
      is_model_record,
      has_nat_lit: false,
      has_str_lit: false,
    };
  };
  let is_recr_or_has_recr = match &constant.info {
    ConstantInfo::Recr(_) => true,
    ConstantInfo::Muts(ms) => ms.iter().any(|m| matches!(m, MutConst::Recr(_))),
    _ => false,
  };
  let has_prop_struct_indc = match &constant.info {
    ConstantInfo::Muts(ms) => ms.iter().any(|m| {
      matches!(m, MutConst::Indc(ind) if indc_needs_env_lookup(&constant, ind))
    }),
    _ => false,
  };
  let has_undecided_binders = constant.binders.iter().any(|block| {
    block.nodes.iter().any(|n| matches!(n, BinderNode::Undecided(_)))
  });
  let needs_unannot_fallback =
    constant.binders.is_empty() && const_has_all_or_lam(&constant);
  let is_unfoldable_defn = match &constant.info {
    ConstantInfo::Defn(d) => d.kind == DefKind::Definition,
    ConstantInfo::Muts(ms) => ms
      .iter()
      .any(|m| matches!(m, MutConst::Defn(d) if d.kind == DefKind::Definition)),
    _ => false,
  };
  let is_dprj = matches!(&constant.info, ConstantInfo::DPrj(_));
  let is_rprj = matches!(&constant.info, ConstantInfo::RPrj(_));
  let mut closure_edges = Vec::new();
  let mut walk_edges = Vec::new();
  let (has_nat_lit, has_str_lit) = if want_full_edges || is_model_record {
    ixon::Env::closure_edges(addr, &constant, &mut closure_edges);
    ixon::shard_claim::walk_edges(&constant, &mut walk_edges);
    const_has_lits(&constant)
  } else {
    (false, false)
  };
  let refs = if closure_edges.is_empty()
    && (is_recr_or_has_recr
      || is_modeled_indc
      || has_prop_struct_indc
      || has_undecided_binders
      || needs_unannot_fallback
      || is_unfoldable_defn)
  {
    if is_unfoldable_defn && matches!(&constant.info, ConstantInfo::Muts(_)) {
      let mut edges = Vec::new();
      ixon::Env::closure_edges(addr, &constant, &mut edges);
      edges
    } else {
      constant.refs.clone()
    }
  } else {
    Vec::new()
  };
  ClosureMeta {
    owner_block,
    refs,
    closure_edges,
    walk_edges,
    is_recr_or_has_recr,
    is_modeled_indc,
    has_prop_struct_indc,
    has_undecided_binders,
    needs_unannot_fallback,
    is_unfoldable_defn,
    is_dprj,
    is_rprj,
    is_model_record,
    has_nat_lit,
    has_str_lit,
  }
}

fn lookup_meta(
  env: &ixon::Env,
  addr: &Address,
  want_full_edges: bool,
) -> Option<ClosureMeta> {
  let is_modeled_indc =
    env.models.payloads.get(addr).is_some_and(|v| carries_model(v))
      || env.models.deps.get(addr).is_some_and(|v| !v.is_empty());
  if let Some(lazy) = env.consts.get(addr) {
    return Some(extract_meta(
      addr,
      lazy.value(),
      false,
      is_modeled_indc,
      want_full_edges,
    ));
  }
  env
    .models
    .records
    .get(addr)
    .map(|lazy| extract_meta(addr, lazy, true, false, want_full_edges))
}

/// Pure structural closure of the compiled-demanded constant set `demanded`
/// together with the shard's `owned` constants.
///
/// Unlike hand-written `IxVM` workarounds, no native-op body unfolding hacks
/// are needed because `demanded` already comes directly from compiled `IxCK`'s
/// own `KeyTrie.find?` queries.
pub fn close_compiled_demanded(
  env: &ixon::Env,
  roles: &RoleMaps,
  owned: &[Address],
  demanded: &HashSet<[u8; 32]>,
) -> HashSet<[u8; 32]> {
  close_compiled_demanded_with_overlay(env, roles, owned, demanded, None)
}

fn close_compiled_demanded_with_overlay(
  env: &ixon::Env,
  roles: &RoleMaps,
  owned: &[Address],
  demanded: &HashSet<[u8; 32]>,
  overlay_queried: Option<&FxHashSet<[u8; 32]>>,
) -> HashSet<[u8; 32]> {
  let asm_set: HashSet<[u8; 32]> = ixon::shard_claim::thin_frontier(env, owned)
    .into_iter()
    .map(|a| *a.as_bytes())
    .collect();
  let mut needed: HashSet<[u8; 32]> =
    HashSet::with_capacity(demanded.len() + owned.len() * 2);
  let mut queue: Vec<[u8; 32]> = Vec::with_capacity(needed.capacity());
  let mut full_ref_roots: HashSet<[u8; 32]> =
    HashSet::with_capacity(owned.len());
  let mut native_major_roots: HashSet<[u8; 32]> = HashSet::new();
  let mut model_roots: HashSet<[u8; 32]> = HashSet::new();
  let mut ev_roots: HashSet<[u8; 32]> = HashSet::new();

  for &raw in demanded {
    if needed.insert(raw) {
      queue.push(raw);
    }
  }
  for addr in owned {
    let raw = *addr.as_bytes();
    full_ref_roots.insert(raw);
    if needed.insert(raw) {
      queue.push(raw);
    }
    if let Some(&role) = roles.role_by_addr.get(&raw)
      && (48..=55).contains(&role.index())
      && let Some(proofs) = roles.ev_proofs_by_role.get(&role)
    {
      for &p_raw in proofs {
        ev_roots.insert(p_raw);
        if needed.insert(p_raw) {
          queue.push(p_raw);
        }
      }
    }
  }

  let mut defn_queue: Vec<([u8; 32], u8)> = Vec::new();
  let mut defn_best_depth: HashMap<[u8; 32], u8> = HashMap::new();
  let mut overlay_queue: Vec<[u8; 32]> = Vec::new();
  let mut overlay_visited: HashSet<[u8; 32]> = HashSet::new();
  let mut expanded: HashSet<[u8; 32]> = HashSet::new();

  let push_needed = |raw: [u8; 32],
                     needed: &mut HashSet<[u8; 32]>,
                     queue: &mut Vec<[u8; 32]>| {
    if needed.insert(raw) {
      queue.push(raw);
    }
  };
  let promote = |raw: [u8; 32],
                 set: &mut HashSet<[u8; 32]>,
                 expanded: &mut HashSet<[u8; 32]>,
                 needed: &mut HashSet<[u8; 32]>,
                 queue: &mut Vec<[u8; 32]>| {
    if set.insert(raw) && expanded.remove(&raw) {
      queue.push(raw);
    }
    if needed.insert(raw) {
      queue.push(raw);
    }
  };
  let push_defn = |raw: [u8; 32],
                   depth: u8,
                   defn_best_depth: &mut HashMap<[u8; 32], u8>,
                   defn_queue: &mut Vec<([u8; 32], u8)>| {
    if depth == 0 {
      return;
    }
    let prev = defn_best_depth.get(&raw).copied().unwrap_or(0);
    if depth > prev {
      defn_best_depth.insert(raw, depth);
      defn_queue.push((raw, depth));
    }
  };
  let push_overlay = |raw: [u8; 32],
                      overlay_visited: &mut HashSet<[u8; 32]>,
                      overlay_queue: &mut Vec<[u8; 32]>| {
    if overlay_visited.insert(raw) {
      overlay_queue.push(raw);
    }
  };

  loop {
    while let Some(raw) = queue.pop() {
      if !expanded.insert(raw) {
        continue;
      }
      let Ok(addr) = Address::from_slice(&raw) else {
        continue;
      };
      let is_full_root = full_ref_roots.contains(&raw);
      let is_native_major = native_major_roots.contains(&raw);
      let is_ev_root = ev_roots.contains(&raw);
      let is_model_root = model_roots.contains(&raw);
      if (is_full_root || is_model_root || is_ev_root)
        && let Some(deps) = env.models.deps.get(&addr)
      {
        for dep in deps {
          if const_exists(env, dep) {
            promote(
              *dep.as_bytes(),
              &mut model_roots,
              &mut expanded,
              &mut needed,
              &mut queue,
            );
          }
        }
      }
      if let Some(&role) = roles.role_by_addr.get(&raw) {
        let is_owned_node = is_full_root || is_ev_root || is_model_root;
        let imp_roles = if is_owned_node {
          role_implicit_roles(role)
        } else {
          assumed_role_implicit_roles(role)
        };
        for &imp in imp_roles {
          if let Some(&imp_raw) = roles.addr_by_role.get(&imp) {
            if is_owned_node && !asm_set.contains(&imp_raw) {
              promote(
                imp_raw,
                &mut full_ref_roots,
                &mut expanded,
                &mut needed,
                &mut queue,
              );
            } else {
              push_needed(imp_raw, &mut needed, &mut queue);
            }
          }
        }
      }
      let Some(meta) = lookup_meta(
        env,
        &addr,
        is_full_root || is_native_major || is_ev_root || is_model_root,
      ) else {
        continue;
      };
      let is_model = is_model_root || meta.is_model_record;
      let is_owned_class = is_full_root || is_ev_root || is_model;
      let dprj_parent_unannot = meta.is_dprj
        && meta.owner_block.as_ref().is_some_and(|blk| {
          env
            .consts
            .get(blk)
            .and_then(|l| l.value().get().ok())
            .is_some_and(|c| const_has_undecided_or_unannot(&c))
        });
      let proj_targets = proj_defn_target_blocks(env, &addr);
      if let Some(block) = &meta.owner_block {
        let block_raw = *block.as_bytes();
        if is_ev_root && (meta.is_dprj || meta.is_rprj) {
          promote(
            block_raw,
            &mut ev_roots,
            &mut expanded,
            &mut needed,
            &mut queue,
          );
        } else if is_model
          || (is_full_root && env.models.deps.contains_key(block))
        {
          promote(
            block_raw,
            &mut model_roots,
            &mut expanded,
            &mut needed,
            &mut queue,
          );
        } else if is_full_root {
          promote(
            block_raw,
            &mut full_ref_roots,
            &mut expanded,
            &mut needed,
            &mut queue,
          );
        } else if !meta.is_dprj {
          // Assumed `.dPrj` loads its parent block lazily via
          // `loadBlockCachedStore` without emitting sibling members.
          push_needed(block_raw, &mut needed, &mut queue);
        }
      }
      for (iprj_addr, target_blk) in &proj_targets {
        if const_exists(env, iprj_addr) {
          push_needed(*iprj_addr.as_bytes(), &mut needed, &mut queue);
        }
        if const_exists(env, target_blk) {
          promote(
            *target_blk.as_bytes(),
            &mut model_roots,
            &mut expanded,
            &mut needed,
            &mut queue,
          );
        }
      }
      if is_owned_class || is_native_major {
        if (is_full_root || is_model)
          && meta.is_recr_or_has_recr
          && let Some(major_blk) = rec_major_block(env, &addr)
          && const_exists(env, &major_blk)
        {
          let blk_raw = *major_blk.as_bytes();
          let is_major_modeled = env.models.deps.contains_key(&major_blk)
            || env
              .models
              .payloads
              .get(&major_blk)
              .is_some_and(|v| carries_model(v));
          let target_set = if is_major_modeled {
            &mut model_roots
          } else {
            &mut native_major_roots
          };
          promote(blk_raw, target_set, &mut expanded, &mut needed, &mut queue);
        }
        for &imp in lit_implicit_roles(meta.has_nat_lit, meta.has_str_lit) {
          if let Some(&imp_raw) = roles.addr_by_role.get(&imp) {
            if is_owned_class && !asm_set.contains(&imp_raw) {
              promote(
                imp_raw,
                &mut full_ref_roots,
                &mut expanded,
                &mut needed,
                &mut queue,
              );
            } else {
              push_needed(imp_raw, &mut needed, &mut queue);
            }
          }
        }
        let abbrev_depth = if is_ev_root {
          16
        } else if is_model {
          4
        } else if meta.has_prop_struct_indc {
          2
        } else {
          0
        };
        for edge in &meta.closure_edges {
          if const_exists(env, edge) {
            let e_raw = *edge.as_bytes();
            if env.models.records.contains_key(edge) {
              promote(
                e_raw,
                &mut model_roots,
                &mut expanded,
                &mut needed,
                &mut queue,
              );
            } else {
              push_needed(e_raw, &mut needed, &mut queue);
            }
            if abbrev_depth > 0 {
              push_defn(
                e_raw,
                abbrev_depth,
                &mut defn_best_depth,
                &mut defn_queue,
              );
            }
          }
        }
        if is_owned_class {
          for edge in &meta.walk_edges {
            if const_exists(env, edge) {
              let e_raw = *edge.as_bytes();
              if !asm_set.contains(&e_raw)
                && !env.models.records.contains_key(edge)
              {
                promote(
                  e_raw,
                  &mut full_ref_roots,
                  &mut expanded,
                  &mut needed,
                  &mut queue,
                );
              }
            }
          }
        }
      } else if meta.has_prop_struct_indc || meta.has_undecided_binders {
        let abbrev_depth =
          if meta.has_prop_struct_indc || overlay_queried.is_none() {
            2
          } else {
            0
          };
        for r in &meta.refs {
          if const_exists(env, r) {
            let r_raw = *r.as_bytes();
            push_needed(r_raw, &mut needed, &mut queue);
            if abbrev_depth > 0 {
              push_defn(
                r_raw,
                abbrev_depth,
                &mut defn_best_depth,
                &mut defn_queue,
              );
            }
          }
        }
      } else if meta.is_recr_or_has_recr || meta.is_modeled_indc {
        for r in &meta.refs {
          if is_iprj_const(env, r) {
            push_needed(*r.as_bytes(), &mut needed, &mut queue);
          }
        }
      } else if overlay_queried.is_none() && meta.needs_unannot_fallback {
        for r in &meta.refs {
          if const_exists(env, r) {
            let r_raw = *r.as_bytes();
            push_needed(r_raw, &mut needed, &mut queue);
            push_defn(r_raw, 2, &mut defn_best_depth, &mut defn_queue);
          }
        }
      } else if overlay_queried.is_none()
        && dprj_parent_unannot
        && let Some(blk) = &meta.owner_block
        && let Some(blk_c) =
          env.consts.get(blk).and_then(|l| l.value().get().ok())
      {
        for r in &blk_c.refs {
          if const_exists(env, r) {
            let r_raw = *r.as_bytes();
            push_needed(r_raw, &mut needed, &mut queue);
            push_defn(r_raw, 2, &mut defn_best_depth, &mut defn_queue);
          }
        }
      }

      // Overlay-guided Phase-1 planning closure: when an owned or assumed
      // constant in `needed` can query `acc.trie` (`!on_final`) during Phase-1
      // planning (`inferStructFieldSortsAssumed`, `piResultSortAssumed`,
      // `finalizeAssumedExpr`, `tryProjRewriteDefn`, or owned inductive
      // checking), traverse its dependency graph to arbitrary depth strictly
      // within `overlay_queried`. Since Wave 18 Stage 1 ignores untrusted
      // `c.binders` on assumed constants (`mkRootConvCtx conv []`), any
      // constant in `needed` may invoke `annotateFinal` against `acc.trie`.
      if overlay_queried.is_some() {
        push_overlay(raw, &mut overlay_visited, &mut overlay_queue);
      }
    }

    if let Some(oq) = overlay_queried
      && let Some(raw) = overlay_queue.pop()
    {
      if let Ok(addr) = Address::from_slice(&raw) {
        for edge_raw in overlay_edges_of(env, roles, &addr) {
          if oq.contains(&edge_raw) {
            push_needed(edge_raw, &mut needed, &mut queue);
            push_overlay(edge_raw, &mut overlay_visited, &mut overlay_queue);
          }
        }
      }
      continue;
    }

    let Some((raw, depth)) = defn_queue.pop() else {
      break;
    };
    if depth == 0 || defn_best_depth.get(&raw).copied().unwrap_or(0) > depth {
      continue;
    }
    let Ok(addr) = Address::from_slice(&raw) else {
      continue;
    };
    let Some(meta) = lookup_meta(env, &addr, false) else {
      continue;
    };
    if meta.is_dprj || meta.is_rprj {
      if let Some(block) = meta.owner_block {
        let block_raw = *block.as_bytes();
        push_needed(block_raw, &mut needed, &mut queue);
        push_defn(block_raw, depth, &mut defn_best_depth, &mut defn_queue);
      }
    } else if meta.is_unfoldable_defn || meta.is_recr_or_has_recr {
      let targets = if meta.closure_edges.is_empty() {
        &meta.refs
      } else {
        &meta.closure_edges
      };
      for r in targets {
        if const_exists(env, r) {
          let r_raw = *r.as_bytes();
          push_needed(r_raw, &mut needed, &mut queue);
          if depth > 1 {
            push_defn(r_raw, depth - 1, &mut defn_best_depth, &mut defn_queue);
          }
        }
      }
    }
  }

  needed
}

/// Mutual fixpoint between [`close_compiled_demanded_with_overlay`] and
/// [`expand_params_filter_with_roles`].
///
/// `--params-entry` later runs [`expand_params_filter`] on the returned
/// allowlist, exposing additional Channel-2 constants (such as Wave 18 Finding
/// 39's `c.refs` on 1-inductive `.muts` blocks, model payload witnesses,
/// implicit roles, and recursor major `IPrj`s). Any promoted constant that was
/// also installed in Pass 1 (`is_installed`) flips `Store.absent` to `false` in
/// the lean pass, causing `ClaimVerify` to install it and run Phase-1 planning
/// against `acc.trie` (which may follow `overlay_edges_of` into
/// `overlay_queried`). Iterating to a fixpoint while `overlay_queried` is still
/// live guarantees completeness while preserving sparsity on constants never
/// installed in Pass 1 (such as un-installed `DPrj` parent blocks).
fn close_compiled_demanded_for_params(
  env: &ixon::Env,
  roles: &RoleMaps,
  owned: &[Address],
  demanded: &HashSet<[u8; 32]>,
  is_installed: impl Fn(&[u8; 32]) -> bool,
  overlay_queried: &FxHashSet<[u8; 32]>,
) -> HashSet<[u8; 32]> {
  let mut seeds = demanded.clone();
  let mut needed = close_compiled_demanded_with_overlay(
    env,
    roles,
    owned,
    &seeds,
    Some(overlay_queried),
  );
  loop {
    let (expanded, _) =
      expand_params_filter_with_roles(env, roles, needed.clone());
    let mut newly_installed = false;
    for raw in expanded {
      if is_installed(&raw) && !needed.contains(&raw) && seeds.insert(raw) {
        newly_installed = true;
      }
    }
    if !newly_installed {
      return needed;
    }
    needed = close_compiled_demanded_with_overlay(
      env,
      roles,
      owned,
      &seeds,
      Some(overlay_queried),
    );
  }
}

/// Implicit prerequisite roles for a constant bound to `role`, mirroring
/// `IxCCAiur.IxVM.ClaimVerify.roleImplicitRoles`.
fn role_implicit_roles(role: Role) -> &'static [Role] {
  match role {
    Role::Quot => &[Role::Eq],
    Role::QuotMk | Role::QuotLift | Role::QuotInd | Role::QuotSound => {
      &[Role::Eq, Role::Quot]
    },
    Role::NatDiv | Role::NatMod => &[
      Role::Nat,
      Role::NatPred,
      Role::NatSub,
      Role::NatBle,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
      Role::Eq,
    ],
    Role::NatGcd => &[
      Role::Nat,
      Role::NatBle,
      Role::NatMod,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
      Role::Eq,
    ],
    Role::NatLand | Role::NatLor | Role::NatXor => &[
      Role::Nat,
      Role::NatAdd,
      Role::NatMul,
      Role::NatSub,
      Role::NatBle,
      Role::NatDiv,
      Role::NatMod,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
      Role::Eq,
    ],
    Role::NatShiftLeft => &[
      Role::Nat,
      Role::NatSub,
      Role::NatMul,
      Role::NatBle,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
      Role::Eq,
    ],
    Role::NatShiftRight => &[
      Role::Nat,
      Role::NatSub,
      Role::NatBle,
      Role::NatDiv,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
      Role::Eq,
    ],
    Role::Propext => &[Role::Iff, Role::IffIntro, Role::IffRec, Role::Eq],
    Role::Choice => &[Role::Nonempty, Role::NonemptyIntro, Role::NonemptyRec],
    _ => &[],
  }
}

/// Prerequisite roles required by `Ix.Kernel.natOpGuard` when a `Nat` op role
/// (`41..=55`) is assumed behind the frontier, mirroring
/// `IxCCAiur.IxVM.ClaimVerify.natOpAssumedRoles` (`P0 F60`).
fn nat_op_assumed_roles(role: Role) -> &'static [Role] {
  match role {
    Role::NatPred | Role::NatAdd => &[Role::Nat],
    Role::NatSub => &[Role::Nat, Role::NatPred],
    Role::NatMul => &[Role::Nat, Role::NatAdd],
    Role::NatPow => &[Role::Nat, Role::NatAdd, Role::NatMul],
    Role::NatBeq | Role::NatBle => {
      &[Role::Nat, Role::Bool, Role::BoolTrue, Role::BoolFalse]
    },
    Role::NatDiv | Role::NatMod => &[
      Role::Nat,
      Role::NatPred,
      Role::NatSub,
      Role::NatBle,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
    ],
    Role::NatGcd => &[
      Role::Nat,
      Role::NatBle,
      Role::NatMod,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
    ],
    Role::NatLor => &[
      Role::Nat,
      Role::NatAdd,
      Role::NatSub,
      Role::NatMul,
      Role::NatBle,
      Role::NatDiv,
      Role::NatMod,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
    ],
    Role::NatLand | Role::NatXor => &[
      Role::Nat,
      Role::NatAdd,
      Role::NatMul,
      Role::NatBle,
      Role::NatDiv,
      Role::NatMod,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
    ],
    Role::NatShiftLeft => &[
      Role::Nat,
      Role::NatSub,
      Role::NatMul,
      Role::NatBle,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
    ],
    Role::NatShiftRight => &[
      Role::Nat,
      Role::NatSub,
      Role::NatBle,
      Role::NatDiv,
      Role::Bool,
      Role::BoolTrue,
      Role::BoolFalse,
    ],
    _ => &[],
  }
}

/// Implicit prerequisite roles for an assumed constant bound to `role`,
/// mirroring `IxCCAiur.IxVM.ClaimVerify.implicitDepsForAssumedConst`.
fn assumed_role_implicit_roles(role: Role) -> &'static [Role] {
  match role {
    Role::Quot
    | Role::QuotMk
    | Role::QuotLift
    | Role::QuotInd
    | Role::QuotSound => &[Role::Eq],
    _ => nat_op_assumed_roles(role),
  }
}

fn read_addr32(buf: &mut &[u8]) -> Option<[u8; 32]> {
  if buf.len() < 32 {
    return None;
  }
  let mut out = [0u8; 32];
  out.copy_from_slice(&buf[..32]);
  *buf = &buf[32..];
  Some(out)
}

fn read_tag0_usize(buf: &mut &[u8]) -> Option<usize> {
  let tag = ixon::tag::TagN::get(0, buf).ok()?;
  usize::try_from(tag.value).ok()
}

fn const_owner_block(c: &Constant) -> Option<&Address> {
  match &c.info {
    ConstantInfo::IPrj(p) => Some(&p.block),
    ConstantInfo::CPrj(p) => Some(&p.block),
    ConstantInfo::RPrj(p) => Some(&p.block),
    ConstantInfo::DPrj(p) => Some(&p.block),
    _ => None,
  }
}

/// Extract the first-motive or major inductive `IPrj` address referenced by a
/// recursor `r` (mirroring `PureVerify.recMatchesBlockStore` and
/// `ClaimVerify.wRecFirstMotiveIndAddr?` / `wRecMajorIndAddr?`).
fn rec_motive_or_major_iprj(
  constant: &Constant,
  r: &Recursor,
) -> Option<Address> {
  let extract_head_ref = |dom: &Expr| -> Option<Address> {
    let mut head = unwrap_share(&constant.sharing, dom);
    for _ in 0..128 {
      let Expr::App(f, _) = head else {
        break;
      };
      head = unwrap_share(&constant.sharing, f.as_ref());
    }
    let Expr::Ref(idx, _) = head else {
      return None;
    };
    usize::try_from(*idx).ok().and_then(|i| constant.refs.get(i)).cloned()
  };

  // First try `wRecFirstMotiveIndAddr?`: peel `params` pis, inspect motive
  // domain `∀ (x : I ...), Sort _`.
  let mut cur = unwrap_share(&constant.sharing, r.typ.as_ref());
  let mut peeled_params = true;
  for _ in 0..r.params {
    let Expr::All(_, body) = cur else {
      peeled_params = false;
      break;
    };
    cur = unwrap_share(&constant.sharing, body.as_ref());
  }
  if peeled_params && let Expr::All(motive_ty, _) = cur {
    let mut mcur = unwrap_share(&constant.sharing, motive_ty.as_ref());
    for _ in 0..r.indices {
      if let Expr::All(_, mbody) = mcur {
        mcur = unwrap_share(&constant.sharing, mbody.as_ref());
      } else {
        break;
      }
    }
    if let Expr::All(dom, _) = mcur
      && let Some(addr) = extract_head_ref(dom.as_ref())
    {
      return Some(addr);
    }
  }

  // Fallback to `wRecMajorIndAddr?`: peel `params + motives + minors + indices`.
  let major_idx = r
    .params
    .checked_add(r.motives)?
    .checked_add(r.minors)?
    .checked_add(r.indices)?;
  let mut cur = unwrap_share(&constant.sharing, r.typ.as_ref());
  for _ in 0..major_idx {
    let Expr::All(_, body) = cur else {
      return None;
    };
    cur = unwrap_share(&constant.sharing, body.as_ref());
  }
  let Expr::All(dom, _) = cur else {
    return None;
  };
  extract_head_ref(dom.as_ref())
}

/// Walk a `PureVerify.walkModelDepPathStore` step list from `start_blk` on
/// `env`, recording every visited constant into `out` and returning the final
/// address when every step resolves.
fn walk_model_dep_path(
  env: &ixon::Env,
  start_blk: &Address,
  steps: &[usize],
  out: &mut Vec<[u8; 32]>,
) -> Option<Address> {
  if steps.is_empty() {
    return None;
  }
  let mut cur = start_blk.clone();
  for &step in steps {
    out.push(*cur.as_bytes());
    let constant = env
      .consts
      .get(&cur)
      .and_then(|l| l.value().get().ok())
      .or_else(|| env.models.records.get(&cur).and_then(|l| l.get().ok()))?;
    cur = if step == 0 {
      const_owner_block(&constant)?.clone()
    } else {
      constant.refs.get(step - 1)?.clone()
    };
  }
  out.push(*cur.as_bytes());
  Some(cur)
}

/// Parse the channel-7 `ModelPayload` witness header (`recBlock`, `advice`,
/// `witnesses`) mirroring `ClaimVerify.parseModelPayloadWitnessHead` and
/// `PureVerify.verifyOneModelWitnessStore`, collecting every constant that
/// `loadModelAdviceStore` / `verifyPromotedBlockStore` reads fail-closed from
/// `s.consts`.
fn collect_model_payload_witness_consts(
  env: &ixon::Env,
  blk: &Address,
  payload: &[u8],
  out: &mut Vec<[u8; 32]>,
) {
  let mut buf = payload;
  let Some(rec_block) = read_addr32(&mut buf) else {
    return;
  };
  out.push(rec_block);
  let Some(n_adv) = read_tag0_usize(&mut buf) else {
    return;
  };
  for _ in 0..n_adv {
    let Some(adv) = read_addr32(&mut buf) else {
      return;
    };
    out.push(adv);
  }
  let Some(n_wit) = read_tag0_usize(&mut buf) else {
    return;
  };
  for _ in 0..n_wit {
    let Some(x_raw) = read_addr32(&mut buf) else {
      return;
    };
    let Some((&kind, rest)) = buf.split_first() else {
      return;
    };
    buf = rest;
    out.push(x_raw);
    match kind {
      0 => {},
      1 | 2 => {
        let Some(len) = read_tag0_usize(&mut buf) else {
          return;
        };
        let mut steps = Vec::with_capacity(len.min(64));
        for _ in 0..len {
          let Some(s) = read_tag0_usize(&mut buf) else {
            return;
          };
          steps.push(s);
        }
        let target = walk_model_dep_path(env, blk, &steps, out);
        if let Ok(x_addr) = Address::from_slice(&x_raw)
          && let Some(xc) =
            env.consts.get(&x_addr).and_then(|l| l.value().get().ok()).or_else(
              || env.models.records.get(&x_addr).and_then(|l| l.get().ok()),
            )
        {
          if let Some(owner) = const_owner_block(&xc) {
            out.push(*owner.as_bytes());
          }
          if kind == 2 {
            match &xc.info {
              ConstantInfo::Recr(r) => {
                if let Some(iprj) = rec_motive_or_major_iprj(&xc, r) {
                  out.push(*iprj.as_bytes());
                }
              },
              ConstantInfo::RPrj(rp) if target.as_ref() != Some(&rp.block) => {
                if let Some(rbc) = env
                  .consts
                  .get(&rp.block)
                  .and_then(|l| l.value().get().ok())
                  .or_else(|| {
                    env.models.records.get(&rp.block).and_then(|l| l.get().ok())
                  })
                  && let ConstantInfo::Muts(rms) = &rbc.info
                  && let Some(MutConst::Recr(r)) =
                    usize::try_from(rp.idx).ok().and_then(|i| rms.get(i))
                  && let Some(iprj) = rec_motive_or_major_iprj(&rbc, r)
                {
                  out.push(*iprj.as_bytes());
                }
              },
              _ => {},
            }
          }
        }
      },
      3 => {
        let Some(len) = read_tag0_usize(&mut buf) else {
          return;
        };
        let mut steps = Vec::with_capacity(len.min(64));
        for _ in 0..len {
          let Some(s) = read_tag0_usize(&mut buf) else {
            return;
          };
          steps.push(s);
        }
        // Consume `idx` and `c1` fields of `ModelWitness.memberProj`.
        if read_tag0_usize(&mut buf).is_none()
          || read_tag0_usize(&mut buf).is_none()
        {
          return;
        }
        walk_model_dep_path(env, blk, &steps, out);
      },
      _ => return,
    }
  }
}

/// Expand a demanded constant allowlist `needed` for `--params-entry`
/// (`ixvm.params.*`) binding to a closed `(consts, blobs)` pair matching
/// `PureVerify`'s `VerifyParams` reads while preserving `Store.absent`
/// sparsity on un-demanded constants and `.dPrj` siblings:
/// 1. Transitively closes over projection parent `Muts` blocks (`IPrj`/`CPrj`/
///    `RPrj`/`DPrj` → `p.block`) so `PureVerify.loadBlockCachedStore` finds
///    every kept projection's parent block in `s.consts` (without adding
///    un-demanded sibling `.dPrj`s).
/// 2. Transitively closes over `env.models.deps` and channel-7
///    `env.models.payloads` (`recBlock`, `advice`, and all `ModelWitness`
///    paths read by `verifyOneModelWitnessStore`), plus `.iPrj` refs of
///    modeled 1-inductive blocks (`blockIsModeled`).
/// 3. Transitively closes over `role_implicit_roles`, `Nat` div/mod evidence
///    proofs (`ev_proofs_by_role`), literal implicit roles
///    (`lit_implicit_roles`), and major inductive `IPrj` refs of any kept
///    recursor (`Recr` / pure-recursor `Muts`).
/// 4. Collects every channel-4 blob address referenced by `c.refs` of any
///    kept constant (from `env.consts` or `env.models.records`).
pub fn expand_params_filter(
  env: &ixon::Env,
  needed: HashSet<[u8; 32]>,
) -> (HashSet<[u8; 32]>, HashSet<[u8; 32]>) {
  let roles = RoleMaps::extract(env);
  expand_params_filter_with_roles(env, &roles, needed)
}

pub fn expand_params_filter_with_roles(
  env: &ixon::Env,
  roles: &RoleMaps,
  mut needed: HashSet<[u8; 32]>,
) -> (HashSet<[u8; 32]>, HashSet<[u8; 32]>) {
  let mut queue: Vec<[u8; 32]> = needed.iter().copied().collect();
  let mut blobs: HashSet<[u8; 32]> = HashSet::new();
  let mut wit_buf: Vec<[u8; 32]> = Vec::new();
  while let Some(raw) = queue.pop() {
    let Ok(addr) = Address::from_slice(&raw) else {
      continue;
    };
    let mut is_modeled_blk = false;
    if let Some(deps) = env.models.deps.get(&addr) {
      if !deps.is_empty() {
        is_modeled_blk = true;
      }
      for dep in deps {
        let dep_raw = *dep.as_bytes();
        if needed.insert(dep_raw) {
          queue.push(dep_raw);
        }
      }
    }
    if let Some(payload) = env.models.payloads.get(&addr)
      && carries_model(payload)
    {
      is_modeled_blk = true;
      wit_buf.clear();
      collect_model_payload_witness_consts(env, &addr, payload, &mut wit_buf);
      for w_raw in wit_buf.drain(..) {
        if needed.insert(w_raw) {
          queue.push(w_raw);
        }
      }
    }
    if let Some(&role) = roles.role_by_addr.get(&raw) {
      for &imp in
        role_implicit_roles(role).iter().chain(nat_op_assumed_roles(role))
      {
        if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
          && needed.insert(imp_raw)
        {
          queue.push(imp_raw);
        }
      }
      if (48..=55).contains(&role.index())
        && let Some(proofs) = roles.ev_proofs_by_role.get(&role)
      {
        for &p_raw in proofs {
          if needed.insert(p_raw) {
            queue.push(p_raw);
          }
        }
      }
    }
    let constant = env
      .consts
      .get(&addr)
      .and_then(|l| l.value().get().ok())
      .or_else(|| env.models.records.get(&addr).and_then(|l| l.get().ok()));
    let Some(c) = constant else {
      continue;
    };
    if let Some(blk) = const_owner_block(&c) {
      let blk_raw = *blk.as_bytes();
      if needed.insert(blk_raw) {
        queue.push(blk_raw);
      }
    }
    // Keep major inductive `IPrj`s for any kept standalone/muts recursor so
    // flipping `Store.absent` to `false` on a recursor (e.g. via
    // `role_implicit_roles`) never leaves `majorIndInfo` without its major
    // block.
    match &c.info {
      ConstantInfo::Recr(r) => {
        if let Some(iprj) = rec_motive_or_major_iprj(&c, r) {
          let iprj_raw = *iprj.as_bytes();
          if needed.insert(iprj_raw) {
            queue.push(iprj_raw);
          }
        }
      },
      ConstantInfo::Muts(ms)
        if !ms.is_empty()
          && ms.iter().all(|m| matches!(m, MutConst::Recr(_))) =>
      {
        for m in ms {
          if let MutConst::Recr(r) = m
            && let Some(iprj) = rec_motive_or_major_iprj(&c, r)
          {
            let iprj_raw = *iprj.as_bytes();
            if needed.insert(iprj_raw) {
              queue.push(iprj_raw);
            }
          }
        }
      },
      ConstantInfo::Muts(ms)
        if is_modeled_blk
          || ms.iter().filter(|m| matches!(m, MutConst::Indc(_))).count()
            == 1 =>
      {
        // Wave 18 Finding 39: every 1-inductive `.muts` block runs
        // `collectNestedContainerRefs` + fail-closed `preloadBlockRefsStore`
        // on its candidate container refs (which may be `.iPrj` or `Defn`
        // aliases inspected by `addrIsInductive`).
        for r in &c.refs {
          if const_exists(env, r) {
            let r_raw = *r.as_bytes();
            if needed.insert(r_raw) {
              queue.push(r_raw);
            }
          }
        }
      },
      _ => {},
    }
    for (iprj, blk) in proj_defn_target_blocks(env, &addr) {
      if const_exists(env, &iprj) {
        let iprj_raw = *iprj.as_bytes();
        if needed.insert(iprj_raw) {
          queue.push(iprj_raw);
        }
      }
      if const_exists(env, &blk) {
        let blk_raw = *blk.as_bytes();
        if needed.insert(blk_raw) {
          queue.push(blk_raw);
        }
      }
    }
    let (has_nat, has_str) = const_has_lits(&c);
    for &imp in lit_implicit_roles(has_nat, has_str) {
      if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
        && needed.insert(imp_raw)
      {
        queue.push(imp_raw);
      }
    }
    for r in &c.refs {
      if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
        blobs.insert(*r.as_bytes());
      }
    }
  }
  (needed, blobs)
}

/// Static maximal `(consts, blobs)` scope reachable by `PureVerify`'s
/// `collectStoreFuel` starting from `roots` (without unrelated `binding_roots`
/// or unused `primitive_addresses`).
///
/// Mirrors `PureVerify.collectStoreFuel`: follows `Env::closure_edges`,
/// `env.models.deps` / `env.models.records`, literal implicit roles, role
/// prerequisite roles (`ClaimVerify.roleImplicitRoles`), and `Nat` div/mod
/// evidence proofs (`ClaimVerify.evProofAddrsForDivMod`). Every safe
/// inductive block reached also brings its recursor records
/// ([`ixon::shard::RecursorIndex`]), which no reference leads to, walked the
/// same way.
pub fn pure_verify_static_scope(
  env: &ixon::Env,
  roles: &RoleMaps,
  roots: &[Address],
) -> (HashSet<[u8; 32]>, HashSet<[u8; 32]>) {
  let mut consts: HashSet<[u8; 32]> = HashSet::with_capacity(roots.len() * 4);
  let mut blobs: HashSet<[u8; 32]> = HashSet::new();
  let mut queue: Vec<Address> = Vec::with_capacity(roots.len() * 4);
  for r in roots {
    if consts.insert(*r.as_bytes()) {
      queue.push(r.clone());
    }
  }
  let mut edges: Vec<Address> = Vec::new();
  let mut wit_buf: Vec<[u8; 32]> = Vec::new();
  let mut ind_blocks: Vec<Address> = Vec::new();
  let mut recursors: Option<std::sync::Arc<ixon::shard::RecursorIndex>> = None;
  loop {
    while let Some(addr) = queue.pop() {
      let raw = *addr.as_bytes();
      if let Some(deps) = env.models.deps.get(&addr) {
        for dep in deps {
          if consts.insert(*dep.as_bytes()) {
            queue.push(dep.clone());
          }
        }
      }
      if let Some(payload) = env.models.payloads.get(&addr)
        && carries_model(payload)
      {
        wit_buf.clear();
        collect_model_payload_witness_consts(env, &addr, payload, &mut wit_buf);
        for w_raw in wit_buf.drain(..) {
          if consts.insert(w_raw)
            && let Ok(w_addr) = Address::from_slice(&w_raw)
          {
            queue.push(w_addr);
          }
        }
      }
      if let Some(&role) = roles.role_by_addr.get(&raw) {
        for &imp in
          role_implicit_roles(role).iter().chain(nat_op_assumed_roles(role))
        {
          if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
            && consts.insert(imp_raw)
            && let Ok(imp_addr) = Address::from_slice(&imp_raw)
          {
            queue.push(imp_addr);
          }
        }
        if (48..=55).contains(&role.index())
          && let Some(proofs) = roles.ev_proofs_by_role.get(&role)
        {
          for &p_raw in proofs {
            if consts.insert(p_raw)
              && let Ok(p_addr) = Address::from_slice(&p_raw)
            {
              queue.push(p_addr);
            }
          }
        }
      }
      let constant = env
        .consts
        .get(&addr)
        .and_then(|l| l.value().get().ok())
        .or_else(|| env.models.records.get(&addr).and_then(|l| l.get().ok()));
      let Some(c) = constant else {
        continue;
      };
      if ixon::shard::is_safe_inductive_block(&c) {
        ind_blocks.push(addr.clone());
      }
      for r in &c.refs {
        if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
          blobs.insert(*r.as_bytes());
        }
      }
      let (has_nat, has_str) = const_has_lits(&c);
      for &imp in lit_implicit_roles(has_nat, has_str) {
        if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
          && consts.insert(imp_raw)
          && let Ok(imp_addr) = Address::from_slice(&imp_raw)
        {
          queue.push(imp_addr);
        }
      }
      edges.clear();
      ixon::Env::closure_edges(&addr, &c, &mut edges);
      for e in edges.drain(..) {
        if consts.insert(*e.as_bytes()) {
          queue.push(e);
        }
      }
    }
    if ind_blocks.is_empty() {
      break;
    }
    let index =
      recursors.get_or_insert_with(|| ixon::shard::RecursorIndex::of(env));
    for block in ind_blocks.drain(..) {
      for r in index.recursors(&block) {
        if consts.insert(*r.as_bytes()) {
          queue.push(r.clone());
        }
      }
    }
  }
  (consts, blobs)
}

/// Walk `roots` inside a constant (following `Expr::Share` DAG nodes once)
/// collecting every `refs` index used by `Ref`, `Prj`, `Nat`, or `Str`, every
/// `Rec(idx, _)` sibling index, and whether any `Nat`/`Str` literals appear.
fn collect_expr_used_refs_and_lits(
  sharing: &[std::sync::Arc<Expr>],
  roots: &[&Expr],
  ref_idxs: &mut Vec<usize>,
  rec_idxs: &mut Vec<u64>,
) -> (bool, bool) {
  let mut visited = vec![false; sharing.len()];
  let mut stack: Vec<&Expr> = roots.to_vec();
  let mut has_nat = false;
  let mut has_str = false;
  while let Some(e) = stack.pop() {
    match e {
      Expr::Ref(idx, _) => {
        if let Ok(i) = usize::try_from(*idx) {
          ref_idxs.push(i);
        }
      },
      Expr::Prj(idx, _, x) => {
        if let Ok(i) = usize::try_from(*idx) {
          ref_idxs.push(i);
        }
        stack.push(x.as_ref());
      },
      Expr::Nat(idx) => {
        has_nat = true;
        if let Ok(i) = usize::try_from(*idx) {
          ref_idxs.push(i);
        }
      },
      Expr::Str(idx) => {
        has_str = true;
        if let Ok(i) = usize::try_from(*idx) {
          ref_idxs.push(i);
        }
      },
      Expr::Rec(idx, _) => {
        rec_idxs.push(*idx);
      },
      Expr::Share(idx) => {
        if let Ok(i) = usize::try_from(*idx)
          && let Some(slot) = visited.get_mut(i)
          && !*slot
        {
          *slot = true;
          stack.push(sharing[i].as_ref());
        }
      },
      Expr::App(a, b) | Expr::Lam(a, b) | Expr::All(a, b) => {
        stack.push(a.as_ref());
        stack.push(b.as_ref());
      },
      Expr::Let(_, _, t, v, b) => {
        stack.push(t.as_ref());
        stack.push(v.as_ref());
        stack.push(b.as_ref());
      },
      Expr::Sort(_) | Expr::Var(_) => {},
    }
  }
  (has_nat, has_str)
}

/// Like [`pure_verify_static_scope`], specialized for sharded `CheckEnv` claims
/// (`useAssumed = true`) where `PureVerify.collectAssumedNodeStore` only parses
/// types (`d.typ`) — never proof terms (`d.value`) — for assumed `Theorem` and
/// `Opaque` constants, and only the projected member of an assumed `DPrj` block.
///
/// Owned constants, `Nat` div/mod evidence proofs, modeled blocks, and all
/// `env.models` advice/witness targets are still walked in full (`closure_edges`),
/// giving a sound upper bound on every constant/blob `PureVerify` can read while
/// preventing assumed theorem proof-term cones from bloating `VerifyParams`,
/// `p.index`, and `effective_scope` on deep shards. Every owned safe inductive
/// block also brings its recursor records ([`ixon::shard::RecursorIndex`]),
/// walked in full: the shard's checker installs an owned block with them,
/// while an assumed block is not installed here and gains none.
pub fn pure_verify_shard_static_scope(
  env: &ixon::Env,
  roles: &RoleMaps,
  owned: &[Address],
) -> (HashSet<[u8; 32]>, HashSet<[u8; 32]>) {
  let mut ev_proofs: FxHashSet<[u8; 32]> = FxHashSet::default();
  for proofs in roles.ev_proofs_by_role.values() {
    for &p in proofs {
      ev_proofs.insert(p);
    }
  }
  let mut consts: HashSet<[u8; 32]> = HashSet::with_capacity(owned.len() * 4);
  let mut visited_assumed: FxHashSet<[u8; 32]> =
    FxHashSet::with_capacity_and_hasher(owned.len() * 4, Default::default());
  let mut full_walk: FxHashSet<[u8; 32]> =
    FxHashSet::with_capacity_and_hasher(owned.len() * 2, Default::default());
  let mut blobs: HashSet<[u8; 32]> = HashSet::new();
  let mut queue: Vec<(Address, bool)> = Vec::with_capacity(owned.len() * 4);

  let enqueue = |addr: Address,
                 want_full: bool,
                 consts: &mut HashSet<[u8; 32]>,
                 visited_assumed: &mut FxHashSet<[u8; 32]>,
                 full_walk: &mut FxHashSet<[u8; 32]>,
                 queue: &mut Vec<(Address, bool)>| {
    let raw = *addr.as_bytes();
    consts.insert(raw);
    let need_visit = if want_full {
      full_walk.insert(raw)
    } else {
      !full_walk.contains(&raw) && visited_assumed.insert(raw)
    };
    if need_visit {
      queue.push((addr, want_full));
    }
  };

  for r in owned {
    enqueue(
      r.clone(),
      true,
      &mut consts,
      &mut visited_assumed,
      &mut full_walk,
      &mut queue,
    );
  }

  let mut edges: Vec<Address> = Vec::new();
  let mut wit_buf: Vec<[u8; 32]> = Vec::new();
  let mut ref_idxs: Vec<usize> = Vec::new();
  let mut rec_idxs: Vec<u64> = Vec::new();
  let owned_set: FxHashSet<[u8; 32]> =
    owned.iter().map(|a| *a.as_bytes()).collect();
  let mut ind_blocks: Vec<Address> = Vec::new();
  let mut recursors: Option<std::sync::Arc<ixon::shard::RecursorIndex>> = None;
  loop {
    while let Some((addr, mut is_full)) = queue.pop() {
      let raw = *addr.as_bytes();
      if !is_full
        && (ev_proofs.contains(&raw) || env.models.records.contains_key(&addr))
      {
        full_walk.insert(raw);
        is_full = true;
      }
      if let Some(deps) = env.models.deps.get(&addr) {
        if !deps.is_empty() && !is_full {
          full_walk.insert(raw);
          is_full = true;
        }
        for dep in deps {
          enqueue(
            dep.clone(),
            true,
            &mut consts,
            &mut visited_assumed,
            &mut full_walk,
            &mut queue,
          );
        }
      }
      if let Some(payload) = env.models.payloads.get(&addr)
        && carries_model(payload)
      {
        if !is_full {
          full_walk.insert(raw);
          is_full = true;
        }
        wit_buf.clear();
        collect_model_payload_witness_consts(env, &addr, payload, &mut wit_buf);
        for w_raw in wit_buf.drain(..) {
          if let Ok(w_addr) = Address::from_slice(&w_raw) {
            enqueue(
              w_addr,
              true,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
          } else {
            consts.insert(w_raw);
          }
        }
      }
      if let Some(&role) = roles.role_by_addr.get(&raw) {
        for &imp in
          role_implicit_roles(role).iter().chain(nat_op_assumed_roles(role))
        {
          if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
            && let Ok(imp_addr) = Address::from_slice(&imp_raw)
          {
            enqueue(
              imp_addr,
              false,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
          }
        }
        if (48..=55).contains(&role.index())
          && let Some(proofs) = roles.ev_proofs_by_role.get(&role)
        {
          for &p_raw in proofs {
            if let Ok(p_addr) = Address::from_slice(&p_raw) {
              enqueue(
                p_addr,
                true,
                &mut consts,
                &mut visited_assumed,
                &mut full_walk,
                &mut queue,
              );
            } else {
              consts.insert(p_raw);
            }
          }
        }
      }
      let constant = env
        .consts
        .get(&addr)
        .and_then(|l| l.value().get().ok())
        .or_else(|| env.models.records.get(&addr).and_then(|l| l.get().ok()));
      let Some(c) = constant else {
        continue;
      };
      if owned_set.contains(&raw) && ixon::shard::is_safe_inductive_block(&c) {
        ind_blocks.push(addr.clone());
      }

      if is_full {
        for r in &c.refs {
          if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
            blobs.insert(*r.as_bytes());
          }
        }
        let (has_nat, has_str) = const_has_lits(&c);
        for &imp in lit_implicit_roles(has_nat, has_str) {
          if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
            && let Ok(imp_addr) = Address::from_slice(&imp_raw)
          {
            enqueue(
              imp_addr,
              false,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
          }
        }
        edges.clear();
        ixon::Env::closure_edges(&addr, &c, &mut edges);
        for e in edges.drain(..) {
          let child_full = env.models.records.contains_key(&e);
          enqueue(
            e,
            child_full,
            &mut consts,
            &mut visited_assumed,
            &mut full_walk,
            &mut queue,
          );
        }
        continue;
      }

      // Assumed constant: mirror `PureVerify.collectAssumedNodeStore` so assumed
      // theorem/opaque proof terms (`d.value`) and unprojected sibling `DPrj`s
      // are not pulled into `VerifyParams`.
      match &c.info {
        ConstantInfo::Defn(d) if d.kind != DefKind::Definition => {
          ref_idxs.clear();
          rec_idxs.clear();
          let (has_nat, has_str) = collect_expr_used_refs_and_lits(
            &c.sharing,
            &[d.typ.as_ref()],
            &mut ref_idxs,
            &mut rec_idxs,
          );
          for &imp in lit_implicit_roles(has_nat, has_str) {
            if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
              && let Ok(imp_addr) = Address::from_slice(&imp_raw)
            {
              enqueue(
                imp_addr,
                false,
                &mut consts,
                &mut visited_assumed,
                &mut full_walk,
                &mut queue,
              );
            }
          }
          for idx in ref_idxs.drain(..) {
            if let Some(r) = c.refs.get(idx) {
              if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
                blobs.insert(*r.as_bytes());
              } else {
                let child_full = env.models.records.contains_key(r);
                enqueue(
                  r.clone(),
                  child_full,
                  &mut consts,
                  &mut visited_assumed,
                  &mut full_walk,
                  &mut queue,
                );
              }
            }
          }
        },
        ConstantInfo::DPrj(dp) => {
          let block_raw = *dp.block.as_bytes();
          consts.insert(block_raw);
          let block_modeled =
            env.models.payloads.get(&dp.block).is_some_and(|p| carries_model(p))
              || env.models.deps.get(&dp.block).is_some_and(|d| !d.is_empty());
          if block_modeled {
            enqueue(
              dp.block.clone(),
              true,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
            continue;
          }
          let blk_const =
            env.consts.get(&dp.block).and_then(|l| l.value().get().ok()).or_else(
              || env.models.records.get(&dp.block).and_then(|l| l.get().ok()),
            );
          if let Some(blk) = blk_const
            && let ConstantInfo::Muts(ms) = &blk.info
            && let Ok(member_idx) = usize::try_from(dp.idx)
            && let Some(MutConst::Defn(d)) = ms.get(member_idx)
          {
            ref_idxs.clear();
            rec_idxs.clear();
            let mut roots: Vec<&Expr> = Vec::with_capacity(2);
            roots.push(d.typ.as_ref());
            if d.kind == DefKind::Definition {
              roots.push(d.value.as_ref());
            }
            let (has_nat, has_str) = collect_expr_used_refs_and_lits(
              &blk.sharing,
              &roots,
              &mut ref_idxs,
              &mut rec_idxs,
            );
            for &imp in lit_implicit_roles(has_nat, has_str) {
              if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
                && let Ok(imp_addr) = Address::from_slice(&imp_raw)
              {
                enqueue(
                  imp_addr,
                  false,
                  &mut consts,
                  &mut visited_assumed,
                  &mut full_walk,
                  &mut queue,
                );
              }
            }
            for idx in ref_idxs.drain(..) {
              if let Some(r) = blk.refs.get(idx) {
                if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
                  blobs.insert(*r.as_bytes());
                } else {
                  let child_full = env.models.records.contains_key(r);
                  enqueue(
                    r.clone(),
                    child_full,
                    &mut consts,
                    &mut visited_assumed,
                    &mut full_walk,
                    &mut queue,
                  );
                }
              }
            }
            for rec_idx in rec_idxs.drain(..) {
              let sib = defn_proj_address(rec_idx, &dp.block);
              enqueue(
                sib,
                false,
                &mut consts,
                &mut visited_assumed,
                &mut full_walk,
                &mut queue,
              );
            }
          } else {
            enqueue(
              dp.block.clone(),
              false,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
          }
        },
        ConstantInfo::Muts(ms)
          if ms.iter().all(|m| matches!(m, MutConst::Defn(_)))
            && ms.iter().any(
              |m| matches!(m, MutConst::Defn(d) if d.kind != DefKind::Definition),
            ) =>
        {
          ref_idxs.clear();
          rec_idxs.clear();
          let mut roots: Vec<&Expr> = Vec::with_capacity(ms.len() * 2);
          for m in ms {
            if let MutConst::Defn(d) = m {
              roots.push(d.typ.as_ref());
              if d.kind == DefKind::Definition {
                roots.push(d.value.as_ref());
              }
            }
          }
          let (has_nat, has_str) = collect_expr_used_refs_and_lits(
            &c.sharing,
            &roots,
            &mut ref_idxs,
            &mut rec_idxs,
          );
          for &imp in lit_implicit_roles(has_nat, has_str) {
            if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
              && let Ok(imp_addr) = Address::from_slice(&imp_raw)
            {
              enqueue(
                imp_addr,
                false,
                &mut consts,
                &mut visited_assumed,
                &mut full_walk,
                &mut queue,
              );
            }
          }
          for idx in ref_idxs.drain(..) {
            if let Some(r) = c.refs.get(idx) {
              if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
                blobs.insert(*r.as_bytes());
              } else {
                let child_full = env.models.records.contains_key(r);
                enqueue(
                  r.clone(),
                  child_full,
                  &mut consts,
                  &mut visited_assumed,
                  &mut full_walk,
                  &mut queue,
                );
              }
            }
          }
          for rec_idx in rec_idxs.drain(..) {
            let sib = defn_proj_address(rec_idx, &addr);
            enqueue(
              sib,
              false,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
          }
        },
        _ => {
          for r in &c.refs {
            if env.blobs.contains_key(r) || env.models.blobs.contains_key(r) {
              blobs.insert(*r.as_bytes());
            }
          }
          let (has_nat, has_str) = const_has_lits(&c);
          for &imp in lit_implicit_roles(has_nat, has_str) {
            if let Some(&imp_raw) = roles.addr_by_role.get(&imp)
              && let Ok(imp_addr) = Address::from_slice(&imp_raw)
            {
              enqueue(
                imp_addr,
                false,
                &mut consts,
                &mut visited_assumed,
                &mut full_walk,
                &mut queue,
              );
            }
          }
          edges.clear();
          ixon::Env::closure_edges(&addr, &c, &mut edges);
          for e in edges.drain(..) {
            let child_full = env.models.records.contains_key(&e);
            enqueue(
              e,
              child_full,
              &mut consts,
              &mut visited_assumed,
              &mut full_walk,
              &mut queue,
            );
          }
        },
      }
    }
    if ind_blocks.is_empty() {
      break;
    }
    let index =
      recursors.get_or_insert_with(|| ixon::shard::RecursorIndex::of(env));
    for block in ind_blocks.drain(..) {
      for r in index.recursors(&block) {
        enqueue(
          r.clone(),
          true,
          &mut consts,
          &mut visited_assumed,
          &mut full_walk,
          &mut queue,
        );
      }
    }
  }
  (consts, blobs)
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::bytecode::{Constructor, Entry, Function, Program, VERSION};
  use aiur::field::NativeField;
  use aiur::value::IoType;
  use multi_stark::types::Val;

  const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

  /// Build a minimal synthetic compiled-IxVM-shaped program containing:
  /// - `BytesPrim::byte_crumbs4` (fn 0)
  /// - `Prog::f1` = `ByteCursor.next(cur: &D_Cur) -> Field` (fn 1)
  /// - `Prog::f2` = `AddrTrie.findGo(cur: &D_Cur, k: &D_List, t: &D_ATrie) -> Field` (fn 2)
  /// - `Prog::f3` = `RoleTrie.findGo(idx: Field, r: E_Role, t: &D_RTrie) -> Field` (fn 3)
  /// - `Prog::f4` = `KeyTrie.find?(t: D_KTrie, k: &D_Key) -> D_Opt` (fn 4)
  /// - `Prog::f5` = `splitRadix6Fast(w: Field) -> Field` (fn 5, decoy caller of byte_crumbs4)
  /// - `IxVM::verify_claim` (fn 6): constructs two 32-byte addresses (`addr_used`,
  ///   `addr_unused`), one role (shuffled enum tag `5` -> `Role::NatAdd` = idx 42),
  ///   and one `.aux(addr_aux_base, d)` key; calls `KeyTrie.find?` 3x on `addr_used`,
  ///   2x on `addr_unused`, 3x on `Role::NatAdd`, 2x on `addr_aux_base` + 3x on
  ///   `.aux(addr_aux_base, 0)`.
  fn synthetic_key_trie_program(
    addr_used: [u8; 32],
    addr_unused: [u8; 32],
    addr_aux_base: [u8; 32],
  ) -> CheckedProgram<NativeField<Val>> {
    let ty_cur = Type::Enum { name: "D_Cur".into() };
    let ty_cur_ptr = Type::Ptr { target: Box::new(ty_cur.clone()) };
    let ty_list = Type::Enum { name: "D_List".into() };
    let ty_list_ptr = Type::Ptr { target: Box::new(ty_list.clone()) };
    let ty_atrie = Type::Enum { name: "D_ATrie".into() };
    let ty_atrie_ptr = Type::Ptr { target: Box::new(ty_atrie.clone()) };
    let ty_rtrie = Type::Enum { name: "D_RTrie".into() };
    let ty_rtrie_ptr = Type::Ptr { target: Box::new(ty_rtrie.clone()) };
    let ty_role = Type::Enum { name: "E_Role".into() };
    let ty_ktrie = Type::Enum { name: "D_KTrie".into() };
    let ty_key = Type::Enum { name: "D_Key".into() };
    let ty_key_ptr = Type::Ptr { target: Box::new(ty_key.clone()) };
    let ty_opt = Type::Enum { name: "D_Opt".into() };

    let enums = vec![
      Enum {
        name: "D_Cur".into(),
        constructors: vec![Constructor {
          name: "Done".into(),
          fields: vec![ty_list_ptr.clone()],
        }],
      },
      Enum {
        name: "D_List".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![Type::Field, ty_list_ptr.clone()],
          },
        ],
      },
      Enum {
        name: "D_ATrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor { name: "Leaf".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "D_RTrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor { name: "Leaf".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "E_Role".into(),
        constructors: (0..8)
          .map(|i| Constructor { name: format!("R{i}"), fields: vec![] })
          .collect(),
      },
      Enum {
        name: "D_KTrie".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          // Put AddrTrie before RoleTrie to verify type-directed extraction!
          fields: vec![ty_atrie_ptr.clone(), ty_rtrie_ptr.clone()],
        }],
      },
      Enum {
        name: "D_Key".into(),
        constructors: vec![
          // Intentionally put Role=0, Aux=1, Id=2 to prove tag-order independence!
          Constructor { name: "Role".into(), fields: vec![ty_role.clone()] },
          Constructor {
            name: "Aux".into(),
            fields: vec![ty_key_ptr.clone(), Type::Field],
          },
          Constructor { name: "Id".into(), fields: vec![ty_list_ptr.clone()] },
        ],
      },
      Enum {
        name: "D_Opt".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor { name: "Some".into(), fields: vec![Type::Field] },
        ],
      },
    ];

    // fn 0: BytesPrim::byte_crumbs4(b: Field) -> Field
    let f0 = Function {
      name: "BytesPrim::byte_crumbs4".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 1,
      code: vec![Instruction::Ret { value: vec![0] }],
    };

    // fn 1: ByteCursor.next(cur: &D_Cur) -> Field (calls fn 0 once)
    let f1 = Function {
      name: "Prog::f1".into(),
      params: vec![ty_cur_ptr.clone()],
      result: Type::Field,
      registers: 3,
      code: vec![
        Instruction::Literal { dest: 1, value: 0 },
        Instruction::Call { function: 0, args: vec![1], dest: vec![2] },
        Instruction::Ret { value: vec![2] },
      ],
    };

    // fn 2: AddrTrie.findGo(cur, k, t) -> Field (self-recursive, calls fn 1)
    let f2 = Function {
      name: "Prog::f2".into(),
      params: vec![
        ty_cur_ptr.clone(),
        ty_list_ptr.clone(),
        ty_atrie_ptr.clone(),
      ],
      result: Type::Field,
      registers: 6,
      code: vec![
        Instruction::Call { function: 1, args: vec![0], dest: vec![3] },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call { function: 2, args: vec![0, 1, 2], dest: vec![4] },
        Instruction::Literal { dest: 5, value: 1 },
        Instruction::Ret { value: vec![5] },
      ],
    };

    // fn 3: RoleTrie.findGo(idx: Field, r: E_Role, t: &D_RTrie) -> Field (self-recursive)
    let f3 = Function {
      name: "Prog::f3".into(),
      params: vec![Type::Field, ty_role.clone(), ty_rtrie_ptr.clone()],
      result: Type::Field,
      registers: 6,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call { function: 3, args: vec![0, 1, 2], dest: vec![4] },
        Instruction::Literal { dest: 5, value: 1 },
        Instruction::Ret { value: vec![5] },
      ],
    };

    // fn 4: KeyTrie.find?(t: D_KTrie [r0=atrie, r1=rtrie], k: &D_Key [r2]) -> D_Opt [r10, r11]
    // Dispatches to RoleTrie.findGo (for Role tag=0 with shuffled idx=42) or
    // AddrTrie.findGo (for Id/Aux), returning D_Opt::Some(1) = [1, 1].
    let f4 = Function {
      name: "Prog::f4".into(),
      params: vec![ty_ktrie, ty_key_ptr.clone()],
      result: ty_opt,
      registers: 12,
      code: vec![
        // PC 0: Load key cell (width 3: tag, p0, p1) into r3, r4, r5
        Instruction::Load {
          r#type: ty_key.clone(),
          pointer: 2,
          dest: vec![3, 4, 5],
        },
        // PC 1: Branch on tag == 0 (Role) else PC 5
        Instruction::Branch { tests: vec![(3, 0)], otherwise: 5 },
        // PC 2..4: Role arm: call RoleTrie.findGo(42, r4, r1)
        Instruction::Literal { dest: 6, value: 42 },
        Instruction::Call { function: 3, args: vec![6, 4, 1], dest: vec![7] },
        Instruction::Jump { target: 8 },
        // PC 5..7: Non-role arm: build dummy cur & call AddrTrie.findGo(cur, r4, r0)
        Instruction::Store { r#type: ty_cur.clone(), value: vec![4], dest: 8 },
        Instruction::Call { function: 2, args: vec![8, 4, 0], dest: vec![9] },
        Instruction::Jump { target: 8 },
        // PC 8..10: Return D_Opt::Some(1)
        Instruction::Literal { dest: 10, value: 1 },
        Instruction::Literal { dest: 11, value: 1 },
        Instruction::Ret { value: vec![10, 11] },
      ],
    };

    // fn 5: decoy `splitRadix6Fast(w: Field) -> Field` calling byte_crumbs4 twice
    let f5 = Function {
      name: "Prog::f5".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 3,
      code: vec![
        Instruction::Call { function: 0, args: vec![0], dest: vec![1] },
        Instruction::Call { function: 0, args: vec![1], dest: vec![2] },
        Instruction::Ret { value: vec![2] },
      ],
    };

    // fn 6: entry building the 3 addresses, keys, trie, and executing lookups
    let mut code = Vec::new();
    let mut next_reg = 0usize;
    let alloc = |n: &mut usize| {
      let r = *n;
      *n += 1;
      r
    };
    let r_zero = alloc(&mut next_reg);
    let r_one = alloc(&mut next_reg);
    let r_two = alloc(&mut next_reg);
    let r_five = alloc(&mut next_reg);
    code.push(Instruction::Literal { dest: r_zero, value: 0 });
    code.push(Instruction::Literal { dest: r_one, value: 1 });
    code.push(Instruction::Literal { dest: r_two, value: 2 });
    code.push(Instruction::Literal { dest: r_five, value: 5 });

    // Store distinct rtrie (`Empty = [0, 0]`) & atrie (`Leaf(1) = [1, 1]`) cells
    let r_rtrie = alloc(&mut next_reg);
    let r_atrie = alloc(&mut next_reg);
    code.push(Instruction::Store {
      r#type: ty_rtrie,
      value: vec![r_zero, r_zero],
      dest: r_rtrie,
    });
    code.push(Instruction::Store {
      r#type: ty_atrie,
      value: vec![r_one, r_one],
      dest: r_atrie,
    });

    // Helper to build a 32-byte `D_List` pointer from `[u8; 32]`.
    let build_list = |bytes: [u8; 32],
                      code: &mut Vec<Instruction>,
                      next_reg: &mut usize|
     -> usize {
      let nil_ptr = alloc(next_reg);
      code.push(Instruction::Store {
        r#type: ty_list.clone(),
        value: vec![r_zero, r_zero, r_zero],
        dest: nil_ptr,
      });
      let mut tail = nil_ptr;
      for &b in bytes.iter().rev() {
        let rb = alloc(next_reg);
        let cell = alloc(next_reg);
        code.push(Instruction::Literal { dest: rb, value: u64::from(b) });
        code.push(Instruction::Store {
          r#type: ty_list.clone(),
          value: vec![r_one, rb, tail],
          dest: cell,
        });
        tail = cell;
      }
      tail
    };

    let l_used = build_list(addr_used, &mut code, &mut next_reg);
    let l_unused = build_list(addr_unused, &mut code, &mut next_reg);
    let l_aux_base = build_list(addr_aux_base, &mut code, &mut next_reg);

    // Store keys: Id = tag 2, Role = tag 0, Aux = tag 1
    let k_used = alloc(&mut next_reg);
    let k_unused = alloc(&mut next_reg);
    let k_aux_base = alloc(&mut next_reg);
    let k_aux = alloc(&mut next_reg);
    let k_role = alloc(&mut next_reg);
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_two, l_used, r_zero],
      dest: k_used,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_two, l_unused, r_zero],
      dest: k_unused,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_two, l_aux_base, r_zero],
      dest: k_aux_base,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_one, k_aux_base, r_zero],
      dest: k_aux,
    });
    code.push(Instruction::Store {
      r#type: ty_key,
      value: vec![r_zero, r_five, r_zero],
      dest: k_role,
    });

    // Call decoy splitRadix6Fast(0)
    let r_decoy = alloc(&mut next_reg);
    code.push(Instruction::Call {
      function: 5,
      args: vec![r_zero],
      dest: vec![r_decoy],
    });

    // Perform KeyTrie.find? calls:
    // - k_used: 3x (demanded!)
    // - k_unused: 2x (baseline only -> skipped!)
    // - k_role: 3x (demanded Role::NatAdd = idx 42!)
    // - k_aux_base: 2x, k_aux: 3x (aux demanded -> promotes addr_aux_base!)
    let mut call_find = |k_reg: usize, times: usize| {
      for _ in 0..times {
        let d0 = alloc(&mut next_reg);
        let d1 = alloc(&mut next_reg);
        code.push(Instruction::Call {
          function: 4,
          args: vec![r_atrie, r_rtrie, k_reg],
          dest: vec![d0, d1],
        });
      }
    };
    call_find(k_used, 3);
    call_find(k_unused, 2);
    call_find(k_role, 3);
    call_find(k_aux_base, 2);
    call_find(k_aux, 3);
    code.push(Instruction::Ret { value: vec![] });

    let f6 = Function {
      name: "IxVM::verify_claim".into(),
      params: vec![],
      result: Type::Tuple { items: vec![] },
      registers: next_reg,
      code,
    };

    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![f0, f1, f2, f3, f4, f5, f6],
      enums,
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "IxVM::verify_claim".into(),
        function: 6,
        inputs: vec![],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    program.check_field::<Val>().unwrap()
  }

  #[test]
  fn locator_returns_none_for_program_without_byte_crumbs4() {
    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![Function {
        name: "IxVM::verify_claim".into(),
        params: vec![],
        result: Type::Tuple { items: vec![] },
        registers: 0,
        code: vec![Instruction::Ret { value: vec![] }],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "IxVM::verify_claim".into(),
        function: 0,
        inputs: vec![],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    }
    .check_field::<Val>()
    .unwrap();
    assert!(FinalTrieLocator::locate(&program).is_none());
  }

  #[test]
  fn locator_finds_key_trie_and_extracts_exact_demanded_keys() {
    let addr_used: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(1));
    let addr_unused: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(65));
    let addr_aux_base: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(129));
    let addr_role_nat_add: [u8; 32] = [0xAA; 32];

    let program =
      synthetic_key_trie_program(addr_used, addr_unused, addr_aux_base);
    let locator = FinalTrieLocator::locate(&program)
      .expect("locator must find KeyTrie.find? and RoleTrie.findGo");
    assert_eq!(locator.handle_count(), 1);
    assert_eq!(locator.handles[0].key_find_fn, 4);
    assert_eq!(locator.handles[0].role_find_fn, 3);

    let record = program.execute("IxVM::verify_claim", vec![]).unwrap();
    let mut roles = RoleMaps::default();
    roles.addr_by_role.insert(Role::NatAdd, addr_role_nat_add);
    roles.role_by_addr.insert(addr_role_nat_add, Role::NatAdd);

    let env = ixon::Env::default();
    let extracted = locator.extract_needed_assumed(
      program.field(),
      &env,
      &roles,
      &[],
      &record,
    );

    assert_eq!(extracted.installed_count, 4);
    assert_eq!(extracted.demanded_raw, 3);
    assert!(extracted.needed.contains(&addr_used), "3x Id key must be kept");
    assert!(
      !extracted.needed.contains(&addr_unused),
      "2x baseline-only Id key must be skipped"
    );
    assert!(
      extracted.needed.contains(&addr_role_nat_add),
      "3x Role key with shuffled tag must map via RoleTrie.findGo"
    );
    assert!(
      extracted.needed.contains(&addr_aux_base),
      "3x Aux key must promote its base address"
    );
  }

  #[test]
  fn locator_handles_byte_crumbs_adapter_id_trie_hop_mode_param_and_u8_array_address()
   {
    let ty_u8 = Type::Enum { name: "UInt8::U8".into() };
    let ty_addr = Type::Tuple { items: vec![ty_u8; 32] };
    let ty_addr_ptr = Type::Ptr { target: Box::new(ty_addr.clone()) };
    let ty_mode = Type::Enum { name: "E_Mode".into() };
    let ty_cur = Type::Enum { name: "D_Cur".into() };
    let ty_cur_ptr = Type::Ptr { target: Box::new(ty_cur.clone()) };
    let ty_atrie = Type::Enum { name: "D_ATrie".into() };
    let ty_atrie_ptr = Type::Ptr { target: Box::new(ty_atrie.clone()) };
    let ty_rtrie = Type::Enum { name: "D_RTrie".into() };
    let ty_rtrie_ptr = Type::Ptr { target: Box::new(ty_rtrie.clone()) };
    let ty_role = Type::Enum { name: "E_Role".into() };
    let ty_ktrie = Type::Enum { name: "D_KTrie".into() };
    let ty_key = Type::Enum { name: "D_Key".into() };
    let ty_key_ptr = Type::Ptr { target: Box::new(ty_key.clone()) };
    let ty_opt = Type::Enum { name: "D_Opt".into() };
    let ty_pair = Type::Enum { name: "D_Pair".into() };

    let enums = vec![
      Enum {
        name: "UInt8::U8".into(),
        constructors: vec![Constructor {
          name: "U8".into(),
          fields: vec![Type::Field],
        }],
      },
      Enum {
        name: "E_Mode".into(),
        constructors: vec![
          Constructor { name: "Anon".into(), fields: vec![] },
          Constructor { name: "Meta".into(), fields: vec![] },
          Constructor { name: "Source".into(), fields: vec![] },
        ],
      },
      Enum {
        name: "D_Cur".into(),
        constructors: vec![Constructor {
          name: "Done".into(),
          fields: vec![ty_addr_ptr.clone()],
        }],
      },
      Enum {
        name: "D_ATrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor { name: "Leaf".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "D_RTrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor { name: "Leaf".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "E_Role".into(),
        constructors: (0..8)
          .map(|i| Constructor { name: format!("R{i}"), fields: vec![] })
          .collect(),
      },
      Enum {
        name: "D_KTrie".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![ty_rtrie_ptr.clone(), ty_atrie_ptr.clone()],
        }],
      },
      Enum {
        name: "D_Key".into(),
        constructors: vec![
          Constructor { name: "Id".into(), fields: vec![ty_addr_ptr.clone()] },
          Constructor { name: "Role".into(), fields: vec![ty_role.clone()] },
          Constructor {
            name: "Aux".into(),
            fields: vec![ty_key_ptr.clone(), Type::Field],
          },
        ],
      },
      Enum {
        name: "D_Opt".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor { name: "Some".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "D_Pair".into(),
        constructors: vec![Constructor {
          name: "Pair".into(),
          fields: vec![ty_key_ptr.clone(), Type::Field],
        }],
      },
    ];

    let f0 = Function {
      name: "BytesPrim::byte_crumbs4".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 1,
      code: vec![Instruction::Ret { value: vec![0] }],
    };
    // 1-param Field adapter `Ix.Kernel.byteCrumbs4`
    let f1 = Function {
      name: "Prog::f1".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 2,
      code: vec![
        Instruction::Call { function: 0, args: vec![0], dest: vec![1] },
        Instruction::Ret { value: vec![1] },
      ],
    };
    // `ByteCursor.next`
    let f2 = Function {
      name: "Prog::f2".into(),
      params: vec![ty_cur_ptr.clone()],
      result: Type::Field,
      registers: 3,
      code: vec![
        Instruction::Literal { dest: 1, value: 0 },
        Instruction::Call { function: 1, args: vec![1], dest: vec![2] },
        Instruction::Ret { value: vec![2] },
      ],
    };
    let ty_irr = Type::Tuple { items: vec![] };
    // `AddrTrie.findGo {α : Type} (cur, a, t)` (4 total params, 3 live!)
    let f3 = Function {
      name: "Prog::f3".into(),
      params: vec![
        ty_irr.clone(),
        ty_cur_ptr.clone(),
        ty_addr_ptr.clone(),
        ty_atrie_ptr.clone(),
      ],
      result: ty_opt.clone(),
      registers: 7,
      code: vec![
        Instruction::Call { function: 2, args: vec![0], dest: vec![3] },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 3,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Literal { dest: 6, value: 1 },
        Instruction::Ret { value: vec![6, 6] },
      ],
    };
    // `IdTrie.find? {α : Type} {md : Mode} (t, a)` (4 total params, 3 live!)
    let f4 = Function {
      name: "Prog::f4".into(),
      params: vec![
        ty_irr.clone(),
        ty_mode.clone(),
        ty_atrie_ptr.clone(),
        ty_addr_ptr,
      ],
      result: ty_opt.clone(),
      registers: 6,
      code: vec![
        Instruction::Store { r#type: ty_cur, value: vec![2], dest: 3 },
        Instruction::Call {
          function: 3,
          args: vec![3, 2, 1],
          dest: vec![4, 5],
        },
        Instruction::Ret { value: vec![4, 5] },
      ],
    };
    // `RoleTrie.findGo {α : Type} (idx, r, t)` (4 total params, 3 live!)
    let f5 = Function {
      name: "Prog::f5".into(),
      params: vec![ty_irr.clone(), Type::Field, ty_role, ty_rtrie_ptr],
      result: ty_opt.clone(),
      registers: 7,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 5,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Literal { dest: 6, value: 1 },
        Instruction::Ret { value: vec![6, 6] },
      ],
    };
    // Decoy 3-live-param self-recursive `splitKeyAux(md, k, acc) -> D_Pair`
    let f6 = Function {
      name: "Prog::f6".into(),
      params: vec![ty_mode.clone(), ty_key_ptr.clone(), Type::Field],
      result: ty_pair,
      registers: 6,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 6,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Ret { value: vec![1, 2] },
      ],
    };
    // `KeyTrie.find? {md : Mode} {α : Type} (t, k)` (4 total params, 3 live!)
    let f7 = Function {
      name: "Prog::f7".into(),
      params: vec![
        ty_mode.clone(),
        ty_irr.clone(),
        ty_ktrie.clone(),
        ty_key_ptr.clone(),
      ],
      result: ty_opt,
      registers: 14,
      code: vec![
        Instruction::Load {
          r#type: ty_key.clone(),
          pointer: 3,
          dest: vec![4, 5, 6],
        },
        Instruction::Branch { tests: vec![(4, 1)], otherwise: 5 },
        Instruction::Literal { dest: 7, value: 42 },
        Instruction::Call {
          function: 5,
          args: vec![7, 5, 1],
          dest: vec![8, 9],
        },
        Instruction::Ret { value: vec![8, 9] },
        Instruction::Branch { tests: vec![(4, 2)], otherwise: 8 },
        Instruction::Call {
          function: 6,
          args: vec![0, 3, 6],
          dest: vec![10, 11],
        },
        Instruction::Jump { target: 8 },
        Instruction::Call {
          function: 4,
          args: vec![0, 2, 5],
          dest: vec![12, 13],
        },
        Instruction::Ret { value: vec![12, 13] },
      ],
    };
    // Wrapper `KeyTrie.contains {md : Mode} {α : Type} (t, k)`
    let f8 = Function {
      name: "Prog::f8".into(),
      params: vec![ty_mode, ty_irr, ty_ktrie, ty_key_ptr],
      result: Type::Field,
      registers: 6,
      code: vec![
        Instruction::Call {
          function: 7,
          args: vec![0, 1, 2, 3],
          dest: vec![4, 5],
        },
        Instruction::Ret { value: vec![4] },
      ],
    };

    let addr_used: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(11));
    let addr_unused: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(77));
    let addr_role_nat_add: [u8; 32] = [0xBB; 32];

    let mut code = Vec::new();
    let mut next_reg = 0usize;
    let alloc = |n: &mut usize| {
      let r = *n;
      *n += 1;
      r
    };
    let r_zero = alloc(&mut next_reg);
    let r_one = alloc(&mut next_reg);
    let r_five = alloc(&mut next_reg);
    code.push(Instruction::Literal { dest: r_zero, value: 0 });
    code.push(Instruction::Literal { dest: r_one, value: 1 });
    code.push(Instruction::Literal { dest: r_five, value: 5 });

    let r_rtrie = alloc(&mut next_reg);
    let r_atrie = alloc(&mut next_reg);
    code.push(Instruction::Store {
      r#type: ty_rtrie,
      value: vec![r_zero, r_zero],
      dest: r_rtrie,
    });
    code.push(Instruction::Store {
      r#type: ty_atrie,
      value: vec![r_one, r_one],
      dest: r_atrie,
    });

    let store_addr = |bytes: [u8; 32],
                      code: &mut Vec<Instruction>,
                      next_reg: &mut usize|
     -> usize {
      let mut regs = Vec::with_capacity(32);
      for b in bytes {
        let rb = alloc(next_reg);
        code.push(Instruction::Literal { dest: rb, value: u64::from(b) });
        regs.push(rb);
      }
      let ptr = alloc(next_reg);
      code.push(Instruction::Store {
        r#type: ty_addr.clone(),
        value: regs,
        dest: ptr,
      });
      ptr
    };

    let a_used = store_addr(addr_used, &mut code, &mut next_reg);
    let a_unused = store_addr(addr_unused, &mut code, &mut next_reg);
    let k_used = alloc(&mut next_reg);
    let k_unused = alloc(&mut next_reg);
    let k_role = alloc(&mut next_reg);
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_zero, a_used, r_zero],
      dest: k_used,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_zero, a_unused, r_zero],
      dest: k_unused,
    });
    code.push(Instruction::Store {
      r#type: ty_key,
      value: vec![r_one, r_five, r_zero],
      dest: k_role,
    });

    let mut call_find = |k_reg: usize, times: usize| {
      for _ in 0..times {
        let d0 = alloc(&mut next_reg);
        let d1 = alloc(&mut next_reg);
        code.push(Instruction::Call {
          function: 7,
          args: vec![r_zero, r_rtrie, r_atrie, k_reg],
          dest: vec![d0, d1],
        });
      }
    };
    call_find(k_used, 2);
    call_find(k_unused, 2);
    call_find(k_role, 3);
    // Extra call via wrapper `f8` (`KeyTrie.contains`) brings `k_used` to 3x!
    let d_wrap = alloc(&mut next_reg);
    code.push(Instruction::Call {
      function: 8,
      args: vec![r_zero, r_rtrie, r_atrie, k_used],
      dest: vec![d_wrap],
    });
    code.push(Instruction::Ret { value: vec![] });

    let f9 = Function {
      name: "IxVM::verify_claim".into(),
      params: vec![],
      result: Type::Tuple { items: vec![] },
      registers: next_reg,
      code,
    };

    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![f0, f1, f2, f3, f4, f5, f6, f7, f8, f9],
      enums,
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "IxVM::verify_claim".into(),
        function: 9,
        inputs: vec![],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    }
    .check_field::<Val>()
    .unwrap();

    let locator = FinalTrieLocator::locate_verbose(&program).expect(
      "locator must handle byteCrumbs4 adapter + IdTrie hop + 3-param Mode",
    );
    assert_eq!(locator.handle_count(), 1);
    assert_eq!(locator.handles[0].key_find_fn, 7);
    assert_eq!(locator.handles[0].role_find_fn, 5);
    assert_eq!(locator.handles[0].key_find_prefix_width, 1);

    let record = program.execute("IxVM::verify_claim", vec![]).unwrap();
    let mut roles = RoleMaps::default();
    roles.addr_by_role.insert(Role::NatAdd, addr_role_nat_add);
    roles.role_by_addr.insert(addr_role_nat_add, Role::NatAdd);
    let env = ixon::Env::default();
    let extracted = locator.extract_needed_assumed(
      program.field(),
      &env,
      &roles,
      &[],
      &record,
    );
    assert_eq!(extracted.installed_count, 3);
    assert_eq!(extracted.demanded_raw, 2);
    assert!(extracted.needed.contains(&addr_used));
    assert!(!extracted.needed.contains(&addr_unused));
    assert!(extracted.needed.contains(&addr_role_nat_add));
  }

  #[test]
  fn locator_handles_multiple_specialized_key_trie_pairs_and_filters_unit_tries()
   {
    let ty_u8 = Type::Enum { name: "UInt8::U8".into() };
    let ty_addr = Type::Tuple { items: vec![ty_u8; 32] };
    let ty_addr_ptr = Type::Ptr { target: Box::new(ty_addr.clone()) };
    let ty_mode = Type::Enum { name: "E_Mode".into() };
    let ty_cur = Type::Enum { name: "D_Cur".into() };
    let ty_cur_ptr = Type::Ptr { target: Box::new(ty_cur.clone()) };
    let ty_atrie = Type::Enum { name: "D_ATrie".into() };
    let ty_atrie_ptr = Type::Ptr { target: Box::new(ty_atrie.clone()) };
    let ty_rtrie = Type::Enum { name: "D_RTrie".into() };
    let ty_rtrie_ptr = Type::Ptr { target: Box::new(ty_rtrie.clone()) };
    let ty_role = Type::Enum { name: "E_Role".into() };
    let ty_ktrie = Type::Enum { name: "D_KTrie".into() };
    let ty_key = Type::Enum { name: "D_Key".into() };
    let ty_key_ptr = Type::Ptr { target: Box::new(ty_key.clone()) };
    let ty_opt = Type::Enum { name: "D_Opt".into() };
    let ty_irr = Type::Tuple { items: vec![] };
    let ty_opt_unit = Type::Enum { name: "D_OptUnit".into() };

    let enums = vec![
      Enum {
        name: "UInt8::U8".into(),
        constructors: vec![Constructor {
          name: "U8".into(),
          fields: vec![Type::Field],
        }],
      },
      Enum {
        name: "E_Mode".into(),
        constructors: vec![
          Constructor { name: "Anon".into(), fields: vec![] },
          Constructor { name: "Meta".into(), fields: vec![] },
          Constructor { name: "Source".into(), fields: vec![] },
        ],
      },
      Enum {
        name: "D_Cur".into(),
        constructors: vec![Constructor {
          name: "Done".into(),
          fields: vec![ty_addr_ptr.clone()],
        }],
      },
      Enum {
        name: "D_ATrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor { name: "Leaf".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "D_RTrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor { name: "Leaf".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "E_Role".into(),
        constructors: (0..8)
          .map(|i| Constructor { name: format!("R{i}"), fields: vec![] })
          .collect(),
      },
      Enum {
        name: "D_KTrie".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![ty_rtrie_ptr.clone(), ty_atrie_ptr.clone()],
        }],
      },
      Enum {
        name: "D_Key".into(),
        constructors: vec![
          Constructor { name: "Id".into(), fields: vec![ty_addr_ptr.clone()] },
          Constructor { name: "Role".into(), fields: vec![ty_role.clone()] },
          Constructor {
            name: "Aux".into(),
            fields: vec![ty_key_ptr.clone(), Type::Field],
          },
        ],
      },
      Enum {
        name: "D_Opt".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor { name: "Some".into(), fields: vec![Type::Field] },
        ],
      },
      Enum {
        name: "D_OptUnit".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor { name: "Some".into(), fields: vec![ty_irr.clone()] },
        ],
      },
    ];

    let f0 = Function {
      name: "BytesPrim::byte_crumbs4".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 1,
      code: vec![Instruction::Ret { value: vec![0] }],
    };
    let f1 = Function {
      name: "Prog::f1".into(),
      params: vec![ty_cur_ptr.clone()],
      result: Type::Field,
      registers: 3,
      code: vec![
        Instruction::Literal { dest: 1, value: 0 },
        Instruction::Call { function: 0, args: vec![1], dest: vec![2] },
        Instruction::Ret { value: vec![2] },
      ],
    };
    // Specialized FinalTrie pair A: 3/3 live params (md, t, k) -> D_Opt
    let f2 = Function {
      name: "Prog::f2".into(),
      params: vec![
        ty_cur_ptr.clone(),
        ty_addr_ptr.clone(),
        ty_atrie_ptr.clone(),
      ],
      result: ty_opt.clone(),
      registers: 7,
      code: vec![
        Instruction::Call { function: 1, args: vec![0], dest: vec![3] },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 2,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Literal { dest: 6, value: 1 },
        Instruction::Ret { value: vec![6, 6] },
      ],
    };
    let f3 = Function {
      name: "Prog::f3".into(),
      params: vec![Type::Field, ty_role.clone(), ty_rtrie_ptr.clone()],
      result: ty_opt.clone(),
      registers: 7,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 3,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Literal { dest: 6, value: 1 },
        Instruction::Ret { value: vec![6, 6] },
      ],
    };
    let f4 = Function {
      name: "Prog::f4".into(),
      params: vec![ty_mode.clone(), ty_ktrie.clone(), ty_key_ptr.clone()],
      result: ty_opt.clone(),
      registers: 11,
      code: vec![
        Instruction::Load {
          r#type: ty_key.clone(),
          pointer: 3,
          dest: vec![4, 5, 6],
        },
        Instruction::Branch { tests: vec![(4, 1)], otherwise: 5 },
        Instruction::Literal { dest: 7, value: 42 },
        Instruction::Call {
          function: 3,
          args: vec![7, 5, 1],
          dest: vec![8, 9],
        },
        Instruction::Ret { value: vec![8, 9] },
        Instruction::Store { r#type: ty_cur.clone(), value: vec![5], dest: 10 },
        Instruction::Call {
          function: 2,
          args: vec![10, 5, 2],
          dest: vec![8, 9],
        },
        Instruction::Ret { value: vec![8, 9] },
      ],
    };
    // Polymorphic FinalTrie pair B: 2/4 live params (irr, irr, t, k) -> D_Opt
    let f5 = Function {
      name: "Prog::f5".into(),
      params: vec![
        ty_irr.clone(),
        ty_cur_ptr.clone(),
        ty_addr_ptr.clone(),
        ty_atrie_ptr.clone(),
      ],
      result: ty_opt.clone(),
      registers: 7,
      code: vec![
        Instruction::Call { function: 1, args: vec![0], dest: vec![3] },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 5,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Literal { dest: 6, value: 1 },
        Instruction::Ret { value: vec![6, 6] },
      ],
    };
    let f6 = Function {
      name: "Prog::f6".into(),
      params: vec![
        ty_irr.clone(),
        Type::Field,
        ty_role.clone(),
        ty_rtrie_ptr.clone(),
      ],
      result: ty_opt.clone(),
      registers: 7,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: 6,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Literal { dest: 6, value: 1 },
        Instruction::Ret { value: vec![6, 6] },
      ],
    };
    let f7 = Function {
      name: "Prog::f7".into(),
      params: vec![
        ty_irr.clone(),
        ty_irr,
        ty_ktrie.clone(),
        ty_key_ptr.clone(),
      ],
      result: ty_opt,
      registers: 10,
      code: vec![
        Instruction::Load {
          r#type: ty_key.clone(),
          pointer: 2,
          dest: vec![3, 4, 5],
        },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 5 },
        Instruction::Literal { dest: 6, value: 42 },
        Instruction::Call {
          function: 6,
          args: vec![6, 4, 0],
          dest: vec![7, 8],
        },
        Instruction::Ret { value: vec![7, 8] },
        Instruction::Store { r#type: ty_cur.clone(), value: vec![4], dest: 9 },
        Instruction::Call {
          function: 5,
          args: vec![9, 4, 1],
          dest: vec![7, 8],
        },
        Instruction::Ret { value: vec![7, 8] },
      ],
    };
    // KeyTrie Unit pair C (`Option Unit` -> 0-width payload, filtered out)
    let f8 = Function {
      name: "Prog::f8".into(),
      params: vec![ty_cur_ptr, ty_addr_ptr, ty_atrie_ptr],
      result: ty_opt_unit.clone(),
      registers: 6,
      code: vec![
        Instruction::Call { function: 1, args: vec![0], dest: vec![3] },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call { function: 8, args: vec![0, 1, 2], dest: vec![4] },
        Instruction::Literal { dest: 5, value: 1 },
        Instruction::Ret { value: vec![5] },
      ],
    };
    let f9 = Function {
      name: "Prog::f9".into(),
      params: vec![Type::Field, ty_role, ty_rtrie_ptr],
      result: ty_opt_unit.clone(),
      registers: 6,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call { function: 9, args: vec![0, 1, 2], dest: vec![4] },
        Instruction::Literal { dest: 5, value: 1 },
        Instruction::Ret { value: vec![5] },
      ],
    };
    let f10 = Function {
      name: "Prog::f10".into(),
      params: vec![ty_mode, ty_ktrie, ty_key_ptr],
      result: ty_opt_unit,
      registers: 10,
      code: vec![
        Instruction::Load {
          r#type: ty_key.clone(),
          pointer: 3,
          dest: vec![4, 5, 6],
        },
        Instruction::Branch { tests: vec![(4, 1)], otherwise: 5 },
        Instruction::Literal { dest: 7, value: 42 },
        Instruction::Call { function: 9, args: vec![7, 5, 1], dest: vec![8] },
        Instruction::Ret { value: vec![8] },
        Instruction::Store { r#type: ty_cur, value: vec![5], dest: 9 },
        Instruction::Call { function: 8, args: vec![9, 5, 2], dest: vec![8] },
        Instruction::Ret { value: vec![8] },
      ],
    };

    let addr_split: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(1));
    let addr_unused: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(41));
    let addr_aux_base: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(81));
    let addr_empty_payload: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(121));
    let addr_unit_only: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(161));

    let mut code = Vec::new();
    let mut next_reg = 0usize;
    let alloc = |n: &mut usize| {
      let r = *n;
      *n += 1;
      r
    };
    let r_zero = alloc(&mut next_reg);
    let r_one = alloc(&mut next_reg);
    let r_two = alloc(&mut next_reg);
    let r_seven = alloc(&mut next_reg);
    code.push(Instruction::Literal { dest: r_zero, value: 0 });
    code.push(Instruction::Literal { dest: r_one, value: 1 });
    code.push(Instruction::Literal { dest: r_two, value: 2 });
    code.push(Instruction::Literal { dest: r_seven, value: 7 });

    let r_rtrie = alloc(&mut next_reg);
    let r_atrie = alloc(&mut next_reg);
    code.push(Instruction::Store {
      r#type: ty_rtrie,
      value: vec![r_zero, r_zero],
      dest: r_rtrie,
    });
    code.push(Instruction::Store {
      r#type: ty_atrie,
      value: vec![r_one, r_one],
      dest: r_atrie,
    });

    let store_addr = |bytes: [u8; 32],
                      code: &mut Vec<Instruction>,
                      next_reg: &mut usize|
     -> usize {
      let mut regs = Vec::with_capacity(32);
      for b in bytes {
        let rb = alloc(next_reg);
        code.push(Instruction::Literal { dest: rb, value: u64::from(b) });
        regs.push(rb);
      }
      let ptr = alloc(next_reg);
      code.push(Instruction::Store {
        r#type: ty_addr.clone(),
        value: regs,
        dest: ptr,
      });
      ptr
    };

    let a_split = store_addr(addr_split, &mut code, &mut next_reg);
    let a_unused = store_addr(addr_unused, &mut code, &mut next_reg);
    let a_aux_base = store_addr(addr_aux_base, &mut code, &mut next_reg);
    let a_empty_payload =
      store_addr(addr_empty_payload, &mut code, &mut next_reg);
    let a_unit_only = store_addr(addr_unit_only, &mut code, &mut next_reg);

    let k_split = alloc(&mut next_reg);
    let k_unused = alloc(&mut next_reg);
    let k_aux_base = alloc(&mut next_reg);
    let k_aux = alloc(&mut next_reg);
    let k_empty_payload = alloc(&mut next_reg);
    let k_aux_empty = alloc(&mut next_reg);
    let k_unit_only = alloc(&mut next_reg);
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_zero, a_split, r_zero],
      dest: k_split,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_zero, a_unused, r_zero],
      dest: k_unused,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_zero, a_aux_base, r_zero],
      dest: k_aux_base,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_two, k_aux_base, r_seven],
      dest: k_aux,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_zero, a_empty_payload, r_zero],
      dest: k_empty_payload,
    });
    code.push(Instruction::Store {
      r#type: ty_key.clone(),
      value: vec![r_two, k_empty_payload, r_seven],
      dest: k_aux_empty,
    });
    code.push(Instruction::Store {
      r#type: ty_key,
      value: vec![r_zero, a_unit_only, r_zero],
      dest: k_unit_only,
    });

    let call_find = |code: &mut Vec<Instruction>,
                     next_reg: &mut usize,
                     function: usize,
                     args: &[usize],
                     n_dest: usize,
                     times: usize| {
      for _ in 0..times {
        let mut dest = Vec::with_capacity(n_dest);
        for _ in 0..n_dest {
          dest.push(alloc(next_reg));
        }
        code.push(Instruction::Call { function, args: args.to_vec(), dest });
      }
    };

    // Split across pair A (2x) + pair B (1x) -> total 3x > 2 (demanded!)
    call_find(
      &mut code,
      &mut next_reg,
      4,
      &[r_zero, r_rtrie, r_atrie, k_split],
      2,
      2,
    );
    call_find(&mut code, &mut next_reg, 7, &[r_rtrie, r_atrie, k_split], 2, 1);
    // Unused baseline-only on pair A (2x) -> skipped!
    call_find(
      &mut code,
      &mut next_reg,
      4,
      &[r_zero, r_rtrie, r_atrie, k_unused],
      2,
      2,
    );
    // Aux split across pair A (2x) + pair B (1x) -> total 3x >= 3 (promotes base!)
    call_find(
      &mut code,
      &mut next_reg,
      4,
      &[r_zero, r_rtrie, r_atrie, k_aux_base],
      2,
      2,
    );
    call_find(
      &mut code,
      &mut next_reg,
      4,
      &[r_zero, r_rtrie, r_atrie, k_aux],
      2,
      2,
    );
    call_find(&mut code, &mut next_reg, 7, &[r_rtrie, r_atrie, k_aux], 2, 1);
    // Non-modeled struct with empty `models.payloads` entry: 1 direct aux ->
    // baseline = 2 + 1 = 3, so 3x base + 2x aux must stay pruned!
    call_find(
      &mut code,
      &mut next_reg,
      4,
      &[r_zero, r_rtrie, r_atrie, k_empty_payload],
      2,
      3,
    );
    call_find(
      &mut code,
      &mut next_reg,
      4,
      &[r_zero, r_rtrie, r_atrie, k_aux_empty],
      2,
      2,
    );
    // Unit-trie key queried 5x on filtered-out pair C -> ignored!
    call_find(
      &mut code,
      &mut next_reg,
      10,
      &[r_zero, r_rtrie, r_atrie, k_unit_only],
      1,
      5,
    );
    code.push(Instruction::Ret { value: vec![] });

    let f11 = Function {
      name: "IxVM::verify_claim".into(),
      params: vec![],
      result: Type::Tuple { items: vec![] },
      registers: next_reg,
      code,
    };

    let program = Program {
      version: VERSION,
      modulus: GOLDILOCKS,
      functions: vec![f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11],
      enums,
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "IxVM::verify_claim".into(),
        function: 11,
        inputs: vec![],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    }
    .check_field::<Val>()
    .unwrap();

    let locator = FinalTrieLocator::locate_verbose(&program)
      .expect("locator must accept multiple FinalTrie specializations");
    assert_eq!(locator.handle_count(), 2);
    assert_eq!(locator.handles[0].key_find_fn, 4);
    assert_eq!(locator.handles[0].role_find_fn, 3);
    assert_eq!(locator.handles[0].key_find_prefix_width, 1);
    assert_eq!(locator.handles[1].key_find_fn, 7);
    assert_eq!(locator.handles[1].role_find_fn, 6);
    assert_eq!(locator.handles[1].key_find_prefix_width, 0);

    let record = program.execute("IxVM::verify_claim", vec![]).unwrap();
    let roles = RoleMaps::default();
    let mut env = ixon::Env::default();
    let mut models = ixon::model_advice::ModelAdvice::default();
    models
      .payloads
      .insert(Address::from_slice(&addr_empty_payload).unwrap(), Vec::new());
    env.models = std::sync::Arc::new(models);

    let extracted = locator.extract_needed_assumed(
      program.field(),
      &env,
      &roles,
      &[],
      &record,
    );
    assert_eq!(extracted.installed_count, 4);
    assert_eq!(extracted.demanded_raw, 2);
    assert!(
      extracted.needed.contains(&addr_split),
      "2x on handle A + 1x on handle B must sum to 3x (demanded)"
    );
    assert!(
      extracted.needed.contains(&addr_aux_base),
      "2x + 1x aux lookups across handles must sum to 3x and promote base"
    );
    assert!(!extracted.needed.contains(&addr_unused));
    assert!(
      !extracted.needed.contains(&addr_empty_payload),
      "empty models.payloads entry must not suppress aux_bump"
    );
    assert!(
      !extracted.needed.contains(&addr_unit_only),
      "filtered KeyTrie Unit pair must not pollute needed set"
    );

    let hints = program.prepare_hints(&[]).unwrap();
    let demand_rec = hints
      .execute_demand("IxVM::verify_claim", vec![], locator.demand_plan())
      .unwrap();
    assert_eq!(demand_rec.output, record.output);
    let fast_extracted = locator.extract_needed_assumed_demand(
      program.field(),
      &env,
      &roles,
      &[],
      &demand_rec,
    );
    verify_demand_parity(&fast_extracted, &extracted).unwrap();
  }

  #[test]
  fn fast_demand_matches_full_eager_needed_set_bit_identically() {
    let addr_used: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(1));
    let addr_unused: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(65));
    let addr_aux_base: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(129));
    let addr_role_nat_add: [u8; 32] = [0xAA; 32];

    let program =
      synthetic_key_trie_program(addr_used, addr_unused, addr_aux_base);
    let locator = FinalTrieLocator::locate(&program).expect("locator");
    let hints = program.prepare_hints(&[]).unwrap();

    let eager_rec = hints.execute("IxVM::verify_claim", vec![]).unwrap();
    let demand_rec = hints
      .execute_demand("IxVM::verify_claim", vec![], locator.demand_plan())
      .unwrap();
    assert_eq!(demand_rec.output, eager_rec.output);

    let mut roles = RoleMaps::default();
    roles.addr_by_role.insert(Role::NatAdd, addr_role_nat_add);
    roles.role_by_addr.insert(addr_role_nat_add, Role::NatAdd);
    let env = ixon::Env::default();

    let eager_ext = locator.extract_needed_assumed(
      program.field(),
      &env,
      &roles,
      &[],
      &eager_rec,
    );
    let fast_ext = locator.extract_needed_assumed_demand(
      program.field(),
      &env,
      &roles,
      &[],
      &demand_rec,
    );
    verify_demand_parity(&fast_ext, &eager_ext).unwrap();
    // In this synthetic fixture `BytesPrim::byte_crumbs4` (fn 0) has width 1
    // rather than the real 4-word signature, so schema-gated detection keeps it
    // on MemoAdaptive (1 cached row, 0 intercept mismatches) rather than
    // blindly discarding its memo table.
    assert_eq!(demand_rec.queries.callable_rows(0), Some(1));

    // Negative control: parity checker flags any divergence loudly.
    let mut perturbed = fast_ext.clone();
    perturbed.needed.insert(addr_unused);
    let err = verify_demand_parity(&perturbed, &eager_ext).unwrap_err();
    assert!(err.contains("only_fast=1"), "unexpected error: {err}");
  }

  #[test]
  fn fast_demand_mode_respects_native_vs_interpreter_executors() {
    assert_eq!(FastDemandMode::parse(None), FastDemandMode::Auto);
    assert_eq!(FastDemandMode::parse(Some("auto")), FastDemandMode::Auto);
    assert_eq!(FastDemandMode::parse(Some("0")), FastDemandMode::Disabled);
    assert_eq!(FastDemandMode::parse(Some("false")), FastDemandMode::Disabled);
    assert_eq!(FastDemandMode::parse(Some("1")), FastDemandMode::Force);
    assert_eq!(FastDemandMode::parse(Some("force")), FastDemandMode::Force);

    assert!(FastDemandMode::Auto.enabled_for_executor(false));
    assert!(FastDemandMode::Auto.enabled_for_executor(true));
    assert!(!FastDemandMode::Disabled.enabled_for_executor(false));
    assert!(!FastDemandMode::Disabled.enabled_for_executor(true));
    assert!(FastDemandMode::Force.enabled_for_executor(false));
    assert!(FastDemandMode::Force.enabled_for_executor(true));
  }

  #[test]
  fn fast_demand_auto_density_gate_splits_dense_vs_sparse_claims() {
    // Dense and medium-density claims (1..=9 shard Init+Std, 24..=31 shard
    // Mathlib at 12..94%, exact 10% boundary): Auto stays on 1-pass sound
    // eager; Force overrides; Disabled stays off.
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 75_000, 75_000));
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 25_000, 39_378));
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 9_239, 25_129));
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 8_300, 34_000));
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 15, 100));
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 10, 100));
    assert!(FastDemandMode::Force.enabled_for_claim(true, 9_239, 25_129));
    assert!(!FastDemandMode::Disabled.enabled_for_claim(true, 500, 20_000));

    // Ultra-sparse claims (50-shard ~8%, 153-shard ~2.5%, exact 9% boundary):
    // Auto selects 2-pass fast-demand.
    assert!(FastDemandMode::Auto.enabled_for_claim(true, 9, 100));
    assert!(FastDemandMode::Auto.enabled_for_claim(true, 2_000, 25_000));
    assert!(FastDemandMode::Auto.enabled_for_claim(true, 500, 20_000));
    assert!(FastDemandMode::Auto.enabled_for_claim(false, 500, 20_000));

    // Degenerate zero-scope guard: Auto refuses, Force still forces.
    assert!(!FastDemandMode::Auto.enabled_for_claim(true, 0, 0));
    assert!(FastDemandMode::Force.enabled_for_claim(true, 0, 0));
  }

  #[test]
  fn owned_standalone_recr_promotes_major_block_deps() {
    use ixon::constant::{Axiom, Constructor, InductiveProj};
    use std::sync::Arc;

    let env = ixon::Env::default();
    let dep_addr = Address::hash(b"ctor_field_dep");
    let blk_addr = Address::hash(b"major_ind_block");
    let iprj_addr = Address::hash(b"major_ind_iprj");
    let rec_addr = Address::hash(b"owned_standalone_rec");

    env.store_const(
      dep_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      blk_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(1)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 1,
            field_modes: ixon::FieldModes::Inherited,
            typ: Arc::new(Expr::All(
              Arc::new(Expr::Ref(0, vec![])),
              Arc::new(Expr::Rec(0, vec![])),
            )),
          }],
        })]),
        vec![],
        vec![dep_addr.clone()],
        vec![Arc::new(Univ::Zero), Arc::new(Univ::Succ(Arc::new(Univ::Zero)))],
      ),
    );
    env.store_const(
      iprj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: blk_addr.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    // Standalone recursor: `∀ (motive : I → Prop) (h : ...) (t : I), motive t`
    let i_ref = Arc::new(Expr::Ref(0, vec![]));
    let motive =
      Arc::new(Expr::All(Arc::clone(&i_ref), Arc::new(Expr::Sort(0))));
    let rec_typ = Arc::new(Expr::All(
      motive,
      Arc::new(Expr::All(
        i_ref,
        Arc::new(Expr::App(Arc::new(Expr::Var(1)), Arc::new(Expr::Var(0)))),
      )),
    ));
    env.store_const(
      rec_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Recr(Recursor {
          k: false,
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          motives: 1,
          minors: 0,
          typ: rec_typ,
          rules: vec![],
        }),
        vec![],
        vec![iprj_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );

    let needed = close_compiled_demanded(
      &env,
      &RoleMaps::default(),
      &[rec_addr],
      &HashSet::new(),
    );
    assert!(needed.contains(iprj_addr.as_bytes()));
    assert!(needed.contains(blk_addr.as_bytes()));
    assert!(
      needed.contains(dep_addr.as_bytes()),
      "major inductive block's constructor dep must be retained when its standalone recursor is owned"
    );
  }

  #[test]
  fn owned_v1_impl_dep_outside_frontier_promotes_closure() {
    use ixon::{Constant, ConstantInfo, DefKind, Definition, Expr, Univ};
    use std::sync::Arc;

    let env = ixon::Env::default();
    let owned_lit = Address::from_slice(&[0x31u8; 32]).unwrap();
    let blob_addr = Address::from_slice(&[0x32u8; 32]).unwrap();
    let impl_role_addr = Address::from_slice(&[0x33u8; 32]).unwrap();
    let impl_dep_addr = Address::from_slice(&[0x34u8; 32]).unwrap();

    // `impl_dep_addr`: sub-frontier dep of the `Nat` literal's implicit role constant.
    env.store_const(
      impl_dep_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: ixon::DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    // `impl_role_addr` (bound to Role::Nat, NOT in `owned`, NOT in `thin_frontier`).
    env.store_const(
      impl_role_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: ixon::DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Ref(0, vec![])),
          value: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        vec![impl_dep_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    // `owned_lit`: owned constant with a `Nat` literal, referencing only `blob_addr`.
    env.store_const(
      owned_lit.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: ixon::DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Nat(0)),
        }),
        vec![],
        vec![blob_addr],
        vec![Arc::new(Univ::Zero)],
      ),
    );

    let mut roles = RoleMaps::default();
    roles.addr_by_role.insert(Role::Nat, *impl_role_addr.as_bytes());
    roles.role_by_addr.insert(*impl_role_addr.as_bytes(), Role::Nat);

    let needed =
      close_compiled_demanded(&env, &roles, &[owned_lit], &HashSet::new());
    assert!(needed.contains(impl_role_addr.as_bytes()));
    assert!(
      needed.contains(impl_dep_addr.as_bytes()),
      "non-frontier V1 implicit dep is promoted to owned-closure so its walk_edges stay needed"
    );
  }

  #[test]
  fn rec_ctor_bumps_uses_major_block_not_first_iprj() {
    use ixon::{
      Constant, ConstantInfo, Constructor, ConstructorProj, Expr, FieldModes,
      Inductive, InductiveProj, MutConst, Recursor, RecursorRule, Univ,
    };
    use std::sync::Arc;

    let env = ixon::Env::default();
    let param_blk = Address::from_slice(&[0x41u8; 32]).unwrap();
    let param_iprj = Address::from_slice(&[0x42u8; 32]).unwrap();
    let param_cprj = Address::from_slice(&[0x43u8; 32]).unwrap();
    let major_blk = Address::from_slice(&[0x44u8; 32]).unwrap();
    let major_iprj = Address::from_slice(&[0x45u8; 32]).unwrap();
    let major_cprj = Address::from_slice(&[0x46u8; 32]).unwrap();
    let rec_addr = Address::from_slice(&[0x47u8; 32]).unwrap();

    let mk_one_ctor_blk = || {
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(1)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 0,
            field_modes: FieldModes::Inherited,
            typ: Arc::new(Expr::Rec(0, vec![])),
          }],
        })]),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero), Arc::new(Univ::Succ(Arc::new(Univ::Zero)))],
      )
    };
    env.store_const(param_blk.clone(), mk_one_ctor_blk());
    env.store_const(
      param_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: param_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      param_cprj.clone(),
      Constant::with_tables(
        ConstantInfo::CPrj(ConstructorProj {
          idx: 0,
          cidx: 0,
          block: param_blk.clone(),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(major_blk.clone(), mk_one_ctor_blk());
    env.store_const(
      major_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: major_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      major_cprj.clone(),
      Constant::with_tables(
        ConstantInfo::CPrj(ConstructorProj {
          idx: 0,
          cidx: 0,
          block: major_blk.clone(),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    // Standalone recursor with `param_iprj` at `refs[0]` and `major_iprj` at
    // `refs[1]`: `∀ (p : Param) (motive : Major → Prop) (x : Major), motive x`.
    let p_ref = Arc::new(Expr::Ref(0, vec![]));
    let m_ref = Arc::new(Expr::Ref(1, vec![]));
    let motive =
      Arc::new(Expr::All(Arc::clone(&m_ref), Arc::new(Expr::Sort(0))));
    let rec_typ = Arc::new(Expr::All(
      p_ref,
      Arc::new(Expr::All(
        motive,
        Arc::new(Expr::All(
          m_ref,
          Arc::new(Expr::App(Arc::new(Expr::Var(1)), Arc::new(Expr::Var(0)))),
        )),
      )),
    ));
    env.store_const(
      rec_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Recr(Recursor {
          k: false,
          is_unsafe: false,
          lvls: 0,
          params: 1,
          indices: 0,
          motives: 1,
          minors: 0,
          typ: rec_typ,
          rules: vec![RecursorRule { fields: 0, rhs: Arc::new(Expr::Var(0)) }],
        }),
        vec![],
        vec![param_iprj, major_iprj],
        vec![Arc::new(Univ::Zero)],
      ),
    );

    let mut installed: FxHashMap<[u8; 32], (RootKey, u64)> =
      FxHashMap::default();
    for a in [&rec_addr, &param_cprj, &major_cprj] {
      let raw = *a.as_bytes();
      installed.insert(raw, (RootKey::Id(raw), 3));
    }

    let bumps = compute_rec_ctor_bumps(&env, &installed);
    assert_eq!(
      bumps.get(param_cprj.as_bytes()).copied().unwrap_or(0),
      0,
      "parameter-type IPrj preceding major IPrj in Recr.refs must not get bumped"
    );
    assert_eq!(
      bumps.get(major_cprj.as_bytes()).copied().unwrap_or(0),
      1,
      "major inductive's constructor must receive +1 bump"
    );
  }

  #[test]
  fn overlay_guided_closure_follows_deep_prop_struct_and_dprj_chain() {
    use ixon::{
      Axiom, Constant, ConstantInfo, Constructor, DefAsserts, DefKind,
      Definition, DefinitionProj, Expr, FieldModes, Inductive, InductiveProj,
      MutConst, Univ,
    };
    use std::sync::Arc;

    let env = ixon::Env::default();
    let prop_blk = Address::from_slice(&[0x51u8; 32]).unwrap();
    let prop_iprj = Address::from_slice(&[0x52u8; 32]).unwrap();
    let d1 = Address::from_slice(&[0x53u8; 32]).unwrap();
    let d2 = Address::from_slice(&[0x54u8; 32]).unwrap();
    let muts_blk = Address::from_slice(&[0x55u8; 32]).unwrap();
    let d3 = Address::from_slice(&[0x56u8; 32]).unwrap();
    let sib = Address::from_slice(&[0x57u8; 32]).unwrap();
    let d4 = Address::from_slice(&[0x58u8; 32]).unwrap();
    let leaf_ax = Address::from_slice(&[0x59u8; 32]).unwrap();
    let unrelated = Address::from_slice(&[0x5au8; 32]).unwrap();

    let mk_ax = || {
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      )
    };
    let mk_def = |refs: Vec<Address>| {
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        refs,
        vec![Arc::new(Univ::Zero)],
      )
    };

    env.store_const(leaf_ax.clone(), mk_ax());
    env.store_const(unrelated.clone(), mk_ax());
    env.store_const(d4.clone(), mk_def(vec![leaf_ax.clone()]));
    env.store_const(
      muts_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![
          MutConst::Defn(Definition {
            kind: DefKind::Definition,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
            value: Arc::new(Expr::Ref(0, vec![])),
          }),
          MutConst::Defn(Definition {
            kind: DefKind::Definition,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
            value: Arc::new(Expr::Ref(1, vec![])),
          }),
        ]),
        vec![],
        vec![d4.clone(), unrelated.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      d3.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 0, block: muts_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      sib.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 1, block: muts_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(d2.clone(), mk_def(vec![d3.clone()]));
    env.store_const(d1.clone(), mk_def(vec![d2.clone()]));
    // Assumed Prop-sorted 1-ctor structure whose field references `d1`.
    env.store_const(
      prop_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(0)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 1,
            field_modes: FieldModes::Inherited,
            typ: Arc::new(Expr::All(
              Arc::new(Expr::Ref(0, vec![])),
              Arc::new(Expr::Rec(0, vec![])),
            )),
          }],
        })]),
        vec![],
        vec![d1.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      prop_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: prop_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );

    let demanded = HashSet::from([*prop_iprj.as_bytes()]);
    let overlay_queried: FxHashSet<[u8; 32]> =
      [&d1, &d2, &d3, &d4, &leaf_ax].iter().map(|a| *a.as_bytes()).collect();

    let needed = close_compiled_demanded_with_overlay(
      &env,
      &RoleMaps::default(),
      &[],
      &demanded,
      Some(&overlay_queried),
    );
    for expected in [&prop_iprj, &prop_blk, &d1, &d2, &d3, &d4, &leaf_ax] {
      assert!(
        needed.contains(expected.as_bytes()),
        "overlay-guided closure must retain queried multi-hop dep"
      );
    }
    assert!(
      !needed.contains(unrelated.as_bytes()),
      "unqueried ref on intermediate DPrj parent block must stay pruned"
    );
    assert!(
      !needed.contains(sib.as_bytes()),
      "unqueried sibling DPrj must stay pruned"
    );
    assert!(
      !needed.contains(muts_blk.as_bytes()),
      "DPrj parent block must not be forced into needed by overlay traversal"
    );
  }

  #[test]
  fn owned_proj_defn_promotes_assumed_modeled_structure_block() {
    use ixon::{
      Axiom, Constant, ConstantInfo, Constructor, DefAsserts, DefKind,
      Definition, Expr, FieldModes, Inductive, InductiveProj, MutConst, Univ,
    };
    use std::sync::Arc;

    let mut env = ixon::Env::default();
    let dep_addr = Address::from_slice(&[0x61u8; 32]).unwrap();
    let blk_addr = Address::from_slice(&[0x62u8; 32]).unwrap();
    let iprj_addr = Address::from_slice(&[0x63u8; 32]).unwrap();
    let proj_addr = Address::from_slice(&[0x64u8; 32]).unwrap();

    env.store_const(
      dep_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      blk_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(1)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 1,
            field_modes: FieldModes::Inherited,
            typ: Arc::new(Expr::All(
              Arc::new(Expr::Ref(0, vec![])),
              Arc::new(Expr::Rec(0, vec![])),
            )),
          }],
        })]),
        vec![],
        vec![dep_addr.clone()],
        vec![Arc::new(Univ::Zero), Arc::new(Univ::Succ(Arc::new(Univ::Zero)))],
      ),
    );
    env.store_const(
      iprj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: blk_addr.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      proj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::All(
            Arc::new(Expr::Ref(0, vec![])),
            Arc::new(Expr::Sort(0)),
          )),
          value: Arc::new(Expr::Lam(
            Arc::new(Expr::Ref(0, vec![])),
            Arc::new(Expr::Prj(0, 0, Arc::new(Expr::Var(0)))),
          )),
        }),
        vec![],
        vec![iprj_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    let mut models = ixon::model_advice::ModelAdvice::default();
    models.payloads.insert(blk_addr.clone(), vec![1u8]);
    env.models = Arc::new(models);

    let needed = close_compiled_demanded(
      &env,
      &RoleMaps::default(),
      &[proj_addr],
      &HashSet::new(),
    );
    assert!(needed.contains(iprj_addr.as_bytes()));
    assert!(needed.contains(blk_addr.as_bytes()));
    assert!(
      needed.contains(dep_addr.as_bytes()),
      "assumed modeled structure block and its deps must be promoted when an owned projection defn targets it"
    );
  }

  #[test]
  fn assumed_proj_defn_promotes_assumed_modeled_structure_block() {
    use ixon::{
      Axiom, Constant, ConstantInfo, Constructor, DefAsserts, DefKind,
      Definition, DefinitionProj, Expr, FieldModes, Inductive, InductiveProj,
      MutConst, Univ,
    };
    use std::sync::Arc;

    let mut env = ixon::Env::default();
    let dep_addr = Address::from_slice(&[0x71u8; 32]).unwrap();
    let blk_addr = Address::from_slice(&[0x72u8; 32]).unwrap();
    let iprj_addr = Address::from_slice(&[0x73u8; 32]).unwrap();
    let proj_addr = Address::from_slice(&[0x74u8; 32]).unwrap();
    let root_defn_addr = Address::from_slice(&[0x75u8; 32]).unwrap();
    let muts_proj_addr = Address::from_slice(&[0x76u8; 32]).unwrap();
    let dprj_addr = Address::from_slice(&[0x77u8; 32]).unwrap();
    let root_dprj_addr = Address::from_slice(&[0x78u8; 32]).unwrap();

    env.store_const(
      dep_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      blk_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(1)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 1,
            field_modes: FieldModes::Inherited,
            typ: Arc::new(Expr::All(
              Arc::new(Expr::Ref(0, vec![])),
              Arc::new(Expr::Rec(0, vec![])),
            )),
          }],
        })]),
        vec![],
        vec![dep_addr.clone()],
        vec![Arc::new(Univ::Zero), Arc::new(Univ::Succ(Arc::new(Univ::Zero)))],
      ),
    );
    env.store_const(
      iprj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: blk_addr.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    let proj_def = Definition {
      kind: DefKind::Definition,
      safety: DefinitionSafety::Safe,
      asserts: DefAsserts::default(),
      lvls: 0,
      typ: Arc::new(Expr::All(
        Arc::new(Expr::Ref(0, vec![])),
        Arc::new(Expr::Sort(0)),
      )),
      value: Arc::new(Expr::Lam(
        Arc::new(Expr::Ref(0, vec![])),
        Arc::new(Expr::Prj(0, 0, Arc::new(Expr::Var(0)))),
      )),
    };
    env.store_const(
      proj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(proj_def.clone()),
        vec![],
        vec![iprj_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      root_defn_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        vec![proj_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      muts_proj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Defn(proj_def)]),
        vec![],
        vec![iprj_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      dprj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj {
          idx: 0,
          block: muts_proj_addr.clone(),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      root_dprj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        vec![dprj_addr.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    let mut models = ixon::model_advice::ModelAdvice::default();
    models.payloads.insert(blk_addr.clone(), vec![1u8]);
    env.models = Arc::new(models);

    let needed_defn = close_compiled_demanded(
      &env,
      &RoleMaps::default(),
      &[root_defn_addr],
      &HashSet::new(),
    );
    assert!(needed_defn.contains(proj_addr.as_bytes()));
    assert!(needed_defn.contains(iprj_addr.as_bytes()));
    assert!(needed_defn.contains(blk_addr.as_bytes()));
    assert!(
      needed_defn.contains(dep_addr.as_bytes()),
      "assumed modeled structure block and its deps must be promoted when an assumed projection defn targets it"
    );

    let needed_dprj = close_compiled_demanded(
      &env,
      &RoleMaps::default(),
      &[root_dprj_addr],
      &HashSet::new(),
    );
    assert!(needed_dprj.contains(dprj_addr.as_bytes()));
    assert!(needed_dprj.contains(iprj_addr.as_bytes()));
    assert!(needed_dprj.contains(blk_addr.as_bytes()));
    assert!(
      needed_dprj.contains(dep_addr.as_bytes()),
      "assumed modeled structure block and its deps must be promoted when an assumed DPrj projection targets it"
    );
  }

  #[test]
  fn pure_verify_shard_static_scope_skips_assumed_theorem_proof_terms() {
    use ixon::{
      constant::{Axiom, DefinitionProj},
      modes::DefAsserts,
    };
    use std::sync::Arc;
    let env = ixon::Env::new();
    let owned_thm = Address::hash(b"pv-shard-owned-thm");
    let owned_proof_dep = Address::hash(b"pv-shard-owned-proof-dep");
    let assumed_thm = Address::hash(b"pv-shard-assumed-thm");
    let assumed_thm_ty_dep = Address::hash(b"pv-shard-assumed-thm-ty-dep");
    let assumed_thm_proof_dep =
      Address::hash(b"pv-shard-assumed-thm-proof-dep");
    let assumed_defn = Address::hash(b"pv-shard-assumed-defn");
    let assumed_defn_val_dep = Address::hash(b"pv-shard-assumed-defn-val-dep");
    let dprj_blk = Address::hash(b"pv-shard-dprj-blk");
    let dprj_0 = Address::hash(b"pv-shard-dprj-0");
    let dprj_0_ty_dep = Address::hash(b"pv-shard-dprj-0-ty-dep");
    let dprj_0_proof_dep = Address::hash(b"pv-shard-dprj-0-proof-dep");
    let dprj_1_sibling_dep = Address::hash(b"pv-shard-dprj-1-sibling-dep");
    let ty_blob = Address::hash(b"pv-shard-ty-blob");
    let proof_blob = Address::hash(b"pv-shard-proof-blob");

    env.blobs.insert(ty_blob.clone(), vec![1, 2]);
    env.blobs.insert(proof_blob.clone(), vec![3, 4]);
    for a in [
      &owned_proof_dep,
      &assumed_thm_ty_dep,
      &assumed_thm_proof_dep,
      &assumed_defn_val_dep,
      &dprj_0_ty_dep,
      &dprj_0_proof_dep,
      &dprj_1_sibling_dep,
    ] {
      env.store_const(
        a.clone(),
        Constant::with_tables(
          ConstantInfo::Axio(Axiom {
            is_unsafe: false,
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
          }),
          vec![],
          vec![],
          vec![],
        ),
      );
    }
    // Assumed theorem: type uses `assumed_thm_ty_dep` + `ty_blob`; proof term
    // uses `assumed_thm_proof_dep` + `proof_blob`.
    env.store_const(
      assumed_thm.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::App(
            Arc::new(Expr::Ref(0, vec![])),
            Arc::new(Expr::Nat(2)),
          )),
          value: Arc::new(Expr::App(
            Arc::new(Expr::Ref(1, vec![])),
            Arc::new(Expr::Nat(3)),
          )),
        }),
        vec![],
        vec![
          assumed_thm_ty_dep.clone(),
          assumed_thm_proof_dep.clone(),
          ty_blob.clone(),
          proof_blob.clone(),
        ],
        vec![],
      ),
    );
    // Assumed unfoldable definition: both type and value must stay in scope.
    env.store_const(
      assumed_defn.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
          value: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        vec![assumed_defn_val_dep.clone()],
        vec![],
      ),
    );
    // Mutual theorem block projected via `dprj_0`: only member 0's type dep
    // is needed, not member 0's proof dep or sibling member 1's dep.
    env.store_const(
      dprj_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![
          MutConst::Defn(Definition {
            kind: DefKind::Theorem,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Ref(0, vec![])),
            value: Arc::new(Expr::Ref(1, vec![])),
          }),
          MutConst::Defn(Definition {
            kind: DefKind::Theorem,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Ref(2, vec![])),
            value: Arc::new(Expr::Sort(0)),
          }),
        ]),
        vec![],
        vec![
          dprj_0_ty_dep.clone(),
          dprj_0_proof_dep.clone(),
          dprj_1_sibling_dep.clone(),
        ],
        vec![],
      ),
    );
    env.store_const(
      dprj_0.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 0, block: dprj_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    // Owned theorem references `owned_proof_dep`, `assumed_thm`, `assumed_defn`,
    // and `dprj_0` in its value (which IS walked because it is owned).
    env.store_const(
      owned_thm.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Ref(0, vec![])),
          value: Arc::new(Expr::App(
            Arc::new(Expr::App(
              Arc::new(Expr::Ref(1, vec![])),
              Arc::new(Expr::Ref(2, vec![])),
            )),
            Arc::new(Expr::Ref(3, vec![])),
          )),
        }),
        vec![],
        vec![
          owned_proof_dep.clone(),
          assumed_thm.clone(),
          assumed_defn.clone(),
          dprj_0.clone(),
        ],
        vec![],
      ),
    );

    let (consts, blobs) = pure_verify_shard_static_scope(
      &env,
      &RoleMaps::default(),
      std::slice::from_ref(&owned_thm),
    );
    assert!(consts.contains(owned_thm.as_bytes()));
    assert!(consts.contains(owned_proof_dep.as_bytes()));
    assert!(consts.contains(assumed_thm.as_bytes()));
    assert!(consts.contains(assumed_thm_ty_dep.as_bytes()));
    assert!(
      !consts.contains(assumed_thm_proof_dep.as_bytes()),
      "assumed theorem proof-term dep must be pruned from shard static scope"
    );
    assert!(blobs.contains(ty_blob.as_bytes()));
    assert!(
      !blobs.contains(proof_blob.as_bytes()),
      "assumed theorem proof-term blob must be pruned from shard static scope"
    );
    assert!(consts.contains(assumed_defn.as_bytes()));
    assert!(consts.contains(assumed_defn_val_dep.as_bytes()));
    assert!(consts.contains(dprj_0.as_bytes()));
    assert!(consts.contains(dprj_blk.as_bytes()));
    assert!(consts.contains(dprj_0_ty_dep.as_bytes()));
    assert!(!consts.contains(dprj_0_proof_dep.as_bytes()));
    assert!(!consts.contains(dprj_1_sibling_dep.as_bytes()));
  }

  /// Both static scopes carry the recursor of every safe inductive block
  /// the claim installs, which nothing references, and what that recursor
  /// references; an unsafe block's recursor stays out. The shard scope
  /// installs only owned blocks: a block it reaches without owning it is
  /// assumed and gains no recursor.
  #[test]
  fn pure_verify_static_scopes_carry_safe_block_recursors() {
    use ixon::constant::{Axiom, indc_proj_constant};
    use std::sync::Arc;
    let env = ixon::Env::new();
    let store = |c: Constant| {
      let addr = c.commit().0;
      env.store_const(addr.clone(), c);
      addr
    };
    let rec_dep = store(Constant::new(ConstantInfo::Axio(Axiom {
      is_unsafe: false,
      lvls: 7,
      typ: Arc::new(Expr::Sort(0)),
    })));
    let block_with_recursor = |is_unsafe: bool, extra: Vec<Address>| {
      let mut ind =
        Constant::new(ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(0)),
          ctors: vec![],
        })]));
      ind.univs.push(Univ::zero());
      let block = store(ind);
      let projection = store(indc_proj_constant(0, block.clone()));
      let mut rec = Constant::new(ConstantInfo::Recr(Recursor {
        k: false,
        is_unsafe,
        lvls: 0,
        params: 0,
        motives: 1,
        minors: 0,
        indices: 0,
        typ: Expr::all(
          Expr::all(Expr::reference(0, vec![]), Expr::sort(0)),
          Expr::all(Expr::reference(0, vec![]), Expr::var(1)),
        ),
        rules: vec![],
      }));
      rec.refs.push(projection.clone());
      rec.refs.extend(extra);
      rec.univs.push(Univ::zero());
      (block, projection, store(rec))
    };
    let (block, projection, recursor) =
      block_with_recursor(false, vec![rec_dep.clone()]);
    let (unsafe_block, unsafe_projection, unsafe_recursor) =
      block_with_recursor(true, vec![]);
    let root = store(Constant::with_tables(
      ConstantInfo::Axio(Axiom {
        is_unsafe: false,
        lvls: 0,
        typ: Arc::new(Expr::App(
          Arc::new(Expr::Ref(0, vec![])),
          Arc::new(Expr::Ref(1, vec![])),
        )),
      }),
      vec![],
      vec![projection.clone(), unsafe_projection.clone()],
      vec![Univ::zero()],
    ));

    let roles = RoleMaps::default();
    let (full, _) =
      pure_verify_static_scope(&env, &roles, std::slice::from_ref(&root));
    let owned =
      [root.clone(), block, projection, unsafe_block, unsafe_projection];
    let (shard, _) = pure_verify_shard_static_scope(&env, &roles, &owned);
    for consts in [&full, &shard] {
      assert!(consts.contains(recursor.as_bytes()));
      assert!(consts.contains(rec_dep.as_bytes()));
      assert!(!consts.contains(unsafe_recursor.as_bytes()));
    }
    let (assumed_block, _) =
      pure_verify_shard_static_scope(&env, &roles, std::slice::from_ref(&root));
    assert!(!assumed_block.contains(recursor.as_bytes()));
    assert!(!assumed_block.contains(rec_dep.as_bytes()));
  }

  #[test]
  fn pure_verify_static_scope_and_expand_params_filter_prune_unrelated_entries()
  {
    use ixon::constant::{Axiom, DefinitionProj};
    use std::sync::Arc;
    let env = ixon::Env::new();
    let root = Address::hash(b"pv-scope-root");
    let dep = Address::hash(b"pv-scope-dep");
    let used_blob = Address::hash(b"pv-scope-blob-used");
    let unused_const = Address::hash(b"pv-scope-unused-const");
    let unused_blob = Address::hash(b"pv-scope-blob-unused");
    let nat_role_addr = Address::hash(b"pv-scope-nat-role");
    let dprj_blk = Address::hash(b"pv-scope-dprj-blk");
    let dprj_addr = Address::hash(b"pv-scope-dprj");

    env.blobs.insert(used_blob.clone(), vec![1, 2, 3]);
    env.blobs.insert(unused_blob.clone(), vec![9, 9, 9]);
    env.store_const(
      dep.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Nat(0)),
        }),
        vec![],
        vec![used_blob.clone()],
        vec![],
      ),
    );
    env.store_const(
      root.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Ref(0, vec![])),
        }),
        vec![],
        vec![dep.clone()],
        vec![],
      ),
    );
    env.store_const(
      nat_role_addr.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      unused_const.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Nat(0)),
        }),
        vec![],
        vec![unused_blob.clone()],
        vec![],
      ),
    );
    env.store_const(
      dprj_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Nat(0)),
        }),
        vec![],
        vec![used_blob.clone()],
        vec![],
      ),
    );
    env.store_const(
      dprj_addr.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 0, block: dprj_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );

    let mut roles = RoleMaps::default();
    roles.addr_by_role.insert(Role::Nat, *nat_role_addr.as_bytes());
    roles.role_by_addr.insert(*nat_role_addr.as_bytes(), Role::Nat);

    let (sc, sb) =
      pure_verify_static_scope(&env, &roles, std::slice::from_ref(&root));
    assert!(sc.contains(root.as_bytes()));
    assert!(sc.contains(dep.as_bytes()));
    assert!(
      sc.contains(nat_role_addr.as_bytes()),
      "Nat literal implicit role must be included"
    );
    assert!(
      !sc.contains(unused_const.as_bytes()),
      "unrelated constant must be pruned from static scope"
    );
    assert!(sb.contains(used_blob.as_bytes()));
    assert!(
      !sb.contains(unused_blob.as_bytes()),
      "unrelated blob must be pruned from static scope"
    );

    // expand_params_filter adds parent block of DPrj and its referenced blobs.
    let base: HashSet<[u8; 32]> = [*dprj_addr.as_bytes()].into_iter().collect();
    let (ec, eb) = expand_params_filter(&env, base);
    assert!(ec.contains(dprj_addr.as_bytes()));
    assert!(
      ec.contains(dprj_blk.as_bytes()),
      "DPrj parent block must be included in params filter"
    );
    assert!(
      eb.contains(used_blob.as_bytes()),
      "blobs referenced by parent block must be included"
    );
    assert!(!eb.contains(unused_blob.as_bytes()));
  }

  #[test]
  fn pure_verify_store_locator_extracts_collector_const_trie_and_preload_refs()
  {
    let addr_used: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(1));
    let addr_unused: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(65));
    let addr_aux_base: [u8; 32] =
      std::array::from_fn(|i| u8::try_from(i).unwrap().wrapping_add(129));
    // Collector-only addresses never queried in `KeyTrie.find?`:
    let addr_preload_ind: [u8; 32] = [0xA1; 32];
    let addr_ev_parent: [u8; 32] = [0xA2; 32];
    let addr_wit_leaf: [u8; 32] = [0xB1; 32];
    let addr_wit_bucket: [u8; 32] = [0xB2; 32];
    let addr_preload_blk: [u8; 32] = [0xC1; 32];

    // Extend the synthetic KeyTrie program with PureVerify's `Store`,
    // `LoadedEnv`, `ConstTrie` (leaf + branch + bucket with shuffled tags),
    // and the 3 self-recursive collector loops:
    //   - collectOwnedSetEnvStoreFuel -> Option (AddrNatTrie × LoadedEnv)
    //   - verifyModelWitnessesStore   -> Option (AddrNatTrie × ConstTrie)
    //   - preloadBlockRefsStore       -> LoadedEnv
    let base_checked =
      synthetic_key_trie_program(addr_used, addr_unused, addr_aux_base);
    let mut prog = base_checked.program().clone();

    let ty_dw = Type::Enum { name: "D_DigestWords".into() };
    let ty_dw_ptr = Type::Ptr { target: Box::new(ty_dw.clone()) };
    let ty_bytelist = Type::Enum { name: "D_ByteList".into() };
    let ty_bytelist_ptr = Type::Ptr { target: Box::new(ty_bytelist.clone()) };
    let ty_bignat = Type::Enum { name: "D_BigNatLimbs".into() };
    let ty_bignat_ptr = Type::Ptr { target: Box::new(ty_bignat.clone()) };
    let ty_blob_bucket = Type::Enum { name: "D_BlobBucket".into() };
    let ty_blob_bucket_ptr =
      Type::Ptr { target: Box::new(ty_blob_bucket.clone()) };
    let ty_blob_trie = Type::Enum { name: "D_BlobTrie".into() };
    let ty_blob_trie_ptr = Type::Ptr { target: Box::new(ty_blob_trie.clone()) };
    let ty_an_bucket = Type::Enum { name: "D_ANBucket".into() };
    let ty_an_bucket_ptr = Type::Ptr { target: Box::new(ty_an_bucket.clone()) };
    let ty_an_trie = Type::Enum { name: "D_ANTrie".into() };
    let ty_an_trie_ptr = Type::Ptr { target: Box::new(ty_an_trie.clone()) };
    let ty_store = Type::Enum { name: "D_Store".into() };
    let ty_store_ptr = Type::Ptr { target: Box::new(ty_store.clone()) };
    let ty_lc = Type::Enum { name: "D_LoadedConst".into() };
    let ty_lc_ptr = Type::Ptr { target: Box::new(ty_lc.clone()) };
    let ty_c_bucket = Type::Enum { name: "D_ConstBucket".into() };
    let ty_c_bucket_ptr = Type::Ptr { target: Box::new(ty_c_bucket.clone()) };
    let ty_c_trie = Type::Enum { name: "D_ConstTrie".into() };
    let ty_c_trie_ptr = Type::Ptr { target: Box::new(ty_c_trie.clone()) };
    let ty_dw_list = Type::Enum { name: "D_DWList".into() };
    let ty_dw_list_ptr = Type::Ptr { target: Box::new(ty_dw_list.clone()) };
    let ty_loaded_env = Type::Enum { name: "D_LoadedEnv".into() };
    let ty_loaded_env_ptr =
      Type::Ptr { target: Box::new(ty_loaded_env.clone()) };
    let ty_pair_env = Type::Enum { name: "D_PairEnv".into() };
    let ty_pair_env_ptr = Type::Ptr { target: Box::new(ty_pair_env.clone()) };
    let ty_opt_env = Type::Enum { name: "D_OptPairEnv".into() };
    let ty_pair_ct = Type::Enum { name: "D_PairCT".into() };
    let ty_pair_ct_ptr = Type::Ptr { target: Box::new(ty_pair_ct.clone()) };
    let ty_opt_ct = Type::Enum { name: "D_OptPairCT".into() };

    prog.enums.extend([
      Enum {
        name: "D_DigestWords".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![Type::Field; 8],
        }],
      },
      // Compiled `ByteList` (`Nil | Cons(Field, Ptr self)`) — must NOT be
      // confused with `BigNat` limb-lists.
      Enum {
        name: "D_ByteList".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![Type::Field, ty_bytelist_ptr.clone()],
          },
        ],
      },
      // Compiled IxCCAiur `BigNat` (`Lists::Node<[field; 8]>`): 2-ctor limb
      // list matching the real `AddrNatTrie` value type in compiled `IxVM`.
      Enum {
        name: "D_BigNatLimbs".into(),
        constructors: vec![
          Constructor {
            name: "Cons".into(),
            fields: vec![
              Type::Tuple { items: vec![Type::Field; 8] },
              ty_bignat_ptr.clone(),
            ],
          },
          Constructor { name: "Nil".into(), fields: vec![] },
        ],
      },
      Enum {
        name: "D_BlobBucket".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![
              ty_dw_ptr.clone(),
              ty_bytelist_ptr.clone(),
              ty_blob_bucket_ptr.clone(),
            ],
          },
        ],
      },
      Enum {
        name: "D_BlobTrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor {
            name: "Leaf".into(),
            fields: vec![ty_dw_ptr.clone(), ty_bytelist_ptr.clone()],
          },
          Constructor {
            name: "Branch".into(),
            fields: vec![ty_blob_trie_ptr.clone(); 4],
          },
          Constructor {
            name: "Bucket".into(),
            fields: vec![ty_blob_bucket_ptr.clone()],
          },
        ],
      },
      Enum {
        name: "D_ANBucket".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![
              ty_dw_ptr.clone(),
              ty_bignat_ptr.clone(),
              ty_an_bucket_ptr.clone(),
            ],
          },
        ],
      },
      Enum {
        name: "D_ANTrie".into(),
        constructors: vec![
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor {
            name: "Leaf".into(),
            fields: vec![ty_dw_ptr.clone(), ty_bignat_ptr.clone()],
          },
          Constructor {
            name: "Branch".into(),
            fields: vec![ty_an_trie_ptr.clone(); 4],
          },
          Constructor {
            name: "Bucket".into(),
            fields: vec![ty_an_bucket_ptr.clone()],
          },
        ],
      },
      Enum {
        name: "D_Store".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![
            Type::Field,
            ty_blob_trie_ptr.clone(),
            ty_blob_trie_ptr.clone(),
            ty_blob_trie_ptr.clone(),
            ty_blob_trie_ptr.clone(),
            ty_blob_trie_ptr.clone(),
            ty_an_trie_ptr.clone(),
          ],
        }],
      },
      Enum {
        name: "D_LoadedConst".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![
            ty_dw_ptr.clone(),
            Type::Field,
            Type::Field,
            Type::Field,
          ],
        }],
      },
      Enum {
        name: "D_ConstBucket".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![
              ty_dw_ptr.clone(),
              ty_lc_ptr.clone(),
              ty_c_bucket_ptr.clone(),
            ],
          },
        ],
      },
      // Shuffled constructor order (Bucket=0, Branch=1, Empty=2, Leaf=3)
      // to prove tag-order independence!
      Enum {
        name: "D_ConstTrie".into(),
        constructors: vec![
          Constructor {
            name: "Bucket".into(),
            fields: vec![ty_c_bucket_ptr.clone()],
          },
          Constructor {
            name: "Branch".into(),
            fields: vec![ty_c_trie_ptr.clone(); 4],
          },
          Constructor { name: "Empty".into(), fields: vec![] },
          Constructor {
            name: "Leaf".into(),
            fields: vec![ty_dw_ptr.clone(), ty_lc_ptr.clone()],
          },
        ],
      },
      Enum {
        name: "D_DWList".into(),
        constructors: vec![
          Constructor { name: "Nil".into(), fields: vec![] },
          Constructor {
            name: "Cons".into(),
            fields: vec![ty_dw_ptr.clone(), ty_dw_list_ptr.clone()],
          },
        ],
      },
      Enum {
        name: "D_LoadedEnv".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![
            ty_c_trie_ptr.clone(),
            ty_blob_trie_ptr.clone(),
            ty_an_trie_ptr.clone(),
            ty_an_trie_ptr.clone(),
            ty_an_trie_ptr.clone(),
            ty_dw_list_ptr.clone(),
            Type::Field,
          ],
        }],
      },
      Enum {
        name: "D_PairEnv".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![ty_an_trie_ptr.clone(), ty_loaded_env_ptr.clone()],
        }],
      },
      Enum {
        name: "D_OptPairEnv".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor {
            name: "Some".into(),
            fields: vec![ty_pair_env_ptr.clone()],
          },
        ],
      },
      Enum {
        name: "D_PairCT".into(),
        constructors: vec![Constructor {
          name: "Mk".into(),
          fields: vec![ty_an_trie_ptr.clone(), ty_c_trie_ptr.clone()],
        }],
      },
      Enum {
        name: "D_OptPairCT".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor {
            name: "Some".into(),
            fields: vec![ty_pair_ct_ptr.clone()],
          },
        ],
      },
    ]);

    let collect_owned_idx = prog.functions.len();
    let verify_wit_idx = collect_owned_idx + 1;
    let preload_blk_idx = collect_owned_idx + 2;
    let params_marker_idx = collect_owned_idx + 3;

    // Self-recursive `collectOwnedSetEnvStoreFuel(s, an, env) -> OptPairEnv`
    prog.functions.push(Function {
      name: "Prog::pv_collect_owned".into(),
      params: vec![
        ty_store_ptr.clone(),
        ty_an_trie_ptr.clone(),
        ty_loaded_env_ptr.clone(),
      ],
      result: ty_opt_env.clone(),
      registers: 8,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: collect_owned_idx,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Store {
          r#type: ty_pair_env.clone(),
          value: vec![1, 2],
          dest: 6,
        },
        Instruction::Literal { dest: 7, value: 1 },
        Instruction::Ret { value: vec![7, 6] },
      ],
    });

    // Self-recursive `verifyModelWitnessesStore(s, an, ct) -> OptPairCT`
    prog.functions.push(Function {
      name: "Prog::pv_verify_wit".into(),
      params: vec![
        ty_store_ptr.clone(),
        ty_an_trie_ptr.clone(),
        ty_c_trie_ptr.clone(),
      ],
      result: ty_opt_ct.clone(),
      registers: 8,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: verify_wit_idx,
          args: vec![0, 1, 2],
          dest: vec![4, 5],
        },
        Instruction::Store {
          r#type: ty_pair_ct.clone(),
          value: vec![1, 2],
          dest: 6,
        },
        Instruction::Literal { dest: 7, value: 1 },
        Instruction::Ret { value: vec![7, 6] },
      ],
    });

    // Self-recursive `preloadBlockRefsStore(s, env, list) -> LoadedEnv`
    prog.functions.push(Function {
      name: "Prog::pv_preload_blk".into(),
      params: vec![
        ty_store_ptr.clone(),
        ty_loaded_env_ptr.clone(),
        ty_dw_list_ptr.clone(),
      ],
      result: ty_loaded_env_ptr.clone(),
      registers: 5,
      code: vec![
        Instruction::Literal { dest: 3, value: 0 },
        Instruction::Branch { tests: vec![(3, 1)], otherwise: 3 },
        Instruction::Call {
          function: preload_blk_idx,
          args: vec![0, 1, 2],
          dest: vec![4],
        },
        Instruction::Ret { value: vec![1] },
      ],
    });

    // Marker function referencing `ixvm.params.count` hint so `uses_params` is true
    // (never invoked at runtime, avoiding needing hint data).
    prog.functions.push(Function {
      name: "Prog::pv_params_marker".into(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 2,
      code: vec![
        Instruction::Hint {
          channel: "ixvm.params.count".into(),
          r#type: Type::Field,
          key_type: Type::Field,
          key: vec![0],
          dest: vec![1],
        },
        Instruction::Ret { value: vec![1] },
      ],
    });
    let _ = params_marker_idx;

    // Append collector calls into entry fn 6 (`IxVM::verify_claim`) right before Ret.
    let entry_fn = &mut prog.functions[6];
    let ret_instr = entry_fn.code.pop().unwrap();
    let mut next_reg = entry_fn.registers;
    let alloc = |n: &mut usize| {
      let r = *n;
      *n += 1;
      r
    };
    let emit_dw = |code: &mut Vec<Instruction>,
                   next_reg: &mut usize,
                   raw: [u8; 32]|
     -> usize {
      let mut word_regs = Vec::with_capacity(8);
      for chunk in raw.as_chunks::<4>().0 {
        let w = u32::from_le_bytes(*chunk);
        let r = alloc(next_reg);
        code.push(Instruction::Literal { dest: r, value: u64::from(w) });
        word_regs.push(r);
      }
      let p = alloc(next_reg);
      code.push(Instruction::Store {
        r#type: ty_dw.clone(),
        value: word_regs,
        dest: p,
      });
      p
    };
    let z = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Literal { dest: z, value: 0 });
    // Empty BlobTrie (width 5: tag + 4 ptrs) and Empty ANTrie (width 5)
    let r_bt_empty = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_blob_trie.clone(),
      value: vec![z, z, z, z, z],
      dest: r_bt_empty,
    });
    let r_an_empty = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_an_trie.clone(),
      value: vec![z, z, z, z, z],
      dest: r_an_empty,
    });
    let r_store = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_store.clone(),
      value: vec![
        z, r_bt_empty, r_bt_empty, r_bt_empty, r_bt_empty, r_bt_empty,
        r_an_empty,
      ],
      dest: r_store,
    });
    let r_dw_preload_ind =
      emit_dw(&mut entry_fn.code, &mut next_reg, addr_preload_ind);
    let r_dw_ev_parent =
      emit_dw(&mut entry_fn.code, &mut next_reg, addr_ev_parent);
    let r_dw_wit_leaf =
      emit_dw(&mut entry_fn.code, &mut next_reg, addr_wit_leaf);
    let r_dw_wit_bucket =
      emit_dw(&mut entry_fn.code, &mut next_reg, addr_wit_bucket);
    let r_dw_preload_blk =
      emit_dw(&mut entry_fn.code, &mut next_reg, addr_preload_blk);

    let r_lc_dummy = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_lc.clone(),
      value: vec![r_dw_preload_ind, z, z, z],
      dest: r_lc_dummy,
    });
    // ConstTrie tags: Bucket=0, Branch=1, Empty=2, Leaf=3 (width 5)
    let r_tag_branch = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Literal { dest: r_tag_branch, value: 1 });
    let r_tag_empty = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Literal { dest: r_tag_empty, value: 2 });
    let r_tag_leaf = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Literal { dest: r_tag_leaf, value: 3 });

    let r_ct_empty = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![r_tag_empty, z, z, z, z],
      dest: r_ct_empty,
    });
    let r_ct_leaf1 = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![r_tag_leaf, r_dw_preload_ind, r_lc_dummy, z, z],
      dest: r_ct_leaf1,
    });
    let r_ct_leaf2 = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![r_tag_leaf, r_dw_ev_parent, r_lc_dummy, z, z],
      dest: r_ct_leaf2,
    });
    let r_ct_owned_branch = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![r_tag_branch, r_ct_leaf1, r_ct_empty, r_ct_leaf2, r_ct_empty],
      dest: r_ct_owned_branch,
    });
    // ConstBucket (width 4: tag, dw_ptr, lc_ptr, rest_ptr; Nil=0, Cons=1)
    let r_cb_nil = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_bucket.clone(),
      value: vec![z, z, z, z],
      dest: r_cb_nil,
    });
    let r_cb_cons = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_bucket.clone(),
      value: vec![r_tag_branch, r_dw_wit_bucket, r_lc_dummy, r_cb_nil],
      dest: r_cb_cons,
    });
    let r_ct_wit_bucket = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![z, r_cb_cons, z, z, z],
      dest: r_ct_wit_bucket,
    });
    let r_ct_wit_leaf = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![r_tag_leaf, r_dw_wit_leaf, r_lc_dummy, z, z],
      dest: r_ct_wit_leaf,
    });
    let r_ct_wit_branch = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_c_trie.clone(),
      value: vec![
        r_tag_branch,
        r_ct_wit_leaf,
        r_ct_wit_bucket,
        r_ct_empty,
        r_ct_empty,
      ],
      dest: r_ct_wit_branch,
    });
    // DWList (width 3: tag, head, tail; Nil=0, Cons=1)
    let r_dwl_nil = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_dw_list.clone(),
      value: vec![z, z, z],
      dest: r_dwl_nil,
    });
    let r_dwl_cons = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_dw_list.clone(),
      value: vec![r_tag_branch, r_dw_preload_blk, r_dwl_nil],
      dest: r_dwl_cons,
    });
    let r_loaded_env = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Store {
      r#type: ty_loaded_env.clone(),
      value: vec![
        r_ct_owned_branch,
        r_bt_empty,
        r_an_empty,
        r_an_empty,
        r_an_empty,
        r_dwl_nil,
        z,
      ],
      dest: r_loaded_env,
    });

    let r_o0 = alloc(&mut next_reg);
    let r_o1 = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Call {
      function: collect_owned_idx,
      args: vec![r_store, r_an_empty, r_loaded_env],
      dest: vec![r_o0, r_o1],
    });
    let r_w0 = alloc(&mut next_reg);
    let r_w1 = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Call {
      function: verify_wit_idx,
      args: vec![r_store, r_an_empty, r_ct_wit_branch],
      dest: vec![r_w0, r_w1],
    });
    let r_p0 = alloc(&mut next_reg);
    entry_fn.code.push(Instruction::Call {
      function: preload_blk_idx,
      args: vec![r_store, r_loaded_env, r_dwl_cons],
      dest: vec![r_p0],
    });
    entry_fn.code.push(ret_instr);
    entry_fn.registers = next_reg;

    let checked = prog.check_field::<Val>().unwrap();
    let locator = FinalTrieLocator::locate(&checked)
      .expect("locator must find KeyTrie and PureVerify Store handles");
    assert_eq!(locator.handle_count(), 1);
    assert_eq!(
      locator.pure_verify_store_handle_count(),
      3,
      "must locate all 3 self-recursive PureVerify Store collector handles"
    );

    let eager_rec = checked.execute("IxVM::verify_claim", vec![]).unwrap();
    let hints = checked
      .prepare_hint_channels(&[], &aiur::hints::HintChannels::new())
      .unwrap();
    let demand_rec = hints
      .execute_demand("IxVM::verify_claim", vec![], locator.demand_plan())
      .unwrap();

    let mut roles = RoleMaps::default();
    roles.addr_by_role.insert(Role::NatAdd, [0xAA; 32]);
    roles.role_by_addr.insert([0xAA; 32], Role::NatAdd);
    let env = ixon::Env::default();

    let eager_ext = locator.extract_needed_assumed(
      checked.field(),
      &env,
      &roles,
      &[],
      &eager_rec,
    );
    let demand_ext = locator.extract_needed_assumed_demand(
      checked.field(),
      &env,
      &roles,
      &[],
      &demand_rec,
    );
    verify_demand_parity(&demand_ext, &eager_ext)
      .expect("fast demand and eager extraction must match bit-identically");

    for (label, addr) in [
      ("IxCK used key", addr_used),
      ("preloadIndRefsStore ConstTrie leaf", addr_preload_ind),
      ("loadOneEvConstStore ConstTrie leaf", addr_ev_parent),
      ("verifyOneModelWitnessStore leaf", addr_wit_leaf),
      ("verifyOneModelWitnessStore bucket", addr_wit_bucket),
      ("preloadBlockRefsStore list head", addr_preload_blk),
    ] {
      assert!(
        eager_ext.needed.contains(&addr),
        "{label} must be extracted directly from Pass-1 PureVerify Store tables"
      );
    }
    assert!(
      !eager_ext.needed.contains(&addr_unused),
      "baseline-only un-demanded assumed constant must remain pruned"
    );
  }

  #[test]
  fn expand_params_filter_closes_model_witnesses_recursors_and_preserves_dprj_sibling_sparsity()
   {
    use ixon::{
      Axiom, Constant, ConstantInfo, Constructor, DefAsserts, DefKind,
      Definition, DefinitionProj, Expr, FieldModes, Inductive, InductiveProj,
      MutConst, Recursor, RecursorProj, RecursorRule, Univ, tag::TagN,
    };
    use std::sync::Arc;

    let mut env = ixon::Env::default();
    let mk_ax = |refs: Vec<Address>| {
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        refs,
        vec![Arc::new(Univ::Zero)],
      )
    };

    // 1. `.dPrj` sibling sparsity: keep `d1`, verify parent `dprj_blk` and its
    //    blob are retained while sibling `d2` stays absent (`Store.absent = true`).
    let dprj_blob = Address::hash(b"ch8-dprj-blob");
    let dprj_blk = Address::hash(b"ch8-dprj-blk");
    let d1 = Address::hash(b"ch8-dprj-0");
    let d2 = Address::hash(b"ch8-dprj-1");
    env.blobs.insert(dprj_blob.clone(), vec![7, 8, 9]);
    env.store_const(
      dprj_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![
          MutConst::Defn(Definition {
            kind: DefKind::Definition,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
            value: Arc::new(Expr::Rec(1, vec![])),
          }),
          MutConst::Defn(Definition {
            kind: DefKind::Definition,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
            value: Arc::new(Expr::Nat(0)),
          }),
        ]),
        vec![],
        vec![dprj_blob.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      d1.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 0, block: dprj_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      d2.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 1, block: dprj_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );

    // 2. Modeled inductive block with channel-7 payload witnesses:
    //    - `rec_blk` & `adv_rec`
    //    - `.basisRole(basis_ax)`
    //    - `.depPath(dep_target, [1, 1])` via `dep_mid`
    //    - `.containerRec(cont_rprj, [2])` pointing to external `ext_rec_blk`
    //      whose recursor references `cont_iprj` (of `cont_blk`)
    //    - `.memberProj(mem_proj, [2], 0, 0)`
    //    - external `.iPrj` ref (`ext_nested_iprj`) on the 1-inductive block
    let basis_ax = Address::hash(b"ch8-wit-basis");
    let dep_target = Address::hash(b"ch8-wit-dep-target");
    let dep_mid = Address::hash(b"ch8-wit-dep-mid");
    let cont_blk = Address::hash(b"ch8-wit-cont-blk");
    let cont_iprj = Address::hash(b"ch8-wit-cont-iprj");
    let ext_rec_blk = Address::hash(b"ch8-wit-ext-rec-blk");
    let cont_rprj = Address::hash(b"ch8-wit-cont-rprj");
    let mem_proj = Address::hash(b"ch8-wit-mem-proj");
    let ext_nested_blk = Address::hash(b"ch8-wit-ext-nested-blk");
    let ext_nested_iprj = Address::hash(b"ch8-wit-ext-nested-iprj");
    let model_blk = Address::hash(b"ch8-wit-model-blk");
    let rec_blk = Address::hash(b"ch8-wit-rec-blk");
    let adv_rec = Address::hash(b"ch8-wit-adv-rec");
    let unrelated = Address::hash(b"ch8-wit-unrelated");

    env.store_const(basis_ax.clone(), mk_ax(vec![]));
    env.store_const(dep_target.clone(), mk_ax(vec![]));
    env.store_const(dep_mid.clone(), mk_ax(vec![dep_target.clone()]));
    env.store_const(cont_blk.clone(), mk_ax(vec![]));
    env.store_const(
      cont_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: cont_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    let rec_typ = Arc::new(Expr::All(
      Arc::new(Expr::All(
        Arc::new(Expr::Ref(0, vec![])),
        Arc::new(Expr::Sort(0)),
      )),
      Arc::new(Expr::All(
        Arc::new(Expr::Ref(0, vec![])),
        Arc::new(Expr::App(Arc::new(Expr::Var(1)), Arc::new(Expr::Var(0)))),
      )),
    ));
    env.store_const(
      ext_rec_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Recr(Recursor {
          k: false,
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          motives: 1,
          minors: 0,
          typ: rec_typ.clone(),
          rules: vec![RecursorRule { fields: 0, rhs: Arc::new(Expr::Var(0)) }],
        })]),
        vec![],
        vec![cont_iprj.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      cont_rprj.clone(),
      Constant::with_tables(
        ConstantInfo::RPrj(RecursorProj { idx: 0, block: ext_rec_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(mem_proj.clone(), mk_ax(vec![]));
    env.store_const(ext_nested_blk.clone(), mk_ax(vec![]));
    env.store_const(
      ext_nested_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj {
          idx: 0,
          block: ext_nested_blk.clone(),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(rec_blk.clone(), mk_ax(vec![]));
    env.store_const(adv_rec.clone(), mk_ax(vec![]));
    env.store_const(unrelated.clone(), mk_ax(vec![]));
    env.store_const(
      model_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(0)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 0,
            field_modes: FieldModes::Inherited,
            typ: Arc::new(Expr::Rec(0, vec![])),
          }],
        })]),
        vec![],
        vec![dep_mid.clone(), cont_blk.clone(), ext_nested_iprj.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );

    // Encode valid channel-7 witness head matching `parseModelPayloadWitnessHead`.
    let mut payload = Vec::new();
    payload.extend_from_slice(rec_blk.as_bytes());
    TagN::put(0, 0, 1, &mut payload);
    payload.extend_from_slice(adv_rec.as_bytes());
    TagN::put(0, 0, 4, &mut payload);
    // Witness 0: basisRole(basis_ax)
    payload.extend_from_slice(basis_ax.as_bytes());
    payload.push(0);
    // Witness 1: depPath(dep_target, [1, 1]) -> model_blk -> refs[0]=dep_mid -> refs[0]=dep_target
    payload.extend_from_slice(dep_target.as_bytes());
    payload.push(1);
    TagN::put(0, 0, 2, &mut payload);
    TagN::put(0, 0, 1, &mut payload);
    TagN::put(0, 0, 1, &mut payload);
    // Witness 2: containerRec(cont_rprj, [2]) -> model_blk -> refs[1]=cont_blk
    payload.extend_from_slice(cont_rprj.as_bytes());
    payload.push(2);
    TagN::put(0, 0, 1, &mut payload);
    TagN::put(0, 0, 2, &mut payload);
    // Witness 3: memberProj(mem_proj, [2], idx=0, c1=0)
    payload.extend_from_slice(mem_proj.as_bytes());
    payload.push(3);
    TagN::put(0, 0, 1, &mut payload);
    TagN::put(0, 0, 2, &mut payload);
    TagN::put(0, 0, 0, &mut payload);
    TagN::put(0, 0, 0, &mut payload);

    let mut models = ixon::model_advice::ModelAdvice::default();
    models.payloads.insert(model_blk.clone(), payload);
    env.models = Arc::new(models);

    // 3. Standalone recursor keeps its major inductive `IPrj` + block.
    let solo_ind_blk = Address::hash(b"ch8-solo-ind-blk");
    let solo_ind_iprj = Address::hash(b"ch8-solo-ind-iprj");
    let solo_rec = Address::hash(b"ch8-solo-rec");
    env.store_const(solo_ind_blk.clone(), mk_ax(vec![]));
    env.store_const(
      solo_ind_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj {
          idx: 0,
          block: solo_ind_blk.clone(),
        }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      solo_rec.clone(),
      Constant::with_tables(
        ConstantInfo::Recr(Recursor {
          k: false,
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          motives: 1,
          minors: 0,
          typ: rec_typ,
          rules: vec![RecursorRule { fields: 0, rhs: Arc::new(Expr::Var(0)) }],
        }),
        vec![],
        vec![solo_ind_iprj.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );

    // 4. `loadOneEvConstStore` via `NatDiv` role evidence pointing to a `.dPrj`
    //    proof on a mutual block with a blob and an un-demanded sibling `.dPrj`.
    let nat_div = Address::hash(b"ch8-nat-div-role");
    let ev_blob = Address::hash(b"ch8-ev-dprj-blob");
    let ev_blk = Address::hash(b"ch8-ev-dprj-blk");
    let ev_dprj = Address::hash(b"ch8-ev-dprj-0");
    let ev_sibling_dprj = Address::hash(b"ch8-ev-dprj-1");
    env.store_const(nat_div.clone(), mk_ax(vec![]));
    env.blobs.insert(ev_blob.clone(), vec![42, 43]);
    env.store_const(
      ev_blk.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![
          MutConst::Defn(Definition {
            kind: DefKind::Theorem,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
            value: Arc::new(Expr::Nat(0)),
          }),
          MutConst::Defn(Definition {
            kind: DefKind::Theorem,
            safety: DefinitionSafety::Safe,
            asserts: DefAsserts::default(),
            lvls: 0,
            typ: Arc::new(Expr::Sort(0)),
            value: Arc::new(Expr::Sort(0)),
          }),
        ]),
        vec![],
        vec![ev_blob.clone()],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    env.store_const(
      ev_dprj.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 0, block: ev_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      ev_sibling_dprj.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 1, block: ev_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    let role_table = RoleTable {
      version: 0,
      bound: vec![(Role::NatDiv, nat_div.clone())],
      evidence: vec![(Role::NatDiv, vec![Evidence::Proof(ev_dprj.clone())])],
    };
    let role_bytes = role_table.to_bytes().unwrap();
    env.role_binding = Some(ixon::env::RoleBinding {
      address: Address::hash(&role_bytes),
      bytes: Arc::from(role_bytes),
    });

    let base: HashSet<[u8; 32]> = [
      *d1.as_bytes(),
      *model_blk.as_bytes(),
      *solo_rec.as_bytes(),
      *nat_div.as_bytes(),
    ]
    .into_iter()
    .collect();
    let (ec, eb) = expand_params_filter(&env, base);

    for (label, addr) in [
      ("kept dPrj", &d1),
      ("dPrj parent block", &dprj_blk),
      ("model recBlock", &rec_blk),
      ("model advice record", &adv_rec),
      ("basisRole witness", &basis_ax),
      ("depPath intermediate", &dep_mid),
      ("depPath target", &dep_target),
      ("containerRec iblock", &cont_blk),
      ("containerRec rPrj", &cont_rprj),
      ("containerRec external rec block", &ext_rec_blk),
      ("containerRec major IPrj", &cont_iprj),
      ("memberProj target", &mem_proj),
      ("modeled 1-inductive external IPrj", &ext_nested_iprj),
      ("standalone recursor major IPrj", &solo_ind_iprj),
      ("standalone recursor major block", &solo_ind_blk),
      ("NatDiv evidence dPrj", &ev_dprj),
      ("NatDiv evidence dPrj parent block", &ev_blk),
    ] {
      assert!(
        ec.contains(addr.as_bytes()),
        "{label} must be retained by expand_params_filter"
      );
    }
    assert!(
      eb.contains(dprj_blob.as_bytes()),
      "blob on dPrj parent block must be retained"
    );
    assert!(
      eb.contains(ev_blob.as_bytes()),
      "blob on NatDiv evidence dPrj parent block must be retained"
    );
    assert!(
      !ec.contains(d2.as_bytes()),
      "un-demanded sibling DPrj must stay absent (Store.absent = true)"
    );
    assert!(
      !ec.contains(ev_sibling_dprj.as_bytes()),
      "un-demanded sibling of NatDiv evidence DPrj must stay absent (Store.absent = true)"
    );
    assert!(
      !ec.contains(unrelated.as_bytes()),
      "unrelated constant must stay pruned"
    );

    // `pure_verify_static_scope` must also cover channel-7 witness targets
    // (even when `env.models.deps` is empty) and `NatDiv` evidence proofs.
    let roles = RoleMaps::extract(&env);
    let (sc, sb) = pure_verify_static_scope(
      &env,
      &roles,
      &[model_blk.clone(), nat_div.clone()],
    );
    for (label, addr) in [
      ("static scope basisRole witness", &basis_ax),
      ("static scope containerRec rPrj", &cont_rprj),
      ("static scope containerRec major IPrj", &cont_iprj),
      ("static scope NatDiv evidence dPrj", &ev_dprj),
      ("static scope NatDiv evidence parent block", &ev_blk),
    ] {
      assert!(sc.contains(addr.as_bytes()), "{label} must be in static scope");
    }
    assert!(sb.contains(ev_blob.as_bytes()));
    assert!(!sc.contains(ev_sibling_dprj.as_bytes()));
    assert!(!sc.contains(unrelated.as_bytes()));
  }

  #[test]
  fn pinned_ixvm_c_artifact_locates_all_pure_verify_store_handles() {
    use std::path::{Path, PathBuf};

    let require_pinned = matches!(
      std::env::var("IX_REQUIRE_PINNED_IXVM_C").ok().as_deref(),
      Some("1" | "true" | "TRUE")
    );
    let explicit = std::env::var("IX_IXVM_COMPILED_ARTIFACT")
      .ok()
      .filter(|s| !s.is_empty())
      .map(PathBuf::from);
    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
      .parent()
      .and_then(Path::parent)
      .expect("workspace root");

    let artifact_path = if let Some(path) = explicit {
      assert!(
        path.is_file(),
        "IX_IXVM_COMPILED_ARTIFACT points to missing file: {}",
        path.display()
      );
      path
    } else {
      let pin_path = workspace_root.join("tools/ixvm-c.pin.json");
      let pin_text = std::fs::read_to_string(&pin_path).unwrap_or_else(|e| {
        panic!("failed to read {}: {e}", pin_path.display())
      });
      let pin_json: serde_json::Value =
        serde_json::from_str(&pin_text).expect("valid tools/ixvm-c.pin.json");
      let pkg_blake3 = pin_json
        .get("package_blake3")
        .and_then(serde_json::Value::as_str)
        .expect("package_blake3 in tools/ixvm-c.pin.json");
      let staged = workspace_root
        .join(".lake/aiur")
        .join(format!("ixvm-c-{pkg_blake3}.ixa"));
      let fallback = workspace_root.join(".lake/aiur/ixvm-c.ixa");
      if staged.is_file() {
        staged
      } else if fallback.is_file() {
        fallback
      } else {
        assert!(
          !require_pinned,
          "IX_REQUIRE_PINNED_IXVM_C=1 but neither {} nor {} exists",
          staged.display(),
          fallback.display()
        );
        return;
      }
    };

    let program = crate::load_program(&artifact_path).unwrap_or_else(|e| {
      panic!("failed to load {}: {e}", artifact_path.display())
    });
    let locator = FinalTrieLocator::locate_verbose(program.checked())
      .unwrap_or_else(|e| {
        panic!(
          "FinalTrieLocator failed on pinned artifact {}: {e}",
          artifact_path.display()
        )
      });
    assert!(
      locator.handle_count() >= 1,
      "expected >=1 KeyTrie handle on {}",
      artifact_path.display()
    );
    assert_eq!(
      locator.pure_verify_store_handle_count(),
      3,
      "pinned compiled IxVM artifact {} must match all 3 PureVerify Store collector handles",
      artifact_path.display()
    );
  }

  #[test]
  fn nat_op_assumed_roles_closes_demanded_and_store_filters() {
    use ixon::constant::Axiom;
    use ixon::expr::Expr;

    // Build minimal dummy constants bound to every Nat op role 41..=55 plus
    // Nat/Bool/BoolTrue/BoolFalse.
    let mut env = ixon::Env::default();
    let roles_to_bind = [
      Role::Nat,
      Role::Bool,
      Role::BoolFalse,
      Role::BoolTrue,
      Role::NatPred,
      Role::NatAdd,
      Role::NatSub,
      Role::NatMul,
      Role::NatPow,
      Role::NatBeq,
      Role::NatBle,
      Role::NatDiv,
      Role::NatMod,
      Role::NatGcd,
      Role::NatLand,
      Role::NatLor,
      Role::NatXor,
      Role::NatShiftLeft,
      Role::NatShiftRight,
    ];
    let mut bound: Vec<(Role, Address)> = Vec::new();
    let mut addr_by_role: HashMap<Role, Address> = HashMap::new();
    for (i, &role) in roles_to_bind.iter().enumerate() {
      let c = Constant {
        info: ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: i as u64,
          typ: Expr::sort(0),
        }),
        sharing: Vec::new(),
        refs: Vec::new(),
        univs: Vec::new(),
        binders: Vec::new(),
      };
      let addr = Address::hash(&[0xB0, role.index()]);
      env.consts.insert(addr.clone(), LazyConstant::from_constant(c));
      bound.push((role, addr.clone()));
      addr_by_role.insert(role, addr);
    }
    let role_table = RoleTable { version: 0, bound, evidence: Vec::new() };
    let role_bytes = role_table.to_bytes().unwrap();
    env.role_binding = Some(ixon::env::RoleBinding {
      address: Address::hash(&role_bytes),
      bytes: std::sync::Arc::from(role_bytes),
    });
    let roles = RoleMaps::extract(&env);

    // Every role 41..=55 must have non-empty nat_op_assumed_roles including Nat.
    for idx in 41u8..=55u8 {
      let r = Role::from_index(idx).unwrap();
      let deps = nat_op_assumed_roles(r);
      assert!(deps.contains(&Role::Nat), "role {r:?} must depend on Role::Nat");
    }

    // Demanding assumed Role::NatSub must transitively pull Role::NatPred and Role::Nat
    // into `close_compiled_demanded`, `expand_params_filter`, and `pure_verify_static_scope`.
    let nat_sub = addr_by_role[&Role::NatSub].clone();
    let nat_pred = addr_by_role[&Role::NatPred].clone();
    let nat_ty = addr_by_role[&Role::Nat].clone();
    let demanded: HashSet<[u8; 32]> =
      [*nat_sub.as_bytes()].into_iter().collect();
    let closed = close_compiled_demanded(&env, &roles, &[], &demanded);
    assert!(closed.contains(nat_pred.as_bytes()));
    assert!(closed.contains(nat_ty.as_bytes()));

    let (ec, _) = expand_params_filter(&env, demanded.clone());
    assert!(ec.contains(nat_pred.as_bytes()));
    assert!(ec.contains(nat_ty.as_bytes()));

    let (sc, _) = pure_verify_static_scope(&env, &roles, &[nat_sub]);
    assert!(sc.contains(nat_pred.as_bytes()));
    assert!(sc.contains(nat_ty.as_bytes()));

    // Demanding assumed Role::NatBle must pull Bool, BoolTrue, BoolFalse, Nat.
    let nat_ble = addr_by_role[&Role::NatBle].clone();
    let ble_dem: HashSet<[u8; 32]> =
      [*nat_ble.as_bytes()].into_iter().collect();
    let ble_closed = close_compiled_demanded(&env, &roles, &[], &ble_dem);
    for req in [Role::Nat, Role::Bool, Role::BoolTrue, Role::BoolFalse] {
      assert!(ble_closed.contains(addr_by_role[&req].as_bytes()));
    }
  }

  #[test]
  fn params_fixpoint_closes_overlay_deps_of_promoted_muts_container_refs() {
    use ixon::{
      Axiom, Constant, ConstantInfo, Constructor, DefAsserts, DefKind,
      Definition, Expr, FieldModes, Inductive, InductiveProj, MutConst, Univ,
    };
    use std::sync::Arc;

    // Reproduces the Wave 18 Finding 39 completeness edge case:
    // - `demanded` includes an assumed 1-inductive `.muts` block `ind_blk`.
    // - `ind_blk.refs` references an assumed `Defn` `alias_def` that was NOT
    //   demanded on `FinalTrie` and NOT in `overlay_queried`.
    // - `expand_params_filter` promotes `alias_def` into Channel 2 (so
    //   `preloadBlockRefsStore` succeeds), flipping `Store.absent` to `false`
    //   and causing `ClaimVerify` to install `alias_def` during Phase 1.
    // - Installing `alias_def` queries `prod_iprj` (`∈ overlay_queried`) on
    //   `acc.trie`, while `unqueried_ax` (`∉ overlay_queried`) is untouched.
    let env = ixon::Env::default();
    let unqueried_ax = Address::hash(b"f39-unqueried-ax");
    let prod_blk = Address::hash(b"f39-prod-blk");
    let prod_iprj = Address::hash(b"f39-prod-iprj");
    let alias_def = Address::hash(b"f39-alias-def");
    let ind_blk = Address::hash(b"f39-ind-blk");
    let ind_iprj = Address::hash(b"f39-ind-iprj");

    env.store_const(
      unqueried_ax.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        vec![],
        vec![],
        vec![Arc::new(Univ::Zero)],
      ),
    );
    let mk_one_ctor_indc = |refs: Vec<Address>| {
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Indc(Inductive {
          is_unsafe: false,
          lvls: 0,
          params: 0,
          indices: 0,
          typ: Arc::new(Expr::Sort(1)),
          ctors: vec![Constructor {
            is_unsafe: false,
            lvls: 0,
            cidx: 0,
            params: 0,
            fields: 0,
            field_modes: FieldModes::Inherited,
            typ: Arc::new(Expr::Rec(0, vec![])),
          }],
        })]),
        vec![],
        refs,
        vec![Arc::new(Univ::Zero), Arc::new(Univ::Succ(Arc::new(Univ::Zero)))],
      )
    };
    env.store_const(prod_blk.clone(), mk_one_ctor_indc(vec![]));
    env.store_const(
      prod_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: prod_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );
    env.store_const(
      alias_def.clone(),
      Constant::with_tables(
        ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Arc::new(Expr::Sort(1)),
          value: Arc::new(Expr::App(
            Arc::new(Expr::Ref(0, vec![])),
            Arc::new(Expr::Ref(1, vec![])),
          )),
        }),
        vec![],
        vec![prod_iprj.clone(), unqueried_ax.clone()],
        vec![Arc::new(Univ::Zero), Arc::new(Univ::Succ(Arc::new(Univ::Zero)))],
      ),
    );
    env.store_const(ind_blk.clone(), mk_one_ctor_indc(vec![alias_def.clone()]));
    env.store_const(
      ind_iprj.clone(),
      Constant::with_tables(
        ConstantInfo::IPrj(InductiveProj { idx: 0, block: ind_blk.clone() }),
        vec![],
        vec![],
        vec![],
      ),
    );

    let demanded = HashSet::from([*ind_iprj.as_bytes()]);
    let installed: HashSet<[u8; 32]> = [
      *ind_iprj.as_bytes(),
      *alias_def.as_bytes(),
      *prod_iprj.as_bytes(),
      *unqueried_ax.as_bytes(),
    ]
    .into_iter()
    .collect();
    let overlay_queried: FxHashSet<[u8; 32]> =
      [*prod_iprj.as_bytes()].into_iter().collect();

    let needed = close_compiled_demanded_for_params(
      &env,
      &RoleMaps::default(),
      &[],
      &demanded,
      |raw| installed.contains(raw),
      &overlay_queried,
    );
    for (label, addr) in [
      ("ind_iprj", &ind_iprj),
      ("ind_blk", &ind_blk),
      ("promoted alias_def", &alias_def),
      ("overlay-queried prod_iprj", &prod_iprj),
      ("prod_blk", &prod_blk),
    ] {
      assert!(
        needed.contains(addr.as_bytes()),
        "{label} must be retained by params/overlay fixpoint"
      );
    }
    assert!(
      !needed.contains(unqueried_ax.as_bytes()),
      "unqueried ref on promoted alias_def must stay pruned"
    );
  }
}
