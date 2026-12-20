//! Shard `CheckEnv` claim convention — the single source of truth shared
//! by every builder (Lean `IxVM.ClaimHarness.shardCheckEnvClaim`,
//! [`crate::witness`], `aggregate_controller::prepare`). Any change here
//! changes claim digests; keep the Lean mirror in lockstep.
//!
//! Semantics (mirrors the Aiur kernel's `env_walk`):
//!
//! - **Walk edge relation**: the `refs` entries some Expr uses AS A
//!   CONSTANT (`Ref(i, ..)` or `Prj(i, ..)`), plus — for a projection
//!   wrapper (IPrj/CPrj/RPrj/DPrj) — its `block` pointer. `Str`/`Nat`
//!   entries index blob payloads and entries no Expr names are never
//!   walked, so neither is an edge; admitting them would put phantom
//!   members in the frontier the kernel never visits.
//!   NOT `Env::closure_edges`: that also derives Muts member-projection
//!   addresses, which the claim walk does not traverse (a Muts block's
//!   members are checked in place; recursion leaves the block only
//!   through its `refs`).
//! - **Walk**: start from every owned constant; skip addrs absent from
//!   `env.consts` (blob payloads); stop at any asm member (assumed
//!   well-typed by its owning shard — not checked, not recursed).
//! - **Strict membership**: a walk-reachable constant in neither
//!   `owned` nor `asm` means the owned tree does not cover its own
//!   closure (bad frontier) — hard error, never silently absorbed.
//! - **Thin frontier**: the asm set is the DIRECT out-of-owned walk
//!   edges of the owned constants, including implicit role prerequisites.
//!   The walk can only exit the shard
//!   through one of these, so anything below the first layer is dead
//!   weight in the asm tree. Sub-frontier constants are covered
//!   transitively by the frontier members' own shard claims.
//! - **Byte scope ≠ check scope**: delta unfolding in the kernel reads
//!   through the frontier (a frontier Defn's body may reference
//!   sub-frontier constants at any depth), so a WITNESS must ship the
//!   full dependency closure of `owned` — see `Env::bfs_closure` — even
//!   though only the strict-membership set gets checked.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::constant::{
  Constant, ConstantInfo, DefKind, Definition, Inductive, MutConst, Recursor,
};
use crate::env::Env;
use crate::expr::Expr;
use crate::merkle::merkle_root_canonical;
use crate::proof::{Claim, ClaimContext};
use crate::role_table::{Role, RoleTable};
use ix_common::address::Address;
use ix_common::env::DefinitionSafety;

/// Implicit roles required by `IxVM-C` (`ClaimVerify.litImplicitRoles`) when
/// an owned constant contains a `Nat` or `Str` literal.
const NAT_IMPLICIT_ROLES: [Role; 1] = [Role::Nat];
const STR_IMPLICIT_ROLES: [Role; 8] = [
  Role::Nat,
  Role::String,
  Role::StringOfList,
  Role::List,
  Role::ListNil,
  Role::ListCons,
  Role::Char,
  Role::CharOfNat,
];

/// Scan an `Expr` for `Nat` and `Str` literal nodes, mirroring
/// `ClaimVerify.usedRefIdxsOfWConst`. `Share` is not followed because every
/// shared subexpression is scanned directly in `Constant.sharing`.
fn expr_has_lits(e: &Expr, has_nat: &mut bool, has_str: &mut bool) {
  if *has_nat && *has_str {
    return;
  }
  match e {
    Expr::Nat(_) => *has_nat = true,
    Expr::Str(_) => *has_str = true,
    Expr::Prj(_, _, inner) => expr_has_lits(inner, has_nat, has_str),
    Expr::App(a, b) | Expr::Lam(a, b) | Expr::All(a, b) => {
      expr_has_lits(a, has_nat, has_str);
      expr_has_lits(b, has_nat, has_str);
    },
    Expr::Let(_, _, t, v, b) => {
      expr_has_lits(t, has_nat, has_str);
      expr_has_lits(v, has_nat, has_str);
      expr_has_lits(b, has_nat, has_str);
    },
    _ => {},
  }
}

/// Whether `c` contains any `Nat` or `Str` literal node across its `sharing`
/// table and `ConstantInfo` expressions, mirroring `ClaimVerify.usedRefIdxsOfWConst`.
pub fn const_has_lits(c: &Constant) -> (bool, bool) {
  let mut has_nat = false;
  let mut has_str = false;
  for e in &c.sharing {
    expr_has_lits(e, &mut has_nat, &mut has_str);
    if has_nat && has_str {
      return (true, true);
    }
  }
  let defn = |d: &Definition, hn: &mut bool, hs: &mut bool| {
    expr_has_lits(&d.typ, hn, hs);
    expr_has_lits(&d.value, hn, hs);
  };
  let recr = |r: &Recursor, hn: &mut bool, hs: &mut bool| {
    expr_has_lits(&r.typ, hn, hs);
    for rule in &r.rules {
      expr_has_lits(&rule.rhs, hn, hs);
    }
  };
  let indc = |i: &Inductive, hn: &mut bool, hs: &mut bool| {
    expr_has_lits(&i.typ, hn, hs);
    for ctor in &i.ctors {
      expr_has_lits(&ctor.typ, hn, hs);
    }
  };
  match &c.info {
    ConstantInfo::Defn(d) => defn(d, &mut has_nat, &mut has_str),
    ConstantInfo::Recr(r) => recr(r, &mut has_nat, &mut has_str),
    ConstantInfo::Axio(a) => expr_has_lits(&a.typ, &mut has_nat, &mut has_str),
    ConstantInfo::Quot(q) => expr_has_lits(&q.typ, &mut has_nat, &mut has_str),
    ConstantInfo::Muts(members) => {
      for m in members {
        match m {
          MutConst::Defn(d) => defn(d, &mut has_nat, &mut has_str),
          MutConst::Indc(i) => indc(i, &mut has_nat, &mut has_str),
          MutConst::Recr(r) => recr(r, &mut has_nat, &mut has_str),
        }
        if has_nat && has_str {
          break;
        }
      }
    },
    _ => {},
  }
  (has_nat, has_str)
}

/// Implicit prerequisite roles for a constant bound to `role`, mirroring
/// `IxCCAiur.IxVM.ClaimVerify.roleImplicitRoles`.
pub fn role_implicit_roles(role: Role) -> &'static [Role] {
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

/// Precomputed implicit role targets for an environment, together with
/// the closure of each literal support definition under explicit and
/// implicit edges. A literal in that closure must not add a back-edge.
///
/// Mirrors `IxVM.ClaimHarness.LitRoleIndex` (`Ix/IxVM/ClaimSeeds.lean`).
#[derive(Clone, Debug, Default)]
pub struct LitRoleIndex {
  role_edges: FxHashMap<Address, Vec<Address>>,
  nat_roles: Vec<Address>,
  str_roles: Vec<Address>,
  blocked_by_role: FxHashMap<Address, FxHashSet<Address>>,
}

impl LitRoleIndex {
  /// Cached [`LitRoleIndex`] of `env`, rebuilt when `env`'s constant table or
  /// role binding changes.
  pub fn of(env: &Env) -> std::sync::Arc<Self> {
    use crate::env::{LitRoleEntry, same_role_binding};
    let consts_len = env.consts.len();
    let consts_rev = env.consts_rev();
    let mut slot = env
      .lit_roles_cache
      .0
      .lock()
      .unwrap_or_else(|poison| poison.into_inner());
    if let Some(entry) = slot.as_ref()
      && entry.consts_len == consts_len
      && entry.consts_rev == consts_rev
      && same_role_binding(&entry.binding, &env.role_binding)
    {
      return entry.index.clone();
    }
    let index = std::sync::Arc::new(Self::build_of_env(env));
    *slot = Some(LitRoleEntry {
      consts_len,
      consts_rev,
      binding: env.role_binding.clone(),
      index: index.clone(),
    });
    index
  }

  /// Resolve prerequisites from the current table. Standalone records
  /// such as `Classical.choice` require the recursor of their argument
  /// family even if the record references only the type.
  pub fn of_env(env: &Env) -> Self {
    (*Self::of(env)).clone()
  }

  fn build_of_env(env: &Env) -> Self {
    let Some(binding) = &env.role_binding else {
      return Self::default();
    };
    let Ok(table) = RoleTable::from_bytes(&binding.bytes) else {
      return Self::default();
    };
    let resolve = |roles: &[Role]| -> Vec<Address> {
      let mut out = Vec::new();
      for &role in roles {
        if let Some((_, addr)) = table.bound.iter().find(|(r, _)| *r == role)
          && env.consts.contains_key(addr)
          && !out.contains(addr)
        {
          out.push(addr.clone());
        }
      }
      out
    };
    let nat_roles = resolve(&NAT_IMPLICIT_ROLES);
    let str_roles = resolve(&STR_IMPLICIT_ROLES);
    let mut role_edges = FxHashMap::default();
    for (role, addr) in &table.bound {
      let deps = resolve(role_implicit_roles(*role));
      if !deps.is_empty() {
        role_edges.insert(addr.clone(), deps);
      }
    }

    let mut distinct: Vec<Address> = Vec::new();
    for addr in nat_roles.iter().chain(str_roles.iter()) {
      if !distinct.contains(addr) {
        distinct.push(addr.clone());
      }
    }
    let mut blocked_by_role: FxHashMap<Address, FxHashSet<Address>> =
      FxHashMap::default();
    let mut tmp_edges = Vec::new();
    for role_addr in distinct {
      let mut seen: FxHashSet<Address> = FxHashSet::default();
      let mut stack: Vec<Address> = vec![role_addr.clone()];
      seen.insert(role_addr.clone());
      while let Some(curr) = stack.pop() {
        let Some(c) = env.get_const(&curr) else {
          continue;
        };
        tmp_edges.clear();
        Env::closure_edges(&curr, &c, &mut tmp_edges);
        if let Some(deps) = role_edges.get(&curr) {
          tmp_edges.extend(deps.iter().cloned());
        }
        let (has_nat, has_str) = const_has_lits(&c);
        if has_str {
          tmp_edges.extend(str_roles.iter().cloned());
        } else if has_nat {
          tmp_edges.extend(nat_roles.iter().cloned());
        }
        for next in tmp_edges.drain(..) {
          if seen.insert(next.clone()) {
            stack.push(next);
          }
        }
      }
      blocked_by_role.insert(role_addr, seen);
    }
    Self { role_edges, nat_roles, str_roles, blocked_by_role }
  }

  pub fn is_empty(&self) -> bool {
    self.nat_roles.is_empty()
      && self.str_roles.is_empty()
      && self.role_edges.is_empty()
  }

  /// Add direct role prerequisites to the same set of edges used by
  /// the partitioner and the claim builder. Literal edges additionally
  /// exclude cycles through their support definitions.
  pub fn append_implicit_edges(
    &self,
    addr: &Address,
    c: &Constant,
    edges: &mut Vec<Address>,
  ) {
    if let Some(deps) = self.role_edges.get(addr) {
      edges.extend(deps.iter().cloned());
    }
    self.append_lit_edges(addr, c, edges);
  }

  /// Append cycle-safe literal-implicit role targets for constant `(addr, c)`.
  pub fn append_lit_edges(
    &self,
    addr: &Address,
    c: &Constant,
    edges: &mut Vec<Address>,
  ) {
    if self.nat_roles.is_empty() && self.str_roles.is_empty() {
      return;
    }
    let (has_nat, has_str) = const_has_lits(c);
    let candidates: &[Address] = if has_str {
      &self.str_roles
    } else if has_nat {
      &self.nat_roles
    } else {
      return;
    };
    for role_addr in candidates {
      let blocked = self
        .blocked_by_role
        .get(role_addr)
        .is_some_and(|set| set.contains(addr));
      if !blocked {
        edges.push(role_addr.clone());
      }
    }
  }
}

/// Collect the `refs` indices this Expr uses as a CONSTANT: `Ref(i, _)`
/// and the type index of `Prj(i, _, _)`. `Str`/`Nat` index blob payloads
/// and `Rec` resolves through the block's members, so neither
/// contributes. `Share` is not followed — every shared subexpression is
/// itself an entry of `Constant.sharing`, which is walked separately, so
/// coverage is complete and the traversal stays linear.
///
/// Mirror of `const_idxs_expr` in `IxVM/IxVM/Source/KernelClaim.lean`.
fn const_idxs_expr(e: &Expr, out: &mut FxHashSet<u64>) {
  match e {
    Expr::Ref(i, _) => {
      out.insert(*i);
    },
    Expr::Prj(i, _, inner) => {
      out.insert(*i);
      const_idxs_expr(inner, out);
    },
    Expr::App(a, b) | Expr::Lam(a, b) | Expr::All(a, b) => {
      const_idxs_expr(a, out);
      const_idxs_expr(b, out);
    },
    Expr::Let(_, _, t, v, b) => {
      const_idxs_expr(t, out);
      const_idxs_expr(v, out);
      const_idxs_expr(b, out);
    },
    _ => {},
  }
}

/// The `refs` indices a constant uses as constants, over its `sharing`
/// table and every Expr its `ConstantInfo` carries.
///
/// Mirror of `const_idxs_of` in `IxVM/IxVM/Source/KernelClaim.lean`.
fn const_idxs_of(c: &Constant) -> FxHashSet<u64> {
  let mut out = FxHashSet::default();
  for e in &c.sharing {
    const_idxs_expr(e, &mut out);
  }
  let defn = |d: &Definition, out: &mut FxHashSet<u64>| {
    const_idxs_expr(&d.typ, out);
    const_idxs_expr(&d.value, out);
  };
  let recr = |r: &Recursor, out: &mut FxHashSet<u64>| {
    const_idxs_expr(&r.typ, out);
    for rule in &r.rules {
      const_idxs_expr(&rule.rhs, out);
    }
  };
  let indc = |i: &Inductive, out: &mut FxHashSet<u64>| {
    const_idxs_expr(&i.typ, out);
    for ctor in &i.ctors {
      const_idxs_expr(&ctor.typ, out);
    }
  };
  match &c.info {
    ConstantInfo::Defn(d) => defn(d, &mut out),
    ConstantInfo::Recr(r) => recr(r, &mut out),
    ConstantInfo::Axio(a) => const_idxs_expr(&a.typ, &mut out),
    ConstantInfo::Quot(q) => const_idxs_expr(&q.typ, &mut out),
    ConstantInfo::Muts(members) => {
      for m in members {
        match m {
          MutConst::Defn(d) => defn(d, &mut out),
          MutConst::Indc(i) => indc(i, &mut out),
          MutConst::Recr(r) => recr(r, &mut out),
        }
      }
    },
    // Projection wrappers carry no Exprs of their own.
    _ => {},
  }
  out
}

/// The claim walk's edge relation: the `refs` entries used as constants,
/// plus a projection's `block`.
///
/// Only positively-used indices are edges, matching the kernel's
/// `env_walk_refs` / `walk_refs_transitive`. Treating every `refs` entry
/// as an edge would over-approximate against a prover-authored constant —
/// a `refs` entry no Expr uses as a constant is never walked in-circuit,
/// so admitting it here would put a phantom member in the thin frontier
/// (and thus a phantom cross-shard assumption edge) that the kernel never
/// produces.
pub fn walk_edges(c: &Constant, edges: &mut Vec<Address>) {
  let used = const_idxs_of(c);
  for (i, a) in c.refs.iter().enumerate() {
    if used.contains(&(i as u64)) {
      edges.push(a.clone());
    }
  }
  match &c.info {
    ConstantInfo::IPrj(p) => edges.push(p.block.clone()),
    ConstantInfo::CPrj(p) => edges.push(p.block.clone()),
    ConstantInfo::RPrj(p) => edges.push(p.block.clone()),
    ConstantInfo::DPrj(p) => edges.push(p.block.clone()),
    _ => {},
  }
}

/// Claim walk edges of `(addr, c)` including role prerequisites
/// and cycle-safe literal dependencies.
///
/// `IxVM-C` (`PureVerify.collectOwnedSetEnvStoreFuel`) eagerly pulls the
/// implicit literal roles into the shard walk whenever an owned constant has a
/// `Nat` or `Str` literal. Including them in the thin frontier and block DAG
/// ensures those roles are assumed (and owned by an earlier shard) rather than
/// being pulled into `ownedSet` as projections into already-assumed inductive
/// blocks.
pub fn walk_edges_with_lits(
  addr: &Address,
  c: &Constant,
  lit_index: &LitRoleIndex,
  edges: &mut Vec<Address>,
) {
  walk_edges(c, edges);
  lit_index.append_implicit_edges(addr, c, edges);
}

/// Direct out-of-shard edges, including implicit roles, in canonical order.
/// A blob address cannot occur in the assumption tree because only addresses
/// present in `env.consts` qualify.
pub fn thin_frontier(env: &Env, owned: &[Address]) -> Vec<Address> {
  let owned_set: FxHashSet<&Address> = owned.iter().collect();
  let lit_index = LitRoleIndex::of(env);
  let mut frontier: FxHashSet<Address> = FxHashSet::default();
  let mut edges = Vec::new();
  for o in owned {
    let Some(c) = env.get_const(o) else {
      continue;
    };
    edges.clear();
    walk_edges_with_lits(o, &c, &lit_index, &mut edges);
    for e in edges.drain(..) {
      if !owned_set.contains(&e) && env.consts.get(&e).is_some() {
        frontier.insert(e);
      }
    }
  }
  let mut v: Vec<Address> = frontier.into_iter().collect();
  v.sort_unstable();
  v
}

/// Whether a record is outside Lean's logic (decision D20): an unsafe or
/// partial definition, an unsafe opaque, axiom or recursor, or a block holding
/// a member outside it (an unsafe inductive or constructor among them). A
/// theorem never is, and a partial opaque (the face of a `partial def`) is
/// not. A projection record never is by itself; its block is tested
/// ([`outside_logic_at`]).
///
/// Mirror of `Ixon.Constant.outsideLogic` (`Ix/Claim.lean`) and of the
/// circuit's `KernelClaim::record_unsafe`.
pub fn record_outside_logic(c: &Constant) -> bool {
  fn defn(d: &Definition) -> bool {
    match d.kind {
      DefKind::Definition => d.safety != DefinitionSafety::Safe,
      DefKind::Opaque => d.safety == DefinitionSafety::Unsafe,
      DefKind::Theorem => false,
    }
  }
  match &c.info {
    ConstantInfo::Defn(d) => defn(d),
    ConstantInfo::Recr(r) => r.is_unsafe,
    ConstantInfo::Axio(a) => a.is_unsafe,
    ConstantInfo::Muts(members) => members.iter().any(|m| match m {
      MutConst::Defn(d) => defn(d),
      MutConst::Indc(i) => i.is_unsafe || i.ctors.iter().any(|k| k.is_unsafe),
      MutConst::Recr(r) => r.is_unsafe,
    }),
    _ => false,
  }
}

/// Whether `addr`'s record, or the block it projects from, is outside Lean's
/// logic: a seed no typing claim may name (`KernelClaim::assert_claimable`
/// refuses it). An address without a record in `env` is not.
///
/// Mirror of `Ixon.Env.outsideLogicAt` (`Ix/Claim.lean`).
pub fn outside_logic_at(env: &Env, addr: &Address) -> bool {
  let Some(c) = env.get_const(addr) else {
    return false;
  };
  if record_outside_logic(&c) {
    return true;
  }
  let block = match &c.info {
    ConstantInfo::IPrj(p) => &p.block,
    ConstantInfo::CPrj(p) => &p.block,
    ConstantInfo::RPrj(p) => &p.block,
    ConstantInfo::DPrj(p) => &p.block,
    _ => return false,
  };
  env.get_const(block).is_some_and(|b| record_outside_logic(&b))
}

/// The constants of `env` that use an inert axiom: the axioms its role binding
/// binds to inert roles ([`crate::role_table::Role::is_inert`]: `sorryAx` and
/// Lean's compiler-trust axioms), Lean 4's native-evaluation auxiliary axioms
/// ([`ClaimContext::native_eval_axiom_addrs`]), and every constant whose walk
/// edges ([`walk_edges`]) reach one, transitively. IxVM refuses each as a claim
/// seed: an inert axiom itself (`KernelClaim::assert_claimable`), any other
/// because its walk meets a use (`KernelRoles::assert_ref_allowed`) or an
/// unbound compiler-trust axiom (`KernelCheck::check_const`). Empty when `env`
/// holds none of these axioms.
///
/// Mirror of `IxVM.ClaimHarness.inertUsers` (`Ix/IxVM/ClaimSeeds.lean`),
/// which reads the default table when `env` carries no binding.
pub fn inert_users(env: &Env) -> FxHashSet<Address> {
  let mut root_set: FxHashSet<Address> =
    ClaimContext::native_eval_axiom_addrs(env);
  if let Some(binding) = &env.role_binding
    && let Ok(table) = RoleTable::from_bytes(&binding.bytes)
  {
    for (r, a) in table.bound {
      if r.is_inert() && env.consts.get(&a).is_some() {
        root_set.insert(a);
      }
    }
  }
  let roots: Vec<Address> = root_set.into_iter().collect();
  if roots.is_empty() {
    return FxHashSet::default();
  }
  let mut users: FxHashMap<Address, Vec<Address>> = FxHashMap::default();
  for entry in &env.consts {
    let a = entry.key().clone();
    let Ok(c) = entry.value().get() else {
      continue;
    };
    let mut edges = Vec::new();
    walk_edges(&c, &mut edges);
    for e in edges {
      users.entry(e).or_default().push(a.clone());
    }
  }
  let mut seen: FxHashSet<Address> = roots.iter().cloned().collect();
  let mut stack = roots;
  while let Some(a) = stack.pop() {
    if let Some(us) = users.get(&a) {
      for u in us {
        if seen.insert(u.clone()) {
          stack.push(u.clone());
        }
      }
    }
  }
  seen
}

/// Build the shard `CheckEnv` claim under `ctx`: root over the (sorted) owned
/// set, assumptions over the thin frontier. Returns the claim plus the
/// frontier leaves (the caller ships the asm tree it commits to).
/// The owned constants outside Lean's logic ([`outside_logic_at`]) and those
/// that use an inert axiom (`inert`, which must be [`inert_users`] of `env`)
/// are left out, as the Lean builder (`IxVM.ClaimHarness.claimableOwned`)
/// leaves them: IxVM refuses them, and no constant left in references one, so
/// the rest stays walk-closed. `None` when no owned constant is left.
///
/// `inert` is a parameter because computing it walks every constant of `env`:
/// a caller building many shard claims computes it once per environment.
pub fn shard_check_env_claim(
  ctx: &ClaimContext,
  env: &Env,
  inert: &FxHashSet<Address>,
  owned: &[Address],
) -> Option<(Claim, Vec<Address>)> {
  let owned: Vec<Address> = owned
    .iter()
    .filter(|a| !outside_logic_at(env, a) && !inert.contains(*a))
    .cloned()
    .collect();
  let mut owned_sorted: Vec<Address> = owned.clone();
  owned_sorted.sort_unstable();
  let root = merkle_root_canonical(&owned_sorted)?;
  let frontier = thin_frontier(env, &owned);
  let assumptions = merkle_root_canonical(&frontier);
  Some((Claim::CheckEnv { ctx: ctx.clone(), root, assumptions }, frontier))
}

/// Owned constants of each shard, in one environment pass: `result[k]`
/// holds every constant whose check-schedule block (a projection's `block`,
/// otherwise the constant itself) is listed in `shards[k]`, sorted. Only
/// projection headers are parsed. A constant whose header or projection body
/// does not parse is an error rather than an unowned constant. Mirrors
/// `Ix.Shard.ownedConstsPer`.
pub fn owned_per_shard(
  env: &Env,
  shards: &[Vec<Address>],
) -> Result<Vec<Vec<Address>>, String> {
  let mut shard_of: FxHashMap<&Address, usize> = FxHashMap::default();
  for (k, blocks) in shards.iter().enumerate() {
    for block in blocks {
      shard_of.insert(block, k);
    }
  }
  let mut owned = vec![Vec::new(); shards.len()];
  for entry in env.consts.iter() {
    let block = check_block(entry.key(), entry.value())?;
    if let Some(&k) = shard_of.get(&block) {
      owned[k].push(entry.key().clone());
    }
  }
  for list in &mut owned {
    list.sort_unstable();
  }
  Ok(owned)
}

/// The check-schedule block of a constant: a projection's `block`,
/// otherwise the constant itself. Only projection headers are parsed; a
/// header or projection body that does not parse is an error.
pub fn check_block(
  addr: &Address,
  lazy: &crate::LazyConstant,
) -> Result<Address, String> {
  use crate::lazy::ConstVariantTag as Tag;
  let tag = lazy.peek_variant().map_err(|e| format!("{}: {e}", addr.hex()))?;
  Ok(match tag {
    Tag::IPrj | Tag::CPrj | Tag::RPrj | Tag::DPrj => {
      match lazy.get().map_err(|e| format!("{}: {e}", addr.hex()))?.info {
        ConstantInfo::IPrj(ref p) => p.block.clone(),
        ConstantInfo::CPrj(ref p) => p.block.clone(),
        ConstantInfo::RPrj(ref p) => p.block.clone(),
        ConstantInfo::DPrj(ref p) => p.block.clone(),
        _ => {
          return Err(format!("{}: projection header mismatch", addr.hex()));
        },
      }
    },
    _ => addr.clone(),
  })
}

/// Error from `walk_check_set`: a walk-reachable constant in neither
/// `owned` nor `asm` — the claim's owned tree does not cover its own
/// closure up to the given frontier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrictMembershipError {
  pub addr: Address,
}

/// The claim-exact CHECK set: exactly the constants a `CheckEnv { root
/// over owned, assumptions over asm }` claim requires well-typed in
/// THIS shard. Walk from every owned constant over `walk_edges`,
/// skipping blob addrs, stopping at asm members; every visited
/// constant must be owned (strict membership) or the walk errors.
///
/// Checker-agnostic: the Aiur kernel interleaves this walk with
/// checking (`env_walk`); a native checker can compute the set
/// first and then check each member. Both must agree on the SET — that
/// is the claim semantics.
pub fn walk_check_set(
  env: &Env,
  owned: &[Address],
  asm: &[Address],
) -> Result<Vec<Address>, StrictMembershipError> {
  let owned_set: FxHashSet<&Address> = owned.iter().collect();
  let asm_set: FxHashSet<&Address> = asm.iter().collect();
  let mut visited: FxHashSet<Address> = FxHashSet::default();
  let mut out: Vec<Address> = Vec::new();
  let mut stack: Vec<Address> = owned.to_vec();
  while let Some(addr) = stack.pop() {
    if visited.contains(&addr) {
      continue;
    }
    // Blob sentinel first: absent-from-consts addrs are payloads, not
    // constants — never checked, never consulted for membership.
    let Some(c) = env.get_const(&addr) else {
      visited.insert(addr);
      continue;
    };
    // Asm cutoff: assumed well-typed elsewhere; no check, no recursion.
    if asm_set.contains(&addr) {
      visited.insert(addr);
      continue;
    }
    if !owned_set.contains(&addr) {
      return Err(StrictMembershipError { addr });
    }
    visited.insert(addr.clone());
    out.push(addr);
    let mut edges = Vec::new();
    walk_edges(&c, &mut edges);
    for e in edges {
      if !visited.contains(&e) {
        stack.push(e);
      }
    }
  }
  out.sort_unstable();
  Ok(out)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
  use super::*;
  use crate::constant::{Axiom, Constant, ConstantInfo, DefinitionProj};
  use crate::expr::Expr;
  use std::sync::Arc;

  /// A constant whose type NAMES every one of its `refs` entries via a
  /// `Ref` node. The walk admits an index only when some Expr uses it as
  /// a constant, so a fixture whose Exprs ignore `refs` would produce no
  /// edges at all.
  fn const_with_refs(refs: Vec<Address>) -> Constant {
    let mut typ: Arc<Expr> = Arc::new(Expr::Sort(0));
    for i in 0..refs.len() {
      typ = Arc::new(Expr::App(typ, Arc::new(Expr::Ref(i as u64, Vec::new()))));
    }
    Constant::with_tables(
      ConstantInfo::Axio(Axiom { is_unsafe: false, lvls: 0, typ }),
      Vec::new(),
      refs,
      Vec::new(),
    )
  }

  /// `refs` carries every address, but only index 0 is named by a `Ref`.
  fn const_using_only_first(refs: Vec<Address>) -> Constant {
    Constant::with_tables(
      ConstantInfo::Axio(Axiom {
        is_unsafe: false,
        lvls: 0,
        typ: Arc::new(Expr::Ref(0, Vec::new())),
      }),
      Vec::new(),
      refs,
      Vec::new(),
    )
  }

  /// a -> b -> c, d isolated.
  fn chain_env() -> (Env, Address, Address, Address, Address) {
    let env = Env::new();
    let a = Address::hash(b"a");
    let b = Address::hash(b"b");
    let c = Address::hash(b"c");
    let d = Address::hash(b"d");
    env.store_const(a.clone(), const_with_refs(vec![b.clone()]));
    env.store_const(b.clone(), const_with_refs(vec![c.clone()]));
    env.store_const(c.clone(), const_with_refs(vec![]));
    env.store_const(d.clone(), const_with_refs(vec![]));
    (env, a, b, c, d)
  }

  #[test]
  fn thin_frontier_is_first_layer_only() {
    let (env, a, b, c, _) = chain_env();
    // owned = {a}: frontier is {b}, NOT {b, c}.
    let f = thin_frontier(&env, &[a]);
    assert_eq!(f, vec![b]);
    assert!(!f.contains(&c));
  }

  #[test]
  fn thin_frontier_excludes_owned_and_absent() {
    let (env, a, b, _, _) = chain_env();
    let blob = Address::hash(b"blob-not-in-env");
    env.store_const(a.clone(), const_with_refs(vec![b.clone(), blob.clone()]));
    let f = thin_frontier(&env, &[a.clone(), b.clone()]);
    // b is owned; blob is absent; a's only external const edge is c via b.
    assert!(!f.contains(&a));
    assert!(!f.contains(&b));
    assert!(!f.contains(&blob));
  }

  /// A `refs` entry that is a real constant but that no Expr uses as one
  /// is never walked in-circuit, so it must not appear in the frontier.
  /// Admitting it would commit the claim to a cross-shard assumption the
  /// kernel never makes — a phantom dependency edge, and a potential
  /// phantom cycle once assumptions are discharged.
  #[test]
  fn thin_frontier_excludes_unused_ref_entries() {
    let env = Env::new();
    let a = Address::hash(b"a");
    let used = Address::hash(b"used");
    let dead = Address::hash(b"dead");
    env.store_const(used.clone(), const_with_refs(vec![]));
    env.store_const(dead.clone(), const_with_refs(vec![]));
    env.store_const(
      a.clone(),
      const_using_only_first(vec![used.clone(), dead.clone()]),
    );

    let f = thin_frontier(&env, &[a]);
    assert!(f.contains(&used), "positively-used ref missing from frontier");
    assert!(
      !f.contains(&dead),
      "unused refs entry became a phantom frontier member"
    );
  }

  #[test]
  fn walk_check_set_stops_at_frontier() {
    let (env, a, b, c, _) = chain_env();
    // owned = {a}, asm = {b}: check exactly {a}; c never visited.
    let set = walk_check_set(&env, std::slice::from_ref(&a), &[b]).unwrap();
    assert_eq!(set, vec![a]);
    assert!(!set.contains(&c));
  }

  #[test]
  fn walk_check_set_strict_membership_errors() {
    let (env, a, b, _, _) = chain_env();
    // owned = {a}, asm = {} — b is reachable but in neither set.
    let err = walk_check_set(&env, &[a], &[]).unwrap_err();
    assert_eq!(err.addr, b);
  }

  #[test]
  fn walk_check_set_self_contained_checks_all() {
    let (env, a, b, c, _) = chain_env();
    let set =
      walk_check_set(&env, &[a.clone(), b.clone(), c.clone()], &[]).unwrap();
    let mut expected = vec![a, b, c];
    expected.sort_unstable();
    assert_eq!(set, expected);
  }

  #[test]
  fn claim_deterministic_and_thin() {
    let (env, a, b, _, _) = chain_env();
    let inert = inert_users(&env);
    let ctx = ClaimContext {
      spec: crate::proof::spec_digest(),
      binding: Address::hash(b"binding"),
      axioms: None,
      binding_assumed: false,
      literal_class: false,
    };
    let (claim1, f1) =
      shard_check_env_claim(&ctx, &env, &inert, std::slice::from_ref(&a))
        .unwrap();
    let (claim2, f2) = shard_check_env_claim(&ctx, &env, &inert, &[a]).unwrap();
    assert_eq!(claim1, claim2);
    assert_eq!(f1, f2);
    assert_eq!(f1, vec![b]);
  }

  /// A one-member partial definition block, the shape of Lean's
  /// `_unsafe_rec` companions, and a projection into it.
  fn partial_block(env: &Env) -> (Address, Address) {
    let block = Address::hash(b"partial-block");
    let member = Definition {
      kind: DefKind::Definition,
      safety: DefinitionSafety::Partial,
      asserts: Default::default(),
      lvls: 0,
      typ: Arc::new(Expr::Sort(0)),
      value: Arc::new(Expr::Sort(0)),
    };
    env.store_const(
      block.clone(),
      Constant::with_tables(
        ConstantInfo::Muts(vec![MutConst::Defn(member)]),
        Vec::new(),
        Vec::new(),
        Vec::new(),
      ),
    );
    let proj = Address::hash(b"partial-proj");
    env.store_const(
      proj.clone(),
      Constant::with_tables(
        ConstantInfo::DPrj(DefinitionProj { idx: 0, block: block.clone() }),
        Vec::new(),
        Vec::new(),
        Vec::new(),
      ),
    );
    (block, proj)
  }

  /// Decision D20: the owned constants outside Lean's logic (an unsafe axiom,
  /// a partial block and its projection) are left out of the owned tree, as
  /// the Lean builder leaves them; a set of only those has no claim.
  #[test]
  fn claim_leaves_out_constants_outside_logic() {
    let (env, a, b, _, _) = chain_env();
    let ax = Address::hash(b"unsafe-axiom");
    env.store_const(
      ax.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: true,
          lvls: 0,
          typ: Arc::new(Expr::Sort(0)),
        }),
        Vec::new(),
        Vec::new(),
        Vec::new(),
      ),
    );
    let (block, proj) = partial_block(&env);
    for outside in [&ax, &block, &proj] {
      assert!(outside_logic_at(&env, outside));
    }
    assert!(!outside_logic_at(&env, &a));
    assert!(!outside_logic_at(&env, &Address::hash(b"absent")));
    let inert = inert_users(&env);
    let ctx = ClaimContext {
      spec: crate::proof::spec_digest(),
      binding: Address::hash(b"binding"),
      axioms: None,
      binding_assumed: false,
      literal_class: false,
    };
    let (with_outside, f1) = shard_check_env_claim(
      &ctx,
      &env,
      &inert,
      &[a.clone(), ax.clone(), block.clone(), proj.clone()],
    )
    .unwrap();
    let (safe_only, f2) =
      shard_check_env_claim(&ctx, &env, &inert, std::slice::from_ref(&a))
        .unwrap();
    assert_eq!(with_outside, safe_only);
    assert_eq!(f1, f2);
    assert_eq!(f1, vec![b]);
    assert!(
      shard_check_env_claim(&ctx, &env, &inert, &[ax, block, proj]).is_none()
    );
  }

  /// The constants that use an inert axiom (the axiom the binding binds to
  /// `sorryAx`, and `u`, which references it) are left out of the owned tree;
  /// a set of only those has no claim.
  #[test]
  fn claim_leaves_out_inert_axiom_users() {
    use crate::env::RoleBinding;
    use crate::role_table::{Role, RoleTable};
    let (mut env, a, b, _, _) = chain_env();
    let ax = Address::hash(b"sorry-axiom");
    env.store_const(ax.clone(), const_with_refs(vec![]));
    let u = Address::hash(b"uses-sorry");
    env.store_const(u.clone(), const_with_refs(vec![ax.clone()]));
    let bytes = RoleTable {
      version: 5,
      bound: vec![(Role::SorryAx, ax.clone())],
      evidence: vec![],
    }
    .to_bytes()
    .unwrap();
    env.role_binding =
      Some(RoleBinding { address: Address::hash(&bytes), bytes: bytes.into() });
    let inert = inert_users(&env);
    assert!(inert.contains(&ax) && inert.contains(&u));
    assert!(!inert.contains(&a) && !inert.contains(&b));
    let ctx = ClaimContext {
      spec: crate::proof::spec_digest(),
      binding: Address::hash(b"binding"),
      axioms: None,
      binding_assumed: false,
      literal_class: false,
    };
    let (with_inert, f1) = shard_check_env_claim(
      &ctx,
      &env,
      &inert,
      &[a.clone(), ax.clone(), u.clone()],
    )
    .unwrap();
    let (without, f2) =
      shard_check_env_claim(&ctx, &env, &inert, std::slice::from_ref(&a))
        .unwrap();
    assert_eq!(with_inert, without);
    assert_eq!(f1, f2);
    assert!(shard_check_env_claim(&ctx, &env, &inert, &[ax, u]).is_none());
  }

  #[test]
  fn byte_scope_goes_below_frontier() {
    let (env, a, _, c, _) = chain_env();
    // Byte scope includes c even though the check walk (asm = {b})
    // never visits it.
    let cl = env.bfs_closure(&[a]);
    assert!(cl.contains(&c));
  }

  #[test]
  fn owned_per_shard_assigns_projections_to_their_block() {
    let (env, a, b, c, d) = chain_env();
    let block = Address::hash(b"block");
    let wrapper = crate::constant::defn_proj_address(0, &block);
    env.store_const(
      wrapper.clone(),
      crate::constant::defn_proj_constant(0, block.clone()),
    );
    let owned =
      owned_per_shard(&env, &[vec![a.clone(), block], vec![c.clone()]])
        .unwrap();
    let mut first = vec![a, wrapper];
    first.sort_unstable();
    assert_eq!(owned, vec![first, vec![c]]);
    assert!(!owned.iter().flatten().any(|x| *x == b || *x == d));
  }

  #[test]
  fn native_decide_auxiliary_axioms_classified_as_inert() {
    use crate::constant::{Axiom, Constant, ConstantInfo, DefKind, Definition};
    use crate::env::{Named, RoleBinding};
    use crate::expr::Expr;
    use crate::modes::DefAsserts;
    use crate::role_table::RoleTable;
    use crate::univ::Univ;
    use ix_common::env::{DefinitionSafety, Name};

    let mut env = Env::new();
    let table_bytes = RoleTable { version: 5, bound: vec![], evidence: vec![] }
      .to_bytes()
      .unwrap();
    env.role_binding = Some(RoleBinding {
      address: Address::hash(&table_bytes),
      bytes: table_bytes.into(),
    });

    let store = |env: &mut Env, c: Constant| -> Address {
      let mut bytes = Vec::new();
      c.put(&mut bytes);
      let addr = Address::hash(&bytes);
      env.store_const(addr.clone(), c);
      addr
    };

    let safe_def = store(
      &mut env,
      Constant {
        info: ConstantInfo::Defn(Definition {
          kind: DefKind::Definition,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Expr::sort(0),
          value: Expr::sort(0),
        }),
        sharing: vec![],
        refs: vec![],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );

    // Safe axiom for `t._native.native_decide.ax_1`
    let nd_ax = store(
      &mut env,
      Constant {
        info: ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Expr::sort(0),
        }),
        sharing: vec![],
        refs: vec![],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );
    let nd_name = Name::str(
      Name::str(
        Name::str(Name::str(Name::anon(), "t".into()), "_native".into()),
        "native_decide".into(),
      ),
      "ax_1".into(),
    );
    env.register_name(nd_name, Named::with_addr(nd_ax.clone()));
    let nd_user = store(
      &mut env,
      Constant {
        info: ConstantInfo::Defn(Definition {
          kind: DefKind::Theorem,
          safety: DefinitionSafety::Safe,
          asserts: DefAsserts::default(),
          lvls: 0,
          typ: Expr::sort(0),
          value: Expr::reference(0, vec![]),
        }),
        sharing: vec![],
        refs: vec![nd_ax.clone()],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );

    // Distinct custom user axiom `Custom.seed`
    let user_ax = store(
      &mut env,
      Constant {
        info: ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 1,
          typ: Expr::sort(0),
        }),
        sharing: vec![],
        refs: vec![],
        univs: vec![Univ::zero()],
        binders: vec![],
      },
    );
    let user_name =
      Name::str(Name::str(Name::anon(), "Custom".into()), "seed".into());
    env.register_name(user_name, Named::with_addr(user_ax.clone()));

    let inert = inert_users(&env);
    assert!(inert.contains(&nd_ax));
    assert!(inert.contains(&nd_user));
    assert!(!inert.contains(&user_ax));
    assert!(!inert.contains(&safe_def));

    let uax = ClaimContext::user_axioms(&env);
    assert_eq!(uax, vec![user_ax.clone()]);

    // If a custom user axiom shares the same alpha-invariant address as a
    // native_decide auxiliary axiom, it must NOT be hidden as compiler-trust.
    let shared_name =
      Name::str(Name::str(Name::anon(), "Custom".into()), "sameProp".into());
    env.register_name(shared_name, Named::with_addr(nd_ax.clone()));
    let inert_after = inert_users(&env);
    assert!(!inert_after.contains(&nd_ax));
    let uax_after = ClaimContext::user_axioms(&env);
    assert!(uax_after.contains(&nd_ax));
    assert!(uax_after.contains(&user_ax));
  }

  #[test]
  fn thin_frontier_includes_implicit_family_recursors() {
    use crate::env::RoleBinding;
    for (axiom, family, ctor, rec) in [
      (Role::Choice, Role::Nonempty, Role::NonemptyIntro, Role::NonemptyRec),
      (Role::Propext, Role::Iff, Role::IffIntro, Role::IffRec),
    ] {
      let mut env = Env::new();
      let family_addr = Address::hash(b"family");
      let ctor_addr = Address::hash(b"constructor");
      let rec_addr = Address::hash(b"recursor");
      let ax = Address::hash(b"axiom");
      let other = Address::hash(b"unrelated");
      for a in [&family_addr, &ctor_addr, &rec_addr, &other] {
        env.store_const(a.clone(), const_with_refs(vec![]));
      }
      env.store_const(ax.clone(), const_with_refs(vec![family_addr.clone()]));
      let mut bound = vec![
        (axiom, ax.clone()),
        (family, family_addr.clone()),
        (ctor, ctor_addr.clone()),
        (rec, rec_addr.clone()),
      ];
      bound.sort_by_key(|(r, _)| r.index());
      let bytes =
        RoleTable { version: 0, bound, evidence: vec![] }.to_bytes().unwrap();
      env.role_binding = Some(RoleBinding {
        address: Address::hash(&bytes),
        bytes: bytes.into(),
      });
      let profile = crate::shard::static_block_profile(&env);
      let block_id = |addr: &Address| {
        u32::try_from(
          profile.blocks().iter().position(|b| b.addr == *addr).unwrap(),
        )
        .unwrap()
      };
      let producers = profile.producers(block_id(&ax));
      assert!(producers.contains(&block_id(&rec_addr)));
      assert!(!producers.contains(&block_id(&other)));
      let mut expected =
        vec![family_addr.clone(), ctor_addr.clone(), rec_addr.clone()];
      expected.sort();
      assert_eq!(thin_frontier(&env, std::slice::from_ref(&ax)), expected);
      assert_eq!(
        thin_frontier(
          &env,
          &[ax.clone(), family_addr.clone(), ctor_addr.clone()]
        ),
        std::slice::from_ref(&rec_addr)
      );
      assert!(
        thin_frontier(&env, &[ax, family_addr, ctor_addr, rec_addr]).is_empty()
      );
      assert!(thin_frontier(&env, &[other]).is_empty());
    }
  }

  #[test]
  fn thin_frontier_includes_lit_implicit_roles_and_is_cycle_safe() {
    use crate::env::RoleBinding;
    use crate::role_table::RoleTable;

    let mut env = Env::new();
    let nat = Address::hash(b"lit-role-nat");
    let list = Address::hash(b"lit-role-list");
    let list_nil = Address::hash(b"lit-role-list-nil");
    let list_cons = Address::hash(b"lit-role-list-cons");
    let string = Address::hash(b"lit-role-string");
    let string_mk_dep = Address::hash(b"lit-role-string-mk-dep");
    let string_mk = Address::hash(b"lit-role-string-mk");
    let char_ty = Address::hash(b"lit-role-char");
    let char_of_nat = Address::hash(b"lit-role-char-of-nat");
    let str_blob = Address::hash(b"lit-str-blob");
    let nat_blob = Address::hash(b"lit-nat-blob");

    for a in
      [&nat, &list, &list_nil, &list_cons, &string, &char_ty, &char_of_nat]
    {
      env.store_const(a.clone(), const_with_refs(vec![]));
    }
    // `string_mk_dep` lies inside `string_mk`'s closure and carries a `Str`
    // literal: cycle-safety must prevent a back-edge `string_mk_dep -> string_mk`.
    env.store_const(
      string_mk_dep.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Str(0)),
        }),
        vec![],
        vec![str_blob.clone()],
        vec![],
      ),
    );
    env.store_const(
      string_mk.clone(),
      const_with_refs(vec![string_mk_dep.clone(), string.clone()]),
    );

    // Owned constant with a `Str` literal and NO explicit `Ref` to `String.mk`.
    let str_user = Address::hash(b"lit-str-user");
    env.store_const(
      str_user.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Str(0)),
        }),
        vec![],
        vec![str_blob.clone()],
        vec![],
      ),
    );
    // Owned constant with only a `Nat` literal (inside `sharing`).
    let nat_user = Address::hash(b"lit-nat-user");
    env.store_const(
      nat_user.clone(),
      Constant::with_tables(
        ConstantInfo::Axio(Axiom {
          is_unsafe: false,
          lvls: 0,
          typ: Arc::new(Expr::Share(0)),
        }),
        vec![Arc::new(Expr::Nat(0))],
        vec![nat_blob],
        vec![],
      ),
    );

    let mut bound = vec![
      (Role::Nat, nat.clone()),
      (Role::List, list.clone()),
      (Role::ListNil, list_nil.clone()),
      (Role::ListCons, list_cons.clone()),
      (Role::String, string.clone()),
      (Role::StringOfList, string_mk.clone()),
      (Role::Char, char_ty.clone()),
      (Role::CharOfNat, char_of_nat.clone()),
    ];
    bound.sort_by_key(|(r, _)| r.index());
    let table_bytes = RoleTable { version: 0, bound, evidence: vec![] }
      .to_bytes()
      .expect("encode role table");
    env.role_binding = Some(RoleBinding {
      address: Address::hash(&table_bytes),
      bytes: table_bytes.into(),
    });

    // `str_user` must pull all 8 string literal roles into thin_frontier.
    let f_str = thin_frontier(&env, std::slice::from_ref(&str_user));
    for expected in [
      &nat,
      &list,
      &list_nil,
      &list_cons,
      &string,
      &string_mk,
      &char_ty,
      &char_of_nat,
    ] {
      assert!(
        f_str.contains(expected),
        "Str literal user missing implicit role {} from thin_frontier",
        expected.hex()
      );
    }

    // `nat_user` must pull only `Nat`, not `String.mk`.
    let f_nat = thin_frontier(&env, std::slice::from_ref(&nat_user));
    assert_eq!(f_nat, vec![nat.clone()]);

    // Cycle-safety: `string_mk_dep` (inside `string_mk`'s closure) must NOT
    // emit a back-edge to `string_mk`, and `string_mk` must NOT self-edge.
    let lit_index = LitRoleIndex::of_env(&env);
    let mut dep_edges = Vec::new();
    let dep_c = env.get_const(&string_mk_dep).unwrap();
    walk_edges_with_lits(&string_mk_dep, &dep_c, &lit_index, &mut dep_edges);
    assert!(
      !dep_edges.contains(&string_mk),
      "constant inside String.mk closure must not get cyclic back-edge to String.mk"
    );
  }

  #[test]
  fn user_axioms_and_lit_role_caches_invalidate_on_env_mutations() {
    use crate::env::{Named, RoleBinding};
    use ix_common::env::Name;
    use std::sync::Arc;

    let mut env = Env::new();
    let nat = Address::hash(b"cache-nat");
    let ax1 = Address::hash(b"cache-ax1");
    env.store_const(nat.clone(), const_with_refs(vec![]));
    env.store_const(ax1.clone(), const_with_refs(vec![]));
    let bytes1 =
      RoleTable { version: 0, bound: vec![(Role::Nat, nat.clone())], evidence: vec![] }
        .to_bytes()
        .unwrap();
    env.role_binding = Some(RoleBinding {
      address: Address::hash(&bytes1),
      bytes: bytes1.into(),
    });

    let u1 = ClaimContext::user_axioms_cached(&env);
    let u2 = ClaimContext::user_axioms_cached(&env);
    assert!(Arc::ptr_eq(&u1, &u2));
    assert_eq!(*u1, vec![ax1.clone()]);

    let l1 = LitRoleIndex::of(&env);
    let l2 = LitRoleIndex::of(&env);
    assert!(Arc::ptr_eq(&l1, &l2));
    assert!(!l1.is_empty());

    // Clone starts with fresh empty caches.
    let env_clone = env.clone();
    assert!(!Arc::ptr_eq(&u1, &ClaimContext::user_axioms_cached(&env_clone)));
    assert!(!Arc::ptr_eq(&l1, &LitRoleIndex::of(&env_clone)));

    // Adding a native_decide name invalidates user_axioms without changing consts.
    let nd_name = Name::str(
      Name::str(
        Name::str(Name::str(Name::anon(), "t".into()), "_native".into()),
        "native_decide".into(),
      ),
      "ax_1".into(),
    );
    env.register_name(nd_name, Named::with_addr(ax1.clone()));
    let u3 = ClaimContext::user_axioms_cached(&env);
    assert!(!Arc::ptr_eq(&u1, &u3));
    assert!(u3.is_empty());

    // Changing role_binding invalidates both caches.
    env.role_binding = None;
    let l3 = LitRoleIndex::of(&env);
    assert!(!Arc::ptr_eq(&l1, &l3));
    assert!(l3.is_empty());
    let u4 = ClaimContext::user_axioms_cached(&env);
    assert!(!Arc::ptr_eq(&u3, &u4));
    assert!(u4.is_empty());
  }
}
