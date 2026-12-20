module
public import Ix.Claim
public import Ix.ClaimContext
public import IxCK.Kernel.Ixon.RoleTable
public import IxCK.Kernel.Ixon.Prelude

public section

/-!
# The seeds a typing claim may name

The references a record uses as constants (`constIdxsOf`), the claim walk's
edges (`walkEdges`), and the constants that use an inert axiom (`inertUsers`),
which no typing claim names. Kept apart from `Ix.IxVM.ClaimHarness`, which
imports this module, so that consumers of the seed lists (the aggregate audit)
need not import the harness.
-/
namespace IxVM.ClaimHarness

/-- Accumulate constant references, including the structure named by a projection.
Shared expressions have their own entry in the record's sharing table. -/
private partial def collectIdxs (out : Std.HashSet UInt64) : Ixon.Expr → Std.HashSet UInt64
  | .ref i _ => out.insert i
  | .prj i _ inner => collectIdxs (out.insert i) inner
  | .app a b | .lam a b | .all a b => collectIdxs (collectIdxs out a) b
  | .letE _ _ t v b => collectIdxs (collectIdxs (collectIdxs out t) v) b
  | _ => out

def constIdxsExpr (e : Ixon.Expr) : Std.HashSet UInt64 := collectIdxs {} e

/-- The constant references used by every root and sharing entry of a record. -/
def constIdxsOf (c : Ixon.Constant) : Std.HashSet UInt64 :=
  let out := c.sharing.foldl collectIdxs {}
  let ofDefn (acc : Std.HashSet UInt64) (d : Ixon.Definition) := collectIdxs (collectIdxs acc d.typ) d.value
  let ofRecr (acc : Std.HashSet UInt64) (r : Ixon.Recursor) :=
    r.rules.foldl (fun s rule => collectIdxs s rule.rhs) (collectIdxs acc r.typ)
  let ofIndc (acc : Std.HashSet UInt64) (i : Ixon.Inductive) :=
    i.ctors.foldl (fun s ctor => collectIdxs s ctor.typ) (collectIdxs acc i.typ)
  match c.info with
  | .defn d => ofDefn out d
  | .recr r => ofRecr out r
  | .axio a => collectIdxs out a.typ
  | .quot q => collectIdxs out q.typ
  | .muts members => members.foldl (fun acc m => match m with
      | .defn d => ofDefn acc d
      | .indc i => ofIndc acc i
      | .recr r => ofRecr acc r) out
  | _ => out

/-! ## Seeds that use an inert axiom

An inert axiom (`Ix.Kernel.Role.inert`: `sorryAx` and Lean's compiler-trust
axioms) installs nothing and may have no model, so no typing claim certifies
one: IxVM refuses a seed its binding binds to an inert role
(`KernelClaim::assert_claimable`), and refuses any constant whose walk meets a
use of one (`KernelRoles::assert_ref_allowed`). The claim builders therefore
leave out every constant that uses an inert axiom, the axioms themselves
included, as they leave out the constants outside Lean's logic. A constant
left in uses none, and so references none of those left out: an owned set
stays closed under the claim walk. -/

/-- The addresses `env`'s role binding binds to an inert role, under the default
    table when `env` carries no binding (as `withDefaultRoleBinding` binds it); none
    when the binding does not decode. -/
def inertRoleAddrs (env : Ixon.Env) : Std.HashSet Address :=
  let bytes := match env.roleBinding with
    | some b => some b.bytes
    | none => Ix.Kernel.Reader.defaultTableBytes.toOption
  match bytes.bind Ix.Kernel.RoleTable.ofBytes with
  | none => {}
  | some t => t.bound.foldl (fun s (r, a) => if r.inert then s.insert a else s) {}

/-- Content address of a synthesized projection wrapper. -/
def projWrapperAddr (info : Ixon.ConstantInfo) : Address :=
  Address.blake3 (Ixon.ser (⟨info, #[], #[], #[], #[]⟩ : Ixon.Constant))

/-- Exact closure edges `closureFromRoots` follows out of `(addr, c)`. -/
def closureEdgesOf (addr : Address) (c : Ixon.Constant) : Array Address := Id.run do
  let mut out := c.refs
  match c.info with
  | .iPrj p | .cPrj p => out := out.push p.block
  | .rPrj p | .dPrj p => out := out.push p.block
  | .muts members =>
    let mut i : UInt64 := 0
    for m in members do
      let info : Ixon.ConstantInfo := match m with
        | .defn _ => .dPrj ⟨i, addr⟩
        | .indc _ => .iPrj ⟨i, addr⟩
        | .recr _ => .rPrj ⟨i, addr⟩
      out := out.push (projWrapperAddr info)
      if let .indc ind := m then
        let mut cidx : UInt64 := 0
        for _ in ind.ctors do
          out := out.push (projWrapperAddr (.cPrj ⟨i, cidx, addr⟩))
          cidx := cidx + 1
      i := i + 1
  | _ => pure ()
  return out

/-- Implicit roles required by `IxVM-C` (`ClaimVerify.litImplicitRoles`) when
    an owned constant contains a `Nat` or `Str` literal. -/
private def natImplicitRoles : Array Ix.Kernel.Role := #[.nat]
private def strImplicitRoles : Array Ix.Kernel.Role :=
  #[.nat, .string, .stringOfList, .list, .listNil, .listCons, .char, .charOfNat]

/-- Scan an `Ixon.Expr` for `Nat` and `Str` literal nodes, mirroring
    `ClaimVerify.usedRefIdxsOfWConst` and `shard_claim::expr_has_lits`. -/
private partial def collectExprLits (acc : Bool × Bool) : Ixon.Expr → Bool × Bool
  | e =>
    if acc.1 && acc.2 then acc
    else match e with
      | .nat _ => (true, acc.2)
      | .str _ => (acc.1, true)
      | .prj _ _ inner => collectExprLits acc inner
      | .app a b | .lam a b | .all a b => collectExprLits (collectExprLits acc a) b
      | .letE _ _ t v b => collectExprLits (collectExprLits (collectExprLits acc t) v) b
      | _ => acc

/-- Whether `c` contains any `Nat` or `Str` literal across its `sharing` table
    and `ConstantInfo` expressions. Mirror of `shard_claim::const_has_lits`. -/
def constHasLits (c : Ixon.Constant) : Bool × Bool :=
  let acc := c.sharing.foldl collectExprLits (false, false)
  if acc.1 && acc.2 then acc
  else
    let ofDefn (s : Bool × Bool) (d : Ixon.Definition) :=
      collectExprLits (collectExprLits s d.typ) d.value
    let ofRecr (s : Bool × Bool) (r : Ixon.Recursor) :=
      r.rules.foldl (fun a rule => collectExprLits a rule.rhs) (collectExprLits s r.typ)
    let ofIndc (s : Bool × Bool) (i : Ixon.Inductive) :=
      i.ctors.foldl (fun a ctor => collectExprLits a ctor.typ) (collectExprLits s i.typ)
    match c.info with
    | .defn d => ofDefn acc d
    | .recr r => ofRecr acc r
    | .axio a => collectExprLits acc a.typ
    | .quot q => collectExprLits acc q.typ
    | .muts members => members.foldl (fun s m =>
        if s.1 && s.2 then s
        else match m with
          | .defn d => ofDefn s d
          | .indc i => ofIndc s i
          | .recr r => ofRecr s r) acc
    | _ => acc

/-- Dependencies of a role beyond the references in its record.
    Axiom checks need the whole argument family, including its recursor. -/
def rolePrerequisites : Ix.Kernel.Role → List Ix.Kernel.Role
  | .quot => [.eq]
  | .quotMk | .quotLift | .quotInd | .quotSound => [.eq, .quot]
  | .natDiv | .natMod => [.nat, .natPred, .natSub, .natBle, .bool, .boolTrue, .boolFalse, .eq]
  | .natGcd => [.nat, .natBle, .natMod, .bool, .boolTrue, .boolFalse, .eq]
  | .natLand | .natLor | .natXor =>
    [.nat, .natAdd, .natMul, .natSub, .natBle, .natDiv, .natMod, .bool, .boolTrue, .boolFalse, .eq]
  | .natShiftLeft => [.nat, .natSub, .natMul, .natBle, .bool, .boolTrue, .boolFalse, .eq]
  | .natShiftRight => [.nat, .natSub, .natBle, .natDiv, .bool, .boolTrue, .boolFalse, .eq]
  | .propext => [.iff, .iffIntro, .iffRec, .eq]
  | .choice => [.nonempty, .nonemptyIntro, .nonemptyRec]
  | _ => []

/-- Precomputed implicit role targets for an environment, together with
    the closure of each literal support definition under explicit and
    implicit edges. Literals in that closure must not add back-edges.
    Mirror of `ixon::shard_claim::LitRoleIndex`. -/
structure LitRoleIndex where
  roleEdges : Std.HashMap Address (Array Address) := {}
  natRoles : Array Address := #[]
  strRoles : Array Address := #[]
  blockedByRole : Std.HashMap Address (Std.HashSet Address) := {}
  deriving Inhabited

def LitRoleIndex.isEmpty (idx : LitRoleIndex) : Bool :=
  idx.natRoles.isEmpty && idx.strRoles.isEmpty && idx.roleEdges.isEmpty

/-- Build the implicit role index from `env`'s role binding (falling
    back to the default table when `env.roleBinding` is `none`, matching
    `inertRoleAddrs`). -/
def LitRoleIndex.ofEnv (env : Ixon.Env) : LitRoleIndex := Id.run do
  let bytes := match env.roleBinding with
    | some b => some b.bytes
    | none => Ix.Kernel.Reader.defaultTableBytes.toOption
  let some t := bytes.bind Ix.Kernel.RoleTable.ofBytes | return {}
  let resolve (roles : Array Ix.Kernel.Role) : Array Address := Id.run do
    let mut out : Array Address := #[]
    for r in roles do
      if let some (_, a) := t.bound.find? (fun p => p.1 == r) then
        if env.consts.contains a && !out.contains a then
          out := out.push a
    return out
  let natRoles := resolve natImplicitRoles
  let strRoles := resolve strImplicitRoles
  let mut roleEdges : Std.HashMap Address (Array Address) := {}
  for (r, a) in t.bound do
    let deps := resolve (rolePrerequisites r).toArray
    unless deps.isEmpty do roleEdges := roleEdges.insert a deps
  let mut distinct : Array Address := #[]
  for a in natRoles do
    if !distinct.contains a then distinct := distinct.push a
  for a in strRoles do
    if !distinct.contains a then distinct := distinct.push a
  let mut blockedByRole : Std.HashMap Address (Std.HashSet Address) := {}
  for roleAddr in distinct do
    let mut seen : Std.HashSet Address := ({} : Std.HashSet Address).insert roleAddr
    let mut stack : Array Address := #[roleAddr]
    repeat
      match stack.back? with
      | none => break
      | some curr =>
        stack := stack.pop
        if let some c := env.getConst? curr then
          for next in closureEdgesOf curr c ++ roleEdges.getD curr #[] do
            unless seen.contains next do
              seen := seen.insert next
              stack := stack.push next
          let (hasNat, hasStr) := constHasLits c
          let litTargets := if hasStr then strRoles else if hasNat then natRoles else #[]
          for next in litTargets do
            unless seen.contains next do
              seen := seen.insert next
              stack := stack.push next
    blockedByRole := blockedByRole.insert roleAddr seen
  return { roleEdges, natRoles, strRoles, blockedByRole }

/-- Cycle-safe literal-implicit role targets for constant `(addr, c)`.
    Mirror of `LitRoleIndex::append_lit_edges`. -/
def litImplicitEdges (addr : Address) (c : Ixon.Constant) (litIdx : LitRoleIndex) :
    Array Address := Id.run do
  if litIdx.natRoles.isEmpty && litIdx.strRoles.isEmpty then return #[]
  let (hasNat, hasStr) := constHasLits c
  let candidates := if hasStr then litIdx.strRoles else if hasNat then litIdx.natRoles else #[]
  if candidates.isEmpty then return #[]
  let mut out : Array Address := #[]
  for roleAddr in candidates do
    let blocked := match litIdx.blockedByRole.get? roleAddr with
      | some s => s.contains addr
      | none => false
    if !blocked then out := out.push roleAddr
  return out

/-- The direct prerequisites of an owned record. The graph planner
    and the assumption tree must see the same additional edges. -/
def implicitEdges (addr : Address) (c : Ixon.Constant) (idx : LitRoleIndex) : Array Address :=
  idx.roleEdges.getD addr #[] ++ litImplicitEdges addr c idx

/-- The walk edges of the record `c`: the references it uses as constants
    (`constIdxsOf`) and, for a projection, its block. These are the edges the
    claim walk follows (`KernelClaim::walk_refs_transitive`; `walk_edges` in
    `crates/ixon/src/shard_claim.rs`). -/
def walkEdges (c : Ixon.Constant) : Array Address := Id.run do
  let used := constIdxsOf c
  let mut out : Array Address := #[]
  for (r, i) in c.refs.zipIdx do
    if used.contains i.toUInt64 then out := out.push r
  match c.info with
  | .iPrj p | .cPrj p => out := out.push p.block
  | .rPrj p | .dPrj p => out := out.push p.block
  | _ => pure ()
  return out

/-- Claim walk edges of `(addr, c)` including role prerequisites and
    cycle-safe literal dependencies. Mirror of `ixon::shard_claim::walk_edges_with_lits`. -/
def walkEdgesWithLits (addr : Address) (c : Ixon.Constant) (litIdx : LitRoleIndex) :
    Array Address :=
  let base := walkEdges c
  let extras := implicitEdges addr c litIdx
  if extras.isEmpty then base else base ++ extras

/-- The stored inert root addresses of `env`: inert roles bound by `env`'s
    role binding (or the default table) plus Lean 4's native-evaluation
    auxiliary compiler-trust axioms (`Ix.ClaimContext.nativeEvalAxiomAddrs`). -/
def inertRoots (env : Ixon.Env) : Std.HashSet Address := Id.run do
  let mut rootSet : Std.HashSet Address := Ix.ClaimContext.nativeEvalAxiomAddrs env
  for a in inertRoleAddrs env do
    if env.consts.contains a then
      rootSet := rootSet.insert a
  return rootSet

/-- Follow the same edges as `inertUsers` from a single requested seed. Only
stored inert roots count, including when the seed itself is an inert axiom. -/
def reachesInert (env : Ixon.Env) (seed : Address) : Bool := Id.run do
  let roots := inertRoots env
  if roots.isEmpty then return false
  let mut seen : Std.HashSet Address := {}
  let mut todo := #[seed]
  while let some a := todo.back? do
    todo := todo.pop
    if roots.contains a then return true
    if seen.contains a then continue
    seen := seen.insert a
    if let some c := env.getConst? a then todo := todo ++ walkEdges c
  return false

/-- **The constants of `env` that use an inert axiom**: the axioms its binding
    binds to inert roles (`inertRoleAddrs`), Lean 4's native-evaluation
    auxiliary compiler-trust axioms (`Ix.ClaimContext.nativeEvalAxiomAddrs`),
    and every constant whose walk edges reach one, transitively. Empty, without
    a reverse-edge pass over `env`, when it stores none of these axioms. -/
def inertUsers (env : Ixon.Env) : Std.HashSet Address := Id.run do
  let roots := (inertRoots env).toArray
  if roots.isEmpty then return {}
  let entries := env.consts.toArray
  let numTasks := if entries.size < 4096 then 1 else 32
  let chunk := (entries.size + numTasks - 1) / numTasks
  let tasks : Array (Task (Array (Address × Array Address))) :=
    (Array.range numTasks).filterMap fun t =>
      let lo := t * chunk
      if lo ≥ entries.size then none
      else
        let hi := min entries.size (lo + chunk)
        some <| Task.spawn fun _ => Id.run do
          let mut pairs : Array (Address × Array Address) := Array.mkEmpty (hi - lo)
          for i in [lo:hi] do
            let (a, lc) := entries[i]!
            if let some c := lc.get? then
              let es := walkEdges c
              unless es.isEmpty do pairs := pairs.push (a, es)
          return pairs
  let mut users : Std.HashMap Address (Array Address) :=
    Std.HashMap.emptyWithCapacity entries.size
  for t in tasks do
    for (a, es) in t.get do
      for e in es do
        users := users.alter e (fun xs => some ((xs.getD #[]).push a))
  let mut seen : Std.HashSet Address := roots.foldl (·.insert ·) {}
  let mut stack := roots
  repeat
    match stack.back? with
    | none => break
    | some a =>
      stack := stack.pop
      for u in users.getD a #[] do
        unless seen.contains u do
          seen := seen.insert u
          stack := stack.push u
  return seen

/-- `addrs` without the seeds no typing claim may name, in order: those outside
    Lean's logic (`Ixon.Env.dropOutsideLogic`) and those that use an inert axiom
    (`inert`, which must be `inertUsers env`). `inertUsers` walks every constant
    of `env`, so a caller filtering many sets passes it once computed. -/
def dropUnclaimable (env : Ixon.Env) (addrs : Array Address)
    (inert : Std.HashSet Address := inertUsers env) : Array Address :=
  (env.dropOutsideLogic addrs).filter (!inert.contains ·)

/-- Constants in Lean's logic that do not depend on an inert axiom, reusing a
    precomputed `inertUsers env` set. -/
def claimableConstsWithInert (env : Ixon.Env) (inert : Std.HashSet Address) : Array Address :=
  env.inLogicConsts.filter (!inert.contains ·)

/-- The constants of `env` a typing claim may name, in `env.consts` order: those
    in Lean's logic (`Ixon.Env.inLogicConsts`) that use no inert axiom. -/
def claimableConsts (env : Ixon.Env) : Array Address :=
  claimableConstsWithInert env (inertUsers env)

end IxVM.ClaimHarness
