/-
  # Claim: ZK claim types and serialization

  Defines the claim types used in Ix's zero-knowledge proof system:
  - `EvalClaim`: asserts that a constant evaluates to a given output (no soundness theorem states this)
  - `CheckClaim`: asserts that a constant type-checks under Ix's kernel rules (which include equality reflection, not Lean's kernel)
  - `RevealClaim`: selectively reveals fields of a committed constant

  `RevealConstantInfo` and `RevealMutConstInfo` use bitmask-based serialization
  to encode which fields are present, enabling selective revelation without
  exposing the full constant.
-/

module
public import Ix.Ixon
public import Ix.ElabClaimTypes
public import Ix.TagRegistry
public import Ix.Address.Pure
import all IxCK.Ixon.Codec

public section

namespace Ix

open Ixon

-- ============================================================================
-- Helpers
-- ============================================================================

private def computeMask (flags : List Bool) : UInt64 := Id.run do
  let mut mask : UInt64 := 0
  let mut i : UInt64 := 0
  for f in flags do
    if f then mask := mask ||| (1 <<< i)
    i := i + 1
  return mask

private def putBoolField (b : Bool) : PutM Unit := putU8 (if b then 1 else 0)

private def getBoolField : GetM Bool := do
  let v ← getU8
  if v == 0 then return false
  else if v == 1 then return true
  else throw s!"getBoolField: invalid {v}"

private def putDefKind (k : DefKind) : PutM Unit :=
  putU8 (match k with | .defn => 0 | .opaq => 1 | .thm => 2)

private def getDefKind : GetM DefKind := do
  match (← getU8) with
  | 0 => return .defn | 1 => return .opaq | 2 => return .thm
  | v => throw s!"getDefKind: invalid {v}"

private def putDefSafety (s : DefinitionSafety) : PutM Unit :=
  putU8 (match s with | .unsaf => 0 | .safe => 1 | .part => 2)

private def getDefSafety : GetM DefinitionSafety := do
  match (← getU8) with
  | 0 => return .unsaf | 1 => return .safe | 2 => return .part
  | v => throw s!"getDefSafety: invalid {v}"

private def putQuotKind (k : QuotKind) : PutM Unit :=
  putU8 (match k with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3)

private def getQuotKind : GetM QuotKind := do
  match (← getU8) with
  | 0 => return .type | 1 => return .ctor | 2 => return .lift | 3 => return .ind
  | v => throw s!"getQuotKind: invalid {v}"

private def putDefAsserts (a : DefAsserts) : PutM Unit := do
  putU8 a.toCode
  putDefAssertsExt a

private def getDefAsserts : GetM DefAsserts := do
  let v ← getU8
  let ext ← getDefAssertsExt v
  match DefAsserts.ofCodes? v ext with
  | some a => return a
  | none => throw s!"getDefAsserts: invalid {v} {ext}"

private def getTagN0Value : GetM UInt64 := return (← getTagN 0).value

private def putRevealFieldModes (modes : Array FieldMode) : PutM Unit := do
  putTagN 0 0 modes.size.toUInt64
  for m in modes do putU8 m.toCode

private def getRevealFieldModes : GetM (Array FieldMode) := do
  let count ← getTagN0Value
  let st ← get
  if count.toNat > st.bytes.size - st.idx then
    throw "getRevealFieldModes: count exceeds remaining bytes"
  let mut modes := #[]
  for _ in [:count.toNat] do
    let b ← getU8
    match FieldMode.ofCode? b with
    | some m => modes := modes.push m
    | none => throw s!"getRevealFieldModes: invalid field mode {b}"
  return modes

private def getOpt (mask : UInt64) (bit : UInt64) (read : GetM α) : GetM (Option α) :=
  if mask &&& bit != 0 then some <$> read else pure none

/-- Refuse a reveal mask with a bit at or above `width`: the variant has `width`
fields, and a mask bit naming none of them would give one claim two encodings. -/
private def requireMask (mask : UInt64) (width : Nat) : GetM Unit :=
  unless mask.toNat < 2 ^ width do
    throw s!"claim: reveal mask {mask} sets bits beyond its {width} fields"

-- ============================================================================
-- Types
-- ============================================================================

/-- Revealed fields of a Constructor within an Inductive. -/
structure RevealConstructorInfo where
  isUnsafe : Option Bool := none
  lvls : Option UInt64 := none
  cidx : Option UInt64 := none
  params : Option UInt64 := none
  fields : Option UInt64 := none
  typ : Option Address := none
  fieldModes : Option (Array FieldMode) := none
  deriving BEq, Repr, Inhabited

/-- Revealed fields of a RecursorRule. -/
structure RevealRecursorRule where
  ruleIdx : UInt64
  fields : UInt64
  rhs : Address
  deriving BEq, Repr, Inhabited

/-- Revealed fields of a MutConst component. -/
inductive RevealMutConstInfo where
  | defn (kind : Option DefKind) (safety : Option DefinitionSafety)
         (lvls : Option UInt64) (typ : Option Address) (value : Option Address)
         (asserts : Option DefAsserts)
  | indc (isUnsafe : Option Bool) (lvls : Option UInt64) (params : Option UInt64)
         (indices : Option UInt64) (typ : Option Address)
         (ctors : Option (Array (UInt64 × RevealConstructorInfo)))
  | recr (k : Option Bool) (isUnsafe : Option Bool) (lvls : Option UInt64)
         (params : Option UInt64) (indices : Option UInt64)
         (motives : Option UInt64) (minors : Option UInt64)
         (typ : Option Address) (rules : Option (Array RevealRecursorRule))
  deriving BEq, Repr, Inhabited

/-- Revealed fields of a ConstantInfo behind a commitment. -/
inductive RevealConstantInfo where
  | defn (kind : Option DefKind) (safety : Option DefinitionSafety)
         (lvls : Option UInt64) (typ : Option Address) (value : Option Address)
         (asserts : Option DefAsserts)
  | recr (k : Option Bool) (isUnsafe : Option Bool) (lvls : Option UInt64)
         (params : Option UInt64) (indices : Option UInt64)
         (motives : Option UInt64) (minors : Option UInt64)
         (typ : Option Address) (rules : Option (Array RevealRecursorRule))
  | axio (isUnsafe : Option Bool) (lvls : Option UInt64) (typ : Option Address)
  | quot (kind : Option QuotKind) (lvls : Option UInt64) (typ : Option Address)
  | cPrj (idx : Option UInt64) (cidx : Option UInt64) (block : Option Address)
  | rPrj (idx : Option UInt64) (block : Option Address)
  | iPrj (idx : Option UInt64) (block : Option Address)
  | dPrj (idx : Option UInt64) (block : Option Address)
  | muts (components : Array (UInt64 × RevealMutConstInfo))
  deriving BEq, Repr, Inhabited

/-- What a typing claim is relative to. The typing claims (`eval`, `check`,
`checkEnv`) state that constants type-check under Ix's kernel rules (which
include equality reflection — proved equations as conversions — rather than
Lean's kernel) with primitives read through a role binding; for unconditional
`check`/`checkEnv` claims paired with a `binding` claim, the proved theorem
(`IxVM.Refinement.Endpoint.circuitComposed`) gives a set-theoretic model of the
claimed environment, not typing by Lean's kernel. These three fields say which:

- `spec`: the specification digest (`Ix.SpecDigest.specDigest`), naming the
  specifications every bound role is validated against;
- `binding`: the binding hash, the 64-byte `B2M16` hash of the role table's section
  bytes (`Ixon.RoleBinding.address`), naming which constant plays each role;
- `axioms`: the axioms the claim depends on beyond the standard three
  (`propext`, `Classical.choice`, `Quot.sound`), as the canonical merkle root
  of their sorted addresses. `none` means the standard three only. A claim
  built from an environment with user axioms names their tree
  (`Ix.ClaimContext.ofEnv`); IxVM admits exactly the tree's leaves, each a
  safe axiom the role table does not bind (`KernelRoles::load_role_ctx`), and
  IxCK states such a claim with its fold under `allowUser`
  (`Ix.Kernel.Cached.AcceptsRefUnder`, `Ix.Cert.IxonAcceptsRefUnder`).

Typing assumptions (`assumptions` on the claims themselves) are a different
thing: constants assumed well-typed and discharged by other claims. An axiom
is never discharged by typing, so axioms are never listed there.

`bindingAssumed` says whether the claim validates the binding itself or
assumes it. A claim that validates it (validator `erased-lean-v2`) checks,
in its own proof, every role it uses against its specification. A `check`
or `checkEnv` claim may instead assume it (validator
`erased-lean-v2-assumed`). It then states its typing only *if* the role
table with hash `binding` meets the specifications `spec`, which a `binding`
claim states and aggregation discharges once. The flag is the claim's
validator byte, not a context field on the wire, and only `check` and
`checkEnv` carry it: the other typing claims always validate.

`literalClass` says that `binding` is not a binding hash but a **literal
class** digest (`Ix.ClaimContext.literalClass`): the hash of the addresses a
binding binds to the roles the checker uses without a reference to them,
the literal support and the standard axioms (`Ix.ClaimContext.classRoles`).
A `checkEnv` claim under a literal class (validator `erased-lean-v2-class`)
states its typing under every role binding with that literal class that
meets the specifications. Bindings that differ only in roles referenced by
address type the same constants, so typing transfers between them; the
literal class pins the roles the checker fabricates references to. Only
aggregation produces such claims, from claims that validate bindings of the
same class (`ix_aggr` shape 15); IxVM never reads one. -/
structure ClaimContext where
  spec : Address
  binding : Address
  axioms : Option Address
  bindingAssumed : Bool := false
  literalClass : Bool := false
  deriving BEq, Repr, Inhabited

/-- Memory-management policy under which an x86-64 ELF object was compiled. -/
inductive CompilePolicy where
  | immortal
  | zeroRc
  | plainRc
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Asserts that `target` in the Ixon environment with Merkle root `env`, read
under the role table with binding hash `roleTable` (`none` for an environment
without a role binding), compiles under `policy` with ABI parameter count
`abiArity` to an x86-64 ELF64 object whose 64-byte `B2M16` digest is `elfHash`. A
typing claim about the same artifact names the same pair: its `root` and its
context's `binding`. -/
structure CompileClaim where
  env       : Address
  roleTable : Option Address
  target    : Address
  policy    : CompilePolicy
  abiArity  : UInt64
  elfHash   : Address
  deriving BEq, Repr, Inhabited, DecidableEq

/--
A claim that can be proven.

Nine active variants in seven families (variant 9 `resource` is retired):

- **Typechecking claims** (`eval`, `check`, `checkEnv`): assert that a
  constant evaluates, a constant type-checks, or every constant in an env
  type-checks under Ix's kernel rules (which include equality reflection, not
  Lean's kernel), relative to their `ClaimContext`. Each carries
  `assumptions : Option Address`:
  - `none` → unconditional.
  - `some root` → conditional on every leaf in the merkle tree rooted
    at `root` being discharged by other claims.
- **`catalog`**: a conjunction of unconditional `checkEnv` claims, each under
  its own context, so members compiled under different role bindings (from
  different Lean toolchains) meet in one statement. `members` is the
  canonical merkle root over the members' claim digests (`Claim.commit`):
  every one of those claims holds.
- **`reveal`**: selective field revelation of a committed constant.
  Carries no assumptions (orthogonal to typechecking).
- **`contains`**: structural membership claim — `const` is a leaf in
  the merkle tree rooted at `tree`. Used by aggregation to discharge
  leaves from a conditional claim's assumption set. Carries no
  assumptions.
- **`binding`**: the role table with hash `binding` binds every role, and
  each bound constant meets its specification in `spec`. It discharges the
  condition of the typing claims that assume their binding
  (`ClaimContext.bindingAssumed`), once per aggregate.
- **`compile`**: certified compilation claim asserting that `target` in the
  environment with Merkle root `env` and role table `roleTable` compiles under
  `policy` with ABI parameter count `abiArity` to an x86-64 ELF64 object with
  64-byte `B2M16` digest `elfHash` (tag 13, 2-byte header `E8 05`, object format
  `Ixon.Env.OBJECT_FORMAT`, validator `07`, followed by `env` (64B), `roleTable`
  (`00`, or `01` and 64B), `target` (64B), `policy` (1B), `putTagN 0 0 abiArity`,
  and `elfHash` (64B)). The former format (validator `06`, without `roleTable`)
  is refused. Values 11, 12, and 20 of the tag space are legacy `roleTable`
  (`E8 03`, deprecated migration-only), `literalClass` (`E8 04`), and
  `roleTableV6` (`E8 0C`).
- **`elab`**: certified frontend elaboration claim (`E8 0B`) binding a UTF-8
  source digest to its parsed syntax or elaborated output (`Ixon.ElabClaim`).

A `catalog` claim is formed only by aggregation (`ix_aggr` shape 16), from
unconditional `checkEnv` claims (validator `erased-lean-v2` or
`erased-lean-v2-class`) and other catalogs; there is no whole-catalog
interpreter arm. A `.ixc` manifest's members are the pieces whose claims a
catalog claim collects.
-/
inductive Claim where
  /-- Check the input declaration and normalize its body to the output's body.
  The output is a safe standalone definition with the same universe parameter
  count and structurally equal erased type. Assumptions concern input dependencies. -/
  | eval     (ctx : ClaimContext) (input output : Address) (assumptions : Option Address)
  | check    (ctx : ClaimContext) (const : Address) (assumptions : Option Address)
  | checkEnv (ctx : ClaimContext) (root : Address) (assumptions : Option Address)
  | reveal   (comm : Address) (info : RevealConstantInfo) (binders : Option Address)
  | contains (tree : Address) (const : Address)
  /-- Every claim whose digest is a leaf of the canonical merkle tree `members`
  holds: each an unconditional `checkEnv`. -/
  | catalog  (members : Address)
  /-- The role table with hash `binding` binds every role, and each bound
  constant meets its specification in the set with digest `spec`. -/
  | binding  (spec binding : Address)
  /-- Certified compilation claim connecting an environment Merkle root `env`,
  role table `roleTable`, and target constant `target` under `policy` and
  `abiArity` to `elfHash`. -/
  | compile  (c : CompileClaim)
  /-- Certified frontend elaboration claim (`0xE8 0x0B`) binding a
  UTF-8 source digest to its parsed syntax or elaborated output. -/
  | elab     (e : Ixon.ElabClaim)
  deriving BEq, Repr, Inhabited

-- ============================================================================
-- CompilePolicy and CompileClaim serialization
-- ============================================================================

namespace CompilePolicy

def toUInt8 : CompilePolicy → UInt8
  | .immortal => 0
  | .zeroRc   => 1
  | .plainRc  => 2

def put (p : CompilePolicy) : PutM Unit :=
  putU8 p.toUInt8

def get : GetM CompilePolicy := do
  match (← getU8) with
  | 0 => return .immortal
  | 1 => return .zeroRc
  | 2 => return .plainRc
  | v => throw s!"CompilePolicy.get: invalid {v}"

instance : Serialize CompilePolicy where
  put := put
  get := get

instance : ToString CompilePolicy where
  toString
    | .immortal => "immortal"
    | .zeroRc   => "zeroRc"
    | .plainRc  => "plainRc"

end CompilePolicy

namespace CompileClaim

def put (c : CompileClaim) : PutM Unit := do
  Serialize.put c.env
  match c.roleTable with
  | none => putU8 0
  | some a => do putU8 1; Serialize.put a
  Serialize.put c.target
  CompilePolicy.put c.policy
  putTagN 0 0 c.abiArity
  Serialize.put c.elfHash

def get : GetM CompileClaim := do
  let env ← Serialize.get
  let roleTable ← match ← getU8 with
    | 0 => pure none
    | 1 => some <$> Serialize.get
    | t => throw s!"CompileClaim.get: invalid role table tag {t}"
  let target ← Serialize.get
  let policy ← CompilePolicy.get
  let abiArity ← getTagN0Value
  let elfHash ← Serialize.get
  return { env, roleTable, target, policy, abiArity, elfHash }

instance : Serialize CompileClaim where
  put := put
  get := get

instance : ToString CompileClaim where
  toString c := s!"CompileClaim({c.env}, {c.roleTable}, {c.target}, {c.policy}, {c.abiArity}, {c.elfHash})"

end CompileClaim

-- ============================================================================
-- RevealConstructorInfo serialization
-- ============================================================================

namespace RevealConstructorInfo

def put (info : RevealConstructorInfo) : PutM Unit := do
  let mask := computeMask [info.isUnsafe.isSome, info.lvls.isSome, info.cidx.isSome,
                           info.params.isSome, info.fields.isSome, info.typ.isSome,
                           info.fieldModes.isSome]
  putTagN 0 0 mask
  match info.isUnsafe with | some b => putBoolField b | none => pure ()
  match info.lvls with | some n => putTagN 0 0 n | none => pure ()
  match info.cidx with | some n => putTagN 0 0 n | none => pure ()
  match info.params with | some n => putTagN 0 0 n | none => pure ()
  match info.fields with | some n => putTagN 0 0 n | none => pure ()
  match info.typ with | some a => Serialize.put a | none => pure ()
  match info.fieldModes with | some ms => putRevealFieldModes ms | none => pure ()

def get : GetM RevealConstructorInfo := do
  let mask := (← getTagN 0).value
  requireMask mask 7
  let isUnsafe ← getOpt mask 1 getBoolField
  let lvls ← getOpt mask 2 getTagN0Value
  let cidx ← getOpt mask 4 getTagN0Value
  let params ← getOpt mask 8 getTagN0Value
  let fields ← getOpt mask 16 getTagN0Value
  let typ ← getOpt mask 32 Serialize.get
  let fieldModes ← getOpt mask 64 getRevealFieldModes
  return ⟨isUnsafe, lvls, cidx, params, fields, typ, fieldModes⟩

end RevealConstructorInfo

-- ============================================================================
-- RevealRecursorRule serialization
-- ============================================================================

namespace RevealRecursorRule

def put (rule : RevealRecursorRule) : PutM Unit := do
  putTagN 0 0 rule.ruleIdx
  putTagN 0 0 rule.fields
  Serialize.put rule.rhs

def get : GetM RevealRecursorRule := do
  let ruleIdx ← getTagN0Value
  let fields ← getTagN0Value
  let rhs ← Serialize.get
  return ⟨ruleIdx, fields, rhs⟩

end RevealRecursorRule

-- ============================================================================
-- Array helpers
-- ============================================================================

private def putRules (rules : Array RevealRecursorRule) : PutM Unit := do
  putTagN 0 0 rules.size.toUInt64
  for rule in rules do RevealRecursorRule.put rule

private def getRules : GetM (Array RevealRecursorRule) := do
  let count ← getTagN0Value
  let mut rules := #[]
  for _ in [:count.toNat] do rules := rules.push (← RevealRecursorRule.get)
  return rules

private def putCtors (ctors : Array (UInt64 × RevealConstructorInfo)) : PutM Unit := do
  putTagN 0 0 ctors.size.toUInt64
  for (idx, info) in ctors do
    putTagN 0 0 idx
    RevealConstructorInfo.put info

private def getCtors : GetM (Array (UInt64 × RevealConstructorInfo)) := do
  let count ← getTagN0Value
  let mut ctors := #[]
  for _ in [:count.toNat] do
    let idx ← getTagN0Value
    let info ← RevealConstructorInfo.get
    ctors := ctors.push (idx, info)
  return ctors

-- ============================================================================
-- RevealMutConstInfo serialization
-- ============================================================================

namespace RevealMutConstInfo

def put : RevealMutConstInfo → PutM Unit
  | .defn kind safety lvls typ value asserts => do
    putU8 0
    let mask := computeMask [kind.isSome, safety.isSome, lvls.isSome, typ.isSome, value.isSome,
                             asserts.isSome]
    putTagN 0 0 mask
    match kind with | some k => putDefKind k | none => pure ()
    match safety with | some s => putDefSafety s | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
    match value with | some a => Serialize.put a | none => pure ()
    match asserts with | some a => putDefAsserts a | none => pure ()
  | .indc isUnsafe lvls params indices typ ctors => do
    putU8 1
    let mask := computeMask [isUnsafe.isSome, lvls.isSome, params.isSome, 
      indices.isSome, typ.isSome, ctors.isSome]
    putTagN 0 0 mask
    match isUnsafe with | some b => putBoolField b | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match params with | some n => putTagN 0 0 n | none => pure ()
    match indices with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
    match ctors with | some c => putCtors c | none => pure ()
  | .recr k isUnsafe lvls params indices motives minors typ rules => do
    putU8 2
    let mask := computeMask [k.isSome, isUnsafe.isSome, lvls.isSome,
                             params.isSome, indices.isSome, motives.isSome,
                             minors.isSome, typ.isSome, rules.isSome]
    putTagN 0 0 mask
    match k with | some b => putBoolField b | none => pure ()
    match isUnsafe with | some b => putBoolField b | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match params with | some n => putTagN 0 0 n | none => pure ()
    match indices with | some n => putTagN 0 0 n | none => pure ()
    match motives with | some n => putTagN 0 0 n | none => pure ()
    match minors with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
    match rules with | some r => putRules r | none => pure ()

def get : GetM RevealMutConstInfo := do
  let variant ← getU8
  let mask ← getTagN0Value
  requireMask mask (match variant with | 0 => 6 | 1 => 6 | 2 => 9 | _ => 64)
  match variant with
  | 0 => do -- Defn
    let kind ← getOpt mask 1 getDefKind
    let safety ← getOpt mask 2 getDefSafety
    let lvls ← getOpt mask 4 getTagN0Value
    let typ ← getOpt mask 8 Serialize.get
    let value ← getOpt mask 16 Serialize.get
    let asserts ← getOpt mask 32 getDefAsserts
    return .defn kind safety lvls typ value asserts
  | 1 => do -- Indc
    let isUnsafe ← getOpt mask 1 getBoolField
    let lvls ← getOpt mask 2 getTagN0Value
    let params ← getOpt mask 4 getTagN0Value
    let indices ← getOpt mask 8 getTagN0Value
    let typ ← getOpt mask 16 Serialize.get
    let ctors ← getOpt mask 32 getCtors
    return .indc isUnsafe lvls params indices typ ctors
  | 2 => do -- Recr
    let k ← getOpt mask 1 getBoolField
    let isUnsafe ← getOpt mask 2 getBoolField
    let lvls ← getOpt mask 4 getTagN0Value
    let params ← getOpt mask 8 getTagN0Value
    let indices ← getOpt mask 16 getTagN0Value
    let motives ← getOpt mask 32 getTagN0Value
    let minors ← getOpt mask 64 getTagN0Value
    let typ ← getOpt mask 128 Serialize.get
    let rules ← getOpt mask 256 getRules
    return .recr k isUnsafe lvls params indices motives minors typ rules
  | v => throw s!"RevealMutConstInfo.get: invalid variant {v}"

end RevealMutConstInfo

-- ============================================================================
-- RevealConstantInfo serialization
-- ============================================================================

namespace RevealConstantInfo

def put : RevealConstantInfo → PutM Unit
  | .defn kind safety lvls typ value asserts => do
    putU8 0
    let mask := computeMask [kind.isSome, safety.isSome, lvls.isSome, typ.isSome, value.isSome,
                             asserts.isSome]
    putTagN 0 0 mask
    match kind with | some k => putDefKind k | none => pure ()
    match safety with | some s => putDefSafety s | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
    match value with | some a => Serialize.put a | none => pure ()
    match asserts with | some a => putDefAsserts a | none => pure ()
  | .recr k isUnsafe lvls params indices motives minors typ rules => do
    putU8 1
    let mask := computeMask [k.isSome, isUnsafe.isSome, lvls.isSome,
                             params.isSome, indices.isSome, motives.isSome,
                             minors.isSome, typ.isSome, rules.isSome]
    putTagN 0 0 mask
    match k with | some b => putBoolField b | none => pure ()
    match isUnsafe with | some b => putBoolField b | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match params with | some n => putTagN 0 0 n | none => pure ()
    match indices with | some n => putTagN 0 0 n | none => pure ()
    match motives with | some n => putTagN 0 0 n | none => pure ()
    match minors with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
    match rules with | some r => putRules r | none => pure ()
  | .axio isUnsafe lvls typ => do
    putU8 2
    let mask := computeMask [isUnsafe.isSome, lvls.isSome, typ.isSome]
    putTagN 0 0 mask
    match isUnsafe with | some b => putBoolField b | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
  | .quot kind lvls typ => do
    putU8 3
    let mask := computeMask [kind.isSome, lvls.isSome, typ.isSome]
    putTagN 0 0 mask
    match kind with | some k => putQuotKind k | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => Serialize.put a | none => pure ()
  | .cPrj idx cidx block => do
    putU8 4
    let mask := computeMask [idx.isSome, cidx.isSome, block.isSome]
    putTagN 0 0 mask
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match cidx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => Serialize.put a | none => pure ()
  | .rPrj idx block => do
    putU8 5
    let mask := computeMask [idx.isSome, block.isSome]
    putTagN 0 0 mask
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => Serialize.put a | none => pure ()
  | .iPrj idx block => do
    putU8 6
    let mask := computeMask [idx.isSome, block.isSome]
    putTagN 0 0 mask
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => Serialize.put a | none => pure ()
  | .dPrj idx block => do
    putU8 7
    let mask := computeMask [idx.isSome, block.isSome]
    putTagN 0 0 mask
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => Serialize.put a | none => pure ()
  | .muts components => do
    putU8 8
    let mask : UInt64 := if components.isEmpty then 0 else 1
    putTagN 0 0 mask
    if !components.isEmpty then
      putTagN 0 0 components.size.toUInt64
      for (idx, info) in components do
        putTagN 0 0 idx
        RevealMutConstInfo.put info

def get : GetM RevealConstantInfo := do
  let variant ← getU8
  let mask ← getTagN0Value
  requireMask mask (match variant with
    | 0 => 6 | 1 => 9 | 2 | 3 | 4 => 3 | 5 | 6 | 7 => 2 | 8 => 1 | _ => 64)
  match variant with
  | 0 => do -- Defn
    let kind ← getOpt mask 1 getDefKind
    let safety ← getOpt mask 2 getDefSafety
    let lvls ← getOpt mask 4 getTagN0Value
    let typ ← getOpt mask 8 Serialize.get
    let value ← getOpt mask 16 Serialize.get
    let asserts ← getOpt mask 32 getDefAsserts
    return .defn kind safety lvls typ value asserts
  | 1 => do -- Recr
    let k ← getOpt mask 1 getBoolField
    let isUnsafe ← getOpt mask 2 getBoolField
    let lvls ← getOpt mask 4 getTagN0Value
    let params ← getOpt mask 8 getTagN0Value
    let indices ← getOpt mask 16 getTagN0Value
    let motives ← getOpt mask 32 getTagN0Value
    let minors ← getOpt mask 64 getTagN0Value
    let typ ← getOpt mask 128 Serialize.get
    let rules ← getOpt mask 256 getRules
    return .recr k isUnsafe lvls params indices motives minors typ rules
  | 2 => do -- Axio
    let isUnsafe ← getOpt mask 1 getBoolField
    let lvls ← getOpt mask 2 getTagN0Value
    let typ ← getOpt mask 4 Serialize.get
    return .axio isUnsafe lvls typ
  | 3 => do -- Quot
    let kind ← getOpt mask 1 getQuotKind
    let lvls ← getOpt mask 2 getTagN0Value
    let typ ← getOpt mask 4 Serialize.get
    return .quot kind lvls typ
  | 4 => do -- CPrj
    let idx ← getOpt mask 1 getTagN0Value
    let cidx ← getOpt mask 2 getTagN0Value
    let block ← getOpt mask 4 Serialize.get
    return .cPrj idx cidx block
  | 5 => do -- RPrj
    let idx ← getOpt mask 1 getTagN0Value
    let block ← getOpt mask 2 Serialize.get
    return .rPrj idx block
  | 6 => do -- IPrj
    let idx ← getOpt mask 1 getTagN0Value
    let block ← getOpt mask 2 Serialize.get
    return .iPrj idx block
  | 7 => do -- DPrj
    let idx ← getOpt mask 1 getTagN0Value
    let block ← getOpt mask 2 Serialize.get
    return .dPrj idx block
  | 8 => do -- Muts
    let components ← if mask &&& 1 != 0 then do
      let count ← getTagN0Value
      if count == 0 then throw "RevealConstantInfo.get: empty Muts requires mask 0"
      let mut comps : Array (UInt64 × RevealMutConstInfo) := #[]
      for _ in [:count.toNat] do
        let idx ← getTagN0Value
        let info ← RevealMutConstInfo.get
        comps := comps.push (idx, info)
      pure comps
    else pure #[]
    return .muts components
  | v => throw s!"RevealConstantInfo.get: invalid variant {v}"

end RevealConstantInfo

-- ============================================================================
-- Claim serialization
-- ============================================================================

namespace Claim

/-! ## Tag registry

`Ix/TagRegistry.lean` (mirrored bijectively by `crates/ixon/src/tag_registry.rs`)
is the single authoritative registry of record for all top-level `0xE*` and `0xF*`
`TagN(4)` object headers. Under `0xE` and `0xF`, a value below 8 is the single
byte `E0`–`E7` (`F0`–`F7`); from 8 on the TagN header is two bytes (`E8 00` is 8,
`E9 00` opens Bank 1, `EA 00` opens Bank 2). A claim's scope is two bytes: the
object format's version (`Ixon.Env.OBJECT_FORMAT`) first, then the validator byte.

| Space | Value (bytes) | Allocation |
|---|---|---|
| 0xE Rung 1 | 0 (`E0`) | reserved (unallocated) |
| 0xE Rung 1 | 1 (`E1`) | commitment (`Ixon.Comm`) |
| 0xE Rung 1 | 2–7 (`E2`–`E7`) | assumption tree, eval, check, checkEnv, reveal, contains (`.ixe` moved to `E9 00`) |
| 0xE8 Bank 0 | `E8 00` | catalog claim |
| 0xE8 Bank 0 | `E8 01` | **retired** (resource claim): refused |
| 0xE8 Bank 0 | `E8 02` | binding claim |
| 0xE8 Bank 0 | `E8 03` | legacy role-table section preimage (deprecated `v0.5` migration-only; superseded by `E8 0C`) |
| 0xE8 Bank 0 | `E8 04` | literal-class preimage (`Ix.ClaimContext`) |
| 0xE8 Bank 0 | `E8 05` | IxCC compile claim |
| 0xE8 Bank 0 | `E8 06`–`E8 0A` | legacy `v0.5` container slots (refused fail-closed; moved to `E9 00..06`) |
| 0xE8 Bank 0 | `E8 0B` | frontend elaboration claim (`ElabClaim` / `ElabClaimV2`) |
| 0xE8 Bank 0 | `E8 0C` | `RoleTableV6` (112-slot sparse union role table) |
| 0xE8 Bank 0 | `E8 0D`–`E8 10` | `DynamicLinkStatement`, `EvalAssumption`, `LinkedCircuitEntry`, `CircuitMeta` |
| 0xE8 Bank 0 | `E8 11` | reserved (`accFfiClaim` per `jcb/ix-0.6`) |
| 0xE8 Bank 0 | `E8 20`–`E8 25` | `IxNS` claims (`Auth`, `Delegation`, `Root`, `UpdateEnvelope`, `RevealPredicate`) & `FsBlob` |
| 0xE9 Bank 1 | `E9 00`–`E9 16` | versioned `[E9, kind, major, minor]` containers, manifests, reports, pins, `TensorBlobV1` (`E9 14`), `.ixh` (`E9 15`), `.ixsplit` (`E9 16`) |
| 0xE9 Bank 1 | `E9 17` | reserved (`accFfiArtifact` per `jcb/ix-0.6`) |
| 0xE9 Bank 1 | `E9 18`–`E9 23` | IxDE 0.7 & Infra (`wikiPageOp`, `issueOp`, `reviewRecord`, `convNode`, `importEnvSnapshot`, `preIxon`, `ixccIncEntry`, `infraFleetSpec`, `infraStorageSpec`, `infraCostPolicy`, `infraReceipt`, `infraWalEntry`) |
| 0xEA Bank 2 | `EA 00`–`EA 0A`, `EA 10`–`EA 14` | versioned identity, epoch, sealed envelope, TEE quote & RPC headers |
| 0xF Rung 1 | 0–5, 7 (`F0`–`F5`, `F7`) | eval, check, checkEnv, reveal, contains, catalog, binding proofs |
| 0xF Rung 1 | 6 (`F6`) | **retired** (resource proof): refused |
| 0xF8 Bank 0 | `F8 00`–`F8 03` | `CompileProof`, `DynamicLinkProof`, `ElabProof`, `HostAdmissionReceipt` (`F8 00 00 06` retired v6 STARK envelope refused) |
| 0xF8 Bank 0 | `F8 20`–`F8 22`, `F8 24`, `F8 40`–`F8 42` | `IxNS` proofs & `H-CBPT` Merkle proofs |
| 0xF9 Bank 1 | `F9 00`–`F9 02`, `F9 04`–`F9 05`, `F9 10`–`F9 11`, `F9 20`–`F9 22` | versioned `CertiFRI v7`, `CertiWHIR v7`, `Hachiko256`, test-only `LegacyAkitaCat1`, and PQ signatures (`SLH-DSA`, `ML-DSA-87`) |
| validator | 0, 3, 4, 5 | structural-v1, erased-lean-v2, erased-lean-v2-assumed, erased-lean-v2-class |
| validator | 1 | retired (erased-lean-v1): refused |
| validator | 2 | **retired** (resource-v1): refused |
| validator | 6 | **retired** (IxCC compile-v1, without role table): refused |
| validator | 7 | IxCC compile-v2 (`compile` claim, admitted solely on `E8 05`) |
| validator | 8 | reserved: erased-lean-v2-modes: refused until a validator exists |
| validator | 9 | reserved: IxCC compile-v3: refused |
| validator | 10–17 | dynamic circuit linking validators (`erased-lean-v2-{,binding-}{eval-assumed,linked,eval-discharged,eval-mode2-partial}`; see `Ix/DynamicLink/Codec.lean:12-23`, strictly refused by `Ix.Claim.de`) |

See `Ix/TagRegistry.lean` for the kernel-checked disjointness and round-trip proofs. -/

-- TagN (`f = 4`) value dispatch (variants 2–10 mirror crates/ixon/src/proof.rs;
-- variant 13 `compile` and variant 19 `elab` are extended Bank 0 claims).
-- Flag 0xE holds Comm, AssumptionTree, and claims. Variants 0–7 are in
-- rung 1, the single bytes 0xE0–0xE7; from 8 on the header is two bytes,
-- so catalog is `E8 00`, binding `E8 02`, and compile `E8 05` (`E8 01`, the
-- resource claim, is retired: refused). `.ixe` envelopes use `E9 00` in Bank 1.
-- Flag 0xF holds proofs (single-byte tags 0xF0–0xF7 for variants 0–7, where
-- 0xF6 is retired/refused, and two-byte tag `F8 00` for variant 8 `compile`).
-- Proof variant `v` wraps claim variant `v + 3`, except `compile` and `elab`
-- (`claimVariantOfProof`).

def FLAG_CLAIM : UInt8 := 0xE
def FLAG_PROOF : UInt8 := 0xF

-- VARIANT 1 = Comm (handled in Ix.Ixon)
def VARIANT_ASSUMPTION_TREE  : UInt64 := 2
def VARIANT_EVAL_CLAIM       : UInt64 := 3
def VARIANT_CHECK_CLAIM      : UInt64 := 4
def VARIANT_CHECK_ENV_CLAIM  : UInt64 := 5
def VARIANT_REVEAL_CLAIM     : UInt64 := 6
def VARIANT_CONTAINS_CLAIM   : UInt64 := 7
def VARIANT_CATALOG_CLAIM    : UInt64 := 8
def VARIANT_RESOURCE_CLAIM_RETIRED : UInt64 := 9
def VARIANT_BINDING_CLAIM    : UInt64 := 10
def VARIANT_COMPILE_CLAIM    : UInt64 := 13
def VARIANT_ELAB_CLAIM       : UInt64 := 19

def VARIANT_EVAL_PROOF       : UInt64 := 0
def VARIANT_CHECK_PROOF      : UInt64 := 1
def VARIANT_CHECK_ENV_PROOF  : UInt64 := 2
def VARIANT_REVEAL_PROOF     : UInt64 := 3
def VARIANT_CONTAINS_PROOF   : UInt64 := 4
def VARIANT_CATALOG_PROOF    : UInt64 := 5
def VARIANT_RESOURCE_PROOF_RETIRED : UInt64 := 6
def VARIANT_BINDING_PROOF    : UInt64 := 7
def VARIANT_COMPILE_PROOF    : UInt64 := 8
def VARIANT_ELAB_PROOF       : UInt64 := 10

/-- The claim variant a proof variant wraps: `v + 3`, except the compile proof
(`8` → `13`) and the elaboration proof (`10` → `19`). -/
def claimVariantOfProof (variant : UInt64) : UInt64 :=
  if variant == VARIANT_COMPILE_PROOF then VARIANT_COMPILE_CLAIM
  else if variant == VARIANT_ELAB_PROOF then VARIANT_ELAB_CLAIM
  else variant + 3

/-- Encode an `Option Address` as `[0x00]` (none) or `[0x01][addr:64]`
    (some). Mirrors `put_opt_addr` in crates/ixon/src/proof.rs. -/
def putOptAddr : Option Address → PutM Unit
  | none => putU8 0x00
  | some a => do putU8 0x01; Serialize.put a

def getOptAddr : GetM (Option Address) := do
  let b ← getU8
  if b == 0x00 then return none
  else if b == 0x01 then return some (← Serialize.get)
  else throw s!"getOptAddr: invalid tag {b}"

/-- The validator identities a claim's scope names, after the object format:

- `0`, structural-v1: `reveal` and `contains`, which read bytes only;
- `1`, erased-lean-v1: retired. It named typing claims whose primitives were
  recognized by fixed addresses and which admitted any axiom; new readers
  refuse it rather than read such a claim as a newer one;
- `2`, resource-v1: retired with the resource claim; refused;
- `3`, erased-lean-v2: the typing claims, relative to their `ClaimContext`
  (Ix's kernel rules — which include equality reflection — over the standard
  axioms, primitives read through the committed role binding and validated
  against the committed specifications; paired with a `binding` claim,
  `circuitComposed` gives a set-theoretic model), and the `binding` claim;
- `4`, erased-lean-v2-assumed: a `check` or `checkEnv` claim that assumes
  its binding meets the specifications instead of validating it
  (`ClaimContext.bindingAssumed`); its typing holds if the `binding` claim
  for its context does;
- `5`, erased-lean-v2-class: a `checkEnv` claim relative to a literal class
  instead of one binding (`ClaimContext.literalClass`): its typing holds
  under every binding of that class that meets the specifications;
- `6`, compile-v1: the former `compile` format, without the role table;
  retired and refused;
- `7`, compile-v2: `compile`;
- `8`, erased-lean-v2-modes: reserved for claims about a record's modes;
  refused until a validator for it exists;
- `9`, compile-v3: reserved for a future compile-claim version; refused. -/
def VALIDATOR_STRUCTURAL : UInt8 := 0
def VALIDATOR_ERASED_LEAN_RETIRED : UInt8 := 1
def VALIDATOR_RESOURCE_RETIRED : UInt8 := 2
def VALIDATOR_ERASED_LEAN : UInt8 := 3
def VALIDATOR_ERASED_LEAN_ASSUMED : UInt8 := 4
def VALIDATOR_ERASED_LEAN_CLASS : UInt8 := 5
def VALIDATOR_COMPILE_V1_RETIRED : UInt8 := 6
def VALIDATOR_COMPILE_V2 : UInt8 := 7
def VALIDATOR_ERASED_LEAN_MODES_RESERVED : UInt8 := 8
def VALIDATOR_COMPILE_V3_RESERVED : UInt8 := 9

def validatorForVariant (variant : UInt64) : UInt8 :=
  if variant == VARIANT_REVEAL_CLAIM || variant == VARIANT_CONTAINS_CLAIM then
    VALIDATOR_STRUCTURAL
  else if variant == VARIANT_COMPILE_CLAIM then
    VALIDATOR_COMPILE_V2
  else VALIDATOR_ERASED_LEAN

/-- Whether claims of variant `variant` may assume their binding: `check`
    and `checkEnv`. -/
def variantMayAssume (variant : UInt64) : Bool :=
  variant == VARIANT_CHECK_CLAIM || variant == VARIANT_CHECK_ENV_CLAIM

def variantOf : Claim → UInt64
  | .eval .. => VARIANT_EVAL_CLAIM
  | .check .. => VARIANT_CHECK_CLAIM
  | .checkEnv .. => VARIANT_CHECK_ENV_CLAIM
  | .reveal .. => VARIANT_REVEAL_CLAIM
  | .contains .. => VARIANT_CONTAINS_CLAIM
  | .catalog .. => VARIANT_CATALOG_CLAIM
  | .binding .. => VARIANT_BINDING_CLAIM
  | .compile .. => VARIANT_COMPILE_CLAIM
  | .elab .. => VARIANT_ELAB_CLAIM

/-- The validator a claim's scope names: its variant's,
    erased-lean-v2-assumed for a `check` or `checkEnv` claim that assumes
    its binding, or erased-lean-v2-class for a `checkEnv` claim under a
    literal class. Only those carry the flags on the wire; the other typing
    claims always validate one binding. -/
def validatorOf : Claim → UInt8
  | .checkEnv ctx .. =>
    if ctx.literalClass then VALIDATOR_ERASED_LEAN_CLASS
    else if ctx.bindingAssumed then VALIDATOR_ERASED_LEAN_ASSUMED else VALIDATOR_ERASED_LEAN
  | .check ctx .. =>
    if ctx.bindingAssumed then VALIDATOR_ERASED_LEAN_ASSUMED else VALIDATOR_ERASED_LEAN
  | c => validatorForVariant (variantOf c)

def putScope (validator : UInt8) : PutM Unit := do
  putU8 Ixon.Env.OBJECT_FORMAT
  putU8 validator

/-- Read the scope of a claim of variant `variant` and return its validator:
    the variant's, erased-lean-v2-assumed for `check` and `checkEnv`, or
    erased-lean-v2-class for `checkEnv`. Any other byte is refused. -/
def getScope (variant : UInt64) : GetM UInt8 := do
  let validator := validatorForVariant variant
  let format ← getU8
  unless format == Ixon.Env.OBJECT_FORMAT do
    throw s!"claim: unsupported object format {format}, expected \
      {Ixon.Env.OBJECT_FORMAT} — regenerate the claim"
  let found ← getU8
  if found == validator then return found
  if found == VALIDATOR_ERASED_LEAN_ASSUMED && variantMayAssume variant then return found
  if found == VALIDATOR_ERASED_LEAN_CLASS && variant == VARIANT_CHECK_ENV_CLAIM then return found
  if validator == VALIDATOR_ERASED_LEAN && found == VALIDATOR_ERASED_LEAN_RETIRED then
    throw "claim: validator erased-lean-v1 is retired — regenerate the claim"
  if validator == VALIDATOR_COMPILE_V2 && found == VALIDATOR_COMPILE_V1_RETIRED then
    throw "claim: validator compile-v1 is retired (the compile claim now names its role table) — regenerate the claim"
  if found == VALIDATOR_RESOURCE_RETIRED then
    throw "claim: validator resource-v1 is retired"
  if found == VALIDATOR_ERASED_LEAN_MODES_RESERVED || found == VALIDATOR_COMPILE_V3_RESERVED then
    throw s!"claim: validator {found} is reserved, not read"
  throw "claim: wrong validator identity"

def putContext (ctx : ClaimContext) : PutM Unit := do
  Serialize.put ctx.spec
  Serialize.put ctx.binding
  putOptAddr ctx.axioms

def getContext : GetM ClaimContext := do
  let spec ← Serialize.get
  let binding ← Serialize.get
  let axioms ← getOptAddr
  return { spec, binding, axioms }

def putFlagOptAddr (o : Option Address) : PutM Unit :=
  match o with
  | some a => Serialize.put a
  | none => pure ()

def getFlagOptAddr (present : Bool) : GetM (Option Address) :=
  if present then some <$> Serialize.get else pure none

def putElabPayload (c : Ixon.ElabClaim) : PutM Unit := do
  putU8 c.kind.toU8
  putU8 c.flagsByte
  Serialize.put c.sourceAddr
  Serialize.put c.outputAddr
  putFlagOptAddr c.importsAddr
  putFlagOptAddr c.syntaxAddr
  putFlagOptAddr c.exportsAddr

def getElabPayload : GetM Ixon.ElabClaim := do
  let kindByte ← getU8
  let some kind := Ixon.ElabOutputKind.ofU8? kindByte
    | throw s!"ElabClaim.get: invalid output kind {kindByte}"
  let flags ← getU8
  if (flags &&& 0xE0) != 0 then
    throw s!"ElabClaim.get: reserved flag bits set in {flags}"
  let fullCompiler := (flags &&& Ixon.ElabClaim.FLAG_FULL_COMPILER) != 0
  if fullCompiler && (kind == .parseOnly || kind == .alphaEnv) then
    throw s!"ElabClaim.get: FLAG_FULL_COMPILER (0x10) is invalid for kind {repr kind}"
  let sourceAddr ← Serialize.get
  let outputAddr ← Serialize.get
  let importsAddr ← getFlagOptAddr ((flags &&& Ixon.ElabClaim.FLAG_HAS_IMPORTS) != 0)
  let syntaxAddr ← getFlagOptAddr ((flags &&& Ixon.ElabClaim.FLAG_HAS_SYNTAX) != 0)
  let exportsAddr ← getFlagOptAddr ((flags &&& Ixon.ElabClaim.FLAG_HAS_EXPORTS) != 0)
  return {
    kind
    seedPrelude := (flags &&& Ixon.ElabClaim.FLAG_SEED_PRELUDE) != 0
    fullCompiler
    sourceAddr
    outputAddr
    importsAddr
    syntaxAddr
    exportsAddr
  }

/-- The bytes after the scope, shared by claims and proofs. -/
def putPayload : Claim → PutM Unit
  | .eval ctx input output assumptions => do
    putContext ctx
    Serialize.put input
    Serialize.put output
    putOptAddr assumptions
  | .check ctx const assumptions => do
    putContext ctx
    Serialize.put const
    putOptAddr assumptions
  | .checkEnv ctx root assumptions => do
    putContext ctx
    Serialize.put root
    putOptAddr assumptions
  | .reveal comm info binders => do
    Serialize.put comm
    RevealConstantInfo.put info
    putOptAddr binders
  | .contains tree const => do
    Serialize.put tree
    Serialize.put const
  | .catalog members => do
    -- A two-byte claim tag: `E8 00` on the wire.
    Serialize.put members
  | .binding spec bound => do
    -- A two-byte claim tag: `E8 02` on the wire.
    Serialize.put spec
    Serialize.put bound
  | .compile cc => do
    -- A two-byte claim tag: `E8 05` on the wire.
    CompileClaim.put cc
  | .elab ec => do
    -- A two-byte claim tag: `E8 0B` on the wire.
    putElabPayload ec

/-- Read the bytes after the scope of the claim variant `variant`;
    `validator` is what the scope said (`getScope`). -/
def getPayload (variant : UInt64) (validator : UInt8) : GetM Claim := do
  let assumed := validator == VALIDATOR_ERASED_LEAN_ASSUMED
  if variant == VARIANT_EVAL_CLAIM then
    let ctx ← getContext
    let input ← Serialize.get
    let output ← Serialize.get
    let asm ← getOptAddr
    return .eval ctx input output asm
  else if variant == VARIANT_CHECK_CLAIM then
    let ctx ← getContext
    let const ← Serialize.get
    let asm ← getOptAddr
    return .check { ctx with bindingAssumed := assumed } const asm
  else if variant == VARIANT_CHECK_ENV_CLAIM then
    let ctx ← getContext
    let root ← Serialize.get
    let asm ← getOptAddr
    let literalClass := validator == VALIDATOR_ERASED_LEAN_CLASS
    return .checkEnv { ctx with bindingAssumed := assumed, literalClass } root asm
  else if variant == VARIANT_REVEAL_CLAIM then
    return .reveal (← Serialize.get) (← RevealConstantInfo.get) (← getOptAddr)
  else if variant == VARIANT_CONTAINS_CLAIM then
    return .contains (← Serialize.get) (← Serialize.get)
  else if variant == VARIANT_CATALOG_CLAIM then
    return .catalog (← Serialize.get)
  else if variant == VARIANT_BINDING_CLAIM then
    return .binding (← Serialize.get) (← Serialize.get)
  else if variant == VARIANT_COMPILE_CLAIM then
    return .compile (← CompileClaim.get)
  else if variant == VARIANT_ELAB_CLAIM then
    return .elab (← getElabPayload)
  else
    throw s!"Claim.get: invalid claim variant {variant}"

def put (claim : Claim) : PutM Unit := do
  putTagN 4 FLAG_CLAIM (variantOf claim)
  putScope (validatorOf claim)
  putPayload claim

def get : GetM Claim := do
  let tag ← getTagN 4
  if tag.flag != FLAG_CLAIM then
    throw s!"Claim.get: expected flag 0xE, got {tag.flag}"
  if tag.value == VARIANT_RESOURCE_CLAIM_RETIRED then
    throw s!"claim: variant {tag.value} (the resource claim) is retired"
  let validator ← getScope tag.value
  getPayload tag.value validator

def ser (c : Claim) : ByteArray := runPut (put c)

/-- Wire identity between `Ix.Claim.ser (.elab c)` and standalone `ElabClaim.put`. -/
theorem ser_elab_eq (c : Ixon.ElabClaim) :
    ser (.elab c) = runPut (do
      putTagN 4 FLAG_CLAIM VARIANT_ELAB_CLAIM
      putScope VALIDATOR_ERASED_LEAN
      putElabPayload c) := by
  rfl
def de (bytes : ByteArray) : Except String Claim := runGetExact get bytes
def commit (c : Claim) : Address := Address.blake3 (ser c)

/-! ## Wire well-formedness and round-trip theorem (`IX-61`) -/

/-- Well-formedness of revealed constructor fields on the wire: any present
address has width 32 and any present field-mode array length fits in `UInt64`. -/
def _root_.Ix.RevealConstructorInfo.WF (info : RevealConstructorInfo) : Prop :=
  (∀ a, info.typ = some a → a.hash.size = 64) ∧
  (∀ ms, info.fieldModes = some ms → ms.size < UInt64.size)

/-- Well-formedness of a revealed recursor rule on the wire: its RHS address
has width 64. -/
def _root_.Ix.RevealRecursorRule.WF (rule : RevealRecursorRule) : Prop :=
  rule.rhs.hash.size = 64

/-- Well-formedness of revealed mutual-block component fields on the wire. -/
def _root_.Ix.RevealMutConstInfo.WF : RevealMutConstInfo → Prop
  | .defn _ _ _ typ value _ =>
    (∀ a, typ = some a → a.hash.size = 64) ∧
    (∀ a, value = some a → a.hash.size = 64)
  | .indc _ _ _ _ typ ctors =>
    (∀ a, typ = some a → a.hash.size = 64) ∧
    (∀ cs, ctors = some cs → cs.size < UInt64.size ∧ ∀ p ∈ cs.toList, p.2.WF)
  | .recr _ _ _ _ _ _ _ typ rules =>
    (∀ a, typ = some a → a.hash.size = 64) ∧
    (∀ rs, rules = some rs → rs.size < UInt64.size ∧ ∀ r ∈ rs.toList, r.WF)

/-- Well-formedness of revealed constant fields on the wire. -/
def _root_.Ix.RevealConstantInfo.WF : RevealConstantInfo → Prop
  | .defn _ _ _ typ value _ =>
    (∀ a, typ = some a → a.hash.size = 64) ∧
    (∀ a, value = some a → a.hash.size = 64)
  | .recr _ _ _ _ _ _ _ typ rules =>
    (∀ a, typ = some a → a.hash.size = 64) ∧
    (∀ rs, rules = some rs → rs.size < UInt64.size ∧ ∀ r ∈ rs.toList, r.WF)
  | .axio _ _ typ => ∀ a, typ = some a → a.hash.size = 64
  | .quot _ _ typ => ∀ a, typ = some a → a.hash.size = 64
  | .cPrj _ _ block => ∀ a, block = some a → a.hash.size = 64
  | .rPrj _ block => ∀ a, block = some a → a.hash.size = 64
  | .iPrj _ block => ∀ a, block = some a → a.hash.size = 64
  | .dPrj _ block => ∀ a, block = some a → a.hash.size = 64
  | .muts comps => comps.size < UInt64.size ∧ ∀ p ∈ comps.toList, p.2.WF

/-- Well-formedness of a `ClaimContext`'s addresses on the wire. -/
def _root_.Ix.ClaimContext.WF (ctx : ClaimContext) : Prop :=
  ctx.spec.hash.size = 64 ∧
  ctx.binding.hash.size = 64 ∧
  (∀ a, ctx.axioms = some a → a.hash.size = 64)

/-- Well-formedness of a `CompileClaim`'s addresses on the wire. -/
def _root_.Ix.CompileClaim.WF (cc : CompileClaim) : Prop :=
  cc.env.hash.size = 64 ∧
  (∀ a, cc.roleTable = some a → a.hash.size = 64) ∧
  cc.target.hash.size = 64 ∧
  cc.elfHash.hash.size = 64

/-- Well-formedness of a `Claim` on the wire: every embedded `Address` has
width 64, every reveal array length fits in `UInt64`, and the validator-encoded
context flags (`bindingAssumed`, `literalClass`) match the variants that carry
them on the wire (`.eval` carries neither; `.check` carries `bindingAssumed`
only; `.checkEnv` carries at most one of `literalClass` and `bindingAssumed`). -/
def WF : Claim → Prop
  | .eval ctx input output asm =>
    ctx.WF ∧ ctx.bindingAssumed = false ∧ ctx.literalClass = false ∧
    input.hash.size = 64 ∧ output.hash.size = 64 ∧ (∀ a, asm = some a → a.hash.size = 64)
  | .check ctx const asm =>
    ctx.WF ∧ ctx.literalClass = false ∧
    const.hash.size = 64 ∧ (∀ a, asm = some a → a.hash.size = 64)
  | .checkEnv ctx root asm =>
    ctx.WF ∧ (ctx.literalClass = true → ctx.bindingAssumed = false) ∧
    root.hash.size = 64 ∧ (∀ a, asm = some a → a.hash.size = 64)
  | .reveal comm info binders =>
    comm.hash.size = 64 ∧ info.WF ∧ (∀ a, binders = some a → a.hash.size = 64)
  | .contains tree const =>
    tree.hash.size = 64 ∧ const.hash.size = 64
  | .catalog members =>
    members.hash.size = 64
  | .binding spec bound =>
    spec.hash.size = 64 ∧ bound.hash.size = 64
  | .compile cc => cc.WF
  | .elab ec => ec.WF

section RoundTripProof

private theorem uint64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem nat_toUInt64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt h

private theorem nat_toUInt64_toNat (v : UInt64) : v.toNat.toUInt64 = v :=
  UInt64.ofNat_toNat

private def Writes (putm : PutM Unit) (bytes : ByteArray) : Prop :=
  ∀ before, putm.run before = ((), before ++ bytes)

private def Reads (getm : GetM α) (bytes : ByteArray) (value : α) : Prop :=
  ∀ before after,
    getm { idx := before.size, bytes := before ++ bytes ++ after } =
      .ok value { idx := before.size + bytes.size, bytes := before ++ bytes ++ after }

private theorem Writes.pure : Writes (Pure.pure () : PutM Unit) ByteArray.empty := fun before => by
  simp [StateT.run, Pure.pure, StateT.pure]

private theorem Writes.bind {p₁ p₂ : PutM Unit} {b₁ b₂ : ByteArray}
    (h₁ : Writes p₁ b₁) (h₂ : Writes p₂ b₂) :
    Writes (p₁ >>= fun _ => p₂) (b₁ ++ b₂) := fun before => by
  change StateT.bind p₁ (fun _ => p₂) before = _
  have hb₁ := h₁ before
  change p₁ before = ((), before ++ b₁) at hb₁
  have hb₂ := h₂ (before ++ b₁)
  change p₂ (before ++ b₁) = ((), (before ++ b₁) ++ b₂) at hb₂
  rw [StateT.bind, hb₁]
  change p₂ (before ++ b₁) = _
  rw [hb₂]
  simp [ByteArray.append_assoc]

private theorem Writes.runPut {p : PutM Unit} {bs : ByteArray} (h : Writes p bs) :
    Ixon.runPut p = bs := by
  unfold Ixon.runPut
  rw [h ByteArray.empty]
  simp

private theorem Reads.pure (v : α) : Reads (Pure.pure v : GetM α) ByteArray.empty v :=
  fun before after => by
    change EStateM.pure v _ = _
    simp [EStateM.pure]

private theorem Reads.bind {g : GetM α} {k : α → GetM β} {b₁ b₂ : ByteArray} {v₁ : α} {v₂ : β}
    (h₁ : Reads g b₁ v₁) (h₂ : Reads (k v₁) b₂ v₂) :
    Reads (g >>= k) (b₁ ++ b₂) v₂ := fun before after => by
  change EStateM.bind g k _ = _
  rw [show before ++ (b₁ ++ b₂) ++ after = before ++ b₁ ++ (b₂ ++ after) by
    simp [ByteArray.append_assoc]]
  rw [EStateM.bind, h₁ before (b₂ ++ after)]
  simpa [ByteArray.append_assoc, Nat.add_assoc] using h₂ (before ++ b₁) after

private theorem Reads.map {g : GetM α} {bs : ByteArray} {v : α} (f : α → β)
    (h : Reads g bs v) : Reads (f <$> g) bs (f v) := fun before after => by
  change EStateM.map f g _ = _
  simp only [EStateM.map, h before after]

private theorem Reads.runGetExact {g : GetM α} {bs : ByteArray} {v : α}
    (h : Reads g bs v) : Ixon.runGetExact g bs = .ok v := by
  unfold Ixon.runGetExact EStateM.run
  have hr := h ByteArray.empty ByteArray.empty
  simp only [ByteArray.size_empty, ByteArray.empty_append, ByteArray.append_empty, Nat.zero_add] at hr
  simp only [hr, ↓reduceIte]

private theorem byteArray_push_eq_append (before : ByteArray) (b : UInt8) :
    before.push b = before ++ [b].toByteArray := by
  apply ByteArray.ext
  change before.data.push b = (before ++ ByteArray.mk #[b]).data
  simp

private theorem putU8_writes (b : UInt8) : Writes (putU8 b) [b].toByteArray := fun before => by
  unfold putU8
  change StateT.modifyGet _ before = _
  simp only [StateT.modifyGet, Pure.pure]
  exact congrArg ((), ·) (byteArray_push_eq_append before b)

private theorem getU8_reads (b : UInt8) : Reads getU8 [b].toByteArray b := fun before after => by
  unfold getU8
  change (EStateM.bind EStateM.get _) _ = _
  simp only [EStateM.bind, EStateM.get]
  have hlt : before.size < (before ++ [b].toByteArray ++ after).size := by
    simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]
    omega
  rw [ite_eq_left hlt]
  change (EStateM.bind (EStateM.set _) _) _ = _
  simp only [EStateM.bind, EStateM.set]
  change EStateM.pure _ _ = _
  simp only [EStateM.pure, EStateM.Result.ok.injEq]
  refine ⟨?_, by simp⟩
  have h1 : (before ++ [b].toByteArray ++ after)[before.size]! =
      (before ++ ([b].toByteArray ++ after))[before.size]! := by
    rw [ByteArray.append_assoc]
  rw [h1, getElem!_pos _ _ (by
      simp only [ByteArray.size_append, List.size_toByteArray, List.length_cons, List.length_nil]; omega),
    ByteArray.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self]
  rw [ByteArray.getElem_append_left (by simp)]
  rfl

private theorem putBytes_writes (bs : ByteArray) : Writes (putBytes bs) bs := fun before => by
  unfold putBytes
  change StateT.modifyGet _ before = _
  rfl

private theorem getBytes_reads (bs : ByteArray) : Reads (getBytes bs.size) bs bs :=
  fun before after => by
    unfold getBytes
    change (EStateM.bind EStateM.get _) _ = _
    simp only [EStateM.bind, EStateM.get]
    rw [ite_eq_left (by simp [ByteArray.size_append])]
    change (EStateM.bind (EStateM.set _) _) _ = _
    simp only [EStateM.bind, EStateM.set]
    change EStateM.pure _ _ = _
    simp only [EStateM.pure, EStateM.Result.ok.injEq]
    refine ⟨?_, by simp⟩
    calc (before ++ bs ++ after).extract before.size (before.size + bs.size)
      _ = (bs ++ after).extract 0 bs.size := by
          rw [show before ++ bs ++ after = before ++ (bs ++ after) by simp [ByteArray.append_assoc]]
          simpa using ByteArray.extract_append_size_add (a := before) (b := bs ++ after) (i := 0) (j := bs.size)
      _ = bs := ByteArray.extract_append_eq_left rfl

private def RoundTrips (p : PutM Unit) (g : GetM α) (v : α) : Prop :=
  ∃ bs, Writes p bs ∧ Reads g bs v

private theorem RoundTrips.pure (v : α) : RoundTrips (Pure.pure ()) (Pure.pure v) v :=
  ⟨ByteArray.empty, Writes.pure, Reads.pure v⟩

private theorem RoundTrips.seq {p₁ p₂ : PutM Unit} {g₁ : GetM α} {k : α → GetM β}
    {v₁ : α} {v₂ : β} (h₁ : RoundTrips p₁ g₁ v₁) (h₂ : RoundTrips p₂ (k v₁) v₂) :
    RoundTrips (p₁ >>= fun _ => p₂) (g₁ >>= k) v₂ := by
  obtain ⟨bs₁, hw₁, hr₁⟩ := h₁
  obtain ⟨bs₂, hw₂, hr₂⟩ := h₂
  exact ⟨bs₁ ++ bs₂, hw₁.bind hw₂, hr₁.bind hr₂⟩

private theorem RoundTrips.seq_pure {p : PutM Unit} {g : GetM α} {k : α → GetM β}
    {v₁ : α} {v₂ : β} (h₁ : RoundTrips p g v₁) (h₂ : Reads (k v₁) ByteArray.empty v₂) :
    RoundTrips p (g >>= k) v₂ := by
  obtain ⟨bs, hw, hr⟩ := h₁
  exact ⟨bs, hw, by simpa using hr.bind h₂⟩

private theorem RoundTrips.seq_right {p : PutM Unit} {g₁ : GetM α} {k : α → GetM β}
    {v₁ : α} {v₂ : β} (h₁ : Reads g₁ ByteArray.empty v₁) (h₂ : RoundTrips p (k v₁) v₂) :
    RoundTrips p (g₁ >>= k) v₂ := by
  obtain ⟨bs, hw, hr⟩ := h₂
  refine ⟨bs, hw, ?_⟩
  simpa using h₁.bind hr

private theorem RoundTrips.map {p : PutM Unit} {g : GetM α} {v : α} (f : α → β)
    (h : RoundTrips p g v) : RoundTrips p (f <$> g) (f v) := by
  obtain ⟨bs, hw, hr⟩ := h
  exact ⟨bs, hw, hr.map f⟩

private theorem RoundTrips.u8 (b : UInt8) : RoundTrips (putU8 b) getU8 b :=
  ⟨[b].toByteArray, putU8_writes b, getU8_reads b⟩

private theorem u64Trimmed_roundTrips (len : Nat) (x : UInt64)
    (hlen : len ≤ 8) (hx : x.toNat < 2 ^ (8 * len)) :
    RoundTrips (putU64TrimmedLEAux x len) (getU64TrimmedLEAux len) x := by
  induction len generalizing x with
  | zero =>
    have hx0 : x = 0 := uint64_eq_of_toNat (by simpa using hx)
    subst hx0
    exact RoundTrips.pure 0
  | succ len ih =>
    unfold putU64TrimmedLEAux getU64TrimmedLEAux
    have hshift : (x >>> 8).toNat = x.toNat / 256 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hlt' : (x >>> 8).toNat < 2 ^ (8 * len) := by
      rw [hshift]
      have hpow : 2 ^ (8 * (len + 1)) = 256 * 2 ^ (8 * len) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [hpow] at hx
      exact Nat.div_lt_of_lt_mul hx
    refine (RoundTrips.u8 x.toUInt8).seq ?_
    refine (ih (x >>> 8) (by omega) hlt').seq_pure ?_
    have hre : x.toUInt8.toUInt64 ||| ((x >>> 8) <<< 8) = x := by
      apply uint64_eq_of_toNat
      have hhi : (x >>> 8).toNat * 256 < 2 ^ 64 := by
        have h1 : 2 ^ (8 * len) * 256 ≤ 2 ^ 64 := by
          have : 8 * len + 8 ≤ 64 := by omega
          calc 2 ^ (8 * len) * 256 = 2 ^ (8 * len + 8) := by rw [Nat.pow_add]
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
        omega
      have hshl : ((x >>> 8) <<< 8).toNat = (x.toNat / 256) * 256 := by
        simp only [UInt64.toNat_shiftLeft, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
        rw [show 2 ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hhi, hshift]
      have hlo : x.toUInt8.toUInt64.toNat = x.toNat % 256 := by
        simp
      rw [UInt64.toNat_or, hlo, hshl, Nat.or_comm,
        show (x.toNat / 256) * 256 = (x.toNat / 256) <<< 8 by rw [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt x.toNat (show 0 < 2 ^ 8 by decide)),
        Nat.shiftLeft_eq]
      exact Nat.div_add_mod' x.toNat 256
    rw [hre]
    exact Reads.pure x

private theorem tagN_roundTrips (f : Nat) (hf : f = 0 ∨ f = 4) (flag : UInt8) (v : UInt64)
    (hflag : flag.toNat < 2 ^ f) :
    RoundTrips (putTagN f flag v) (getTagN f) ⟨flag, v⟩ := by
  have hhdr : ∀ p, p < 2 ^ (8 - f) →
      (tagNHeader f flag p).toNat / 2 ^ (8 - f) = flag.toNat ∧
      (tagNHeader f flag p).toNat % 2 ^ (8 - f) = p := by
    intro p hp
    have hlt256 : flag.toNat * 2 ^ (8 - f) + p < 256 := by
      rcases hf with rfl | rfl <;> omega
    have hval : (tagNHeader f flag p).toNat = flag.toNat * 2 ^ (8 - f) + p := by
      unfold tagNHeader
      exact UInt8.toNat_ofNat_of_lt hlt256
    rw [hval, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hp, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    exact ⟨rfl, rfl⟩
  have hflagEq : ∀ p, p < 2 ^ (8 - f) →
      ((tagNHeader f flag p).toNat / 2 ^ (8 - f)).toUInt8 = flag := fun p hp => by
    rw [(hhdr p hp).1]; exact UInt8.ofNat_toNat
  have hvlt : v.toNat < 2 ^ 64 := UInt64.toNat_lt v
  unfold putTagN getTagN
  dsimp only
  by_cases h1 : v.toNat < tagNEnd1 f
  · simp only [h1, ↓reduceIte]
    have hp : v.toNat < 2 ^ (8 - f) := by rcases hf with rfl | rfl <;> simp [tagNEnd1] at h1 ⊢ <;> omega
    have hp1 : v.toNat < 2 ^ (8 - f - 1) := by simpa [tagNEnd1] using h1
    refine (RoundTrips.u8 (tagNHeader f flag v.toNat)).seq_pure ?_
    rw [hflagEq _ hp, (hhdr _ hp).2, ite_eq_left hp1, nat_toUInt64_toNat]
    exact Reads.pure (TagN.mk flag v)
  simp only [h1, ↓reduceIte]
  by_cases h2 : v.toNat < tagNEnd2 f
  · simp only [h2, ↓reduceIte]
    let hi := (v.toNat - tagNEnd1 f) / 256
    let lo := (v.toNat - tagNEnd1 f) % 256
    have hp : 2 ^ (8 - f - 1) + hi < 2 ^ (8 - f) := by
      rcases hf with rfl | rfl <;> simp [tagNEnd1, tagNEnd2, hi] at h1 h2 ⊢ <;> omega
    have hp1 : ¬ (2 ^ (8 - f - 1) + hi < 2 ^ (8 - f - 1)) := by omega
    have hp2 : 2 ^ (8 - f - 1) + hi - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) := by
      rcases hf with rfl | rfl <;> simp [tagNEnd1, tagNEnd2, hi] at h1 h2 ⊢ <;> omega
    refine (RoundTrips.u8 (tagNHeader f flag (2 ^ (8 - f - 1) + hi))).seq ?_
    rw [hflagEq _ hp, (hhdr _ hp).2, ite_eq_right hp1, ite_eq_left hp2]
    refine (RoundTrips.u8 lo.toUInt8).seq_pure ?_
    have hlo : lo.toUInt8.toNat = lo := UInt8.toNat_ofNat_of_lt (Nat.mod_lt _ (by decide))
    have hrec : tagNEnd1 f + (2 ^ (8 - f - 1) + hi - 2 ^ (8 - f - 1)) * 256 + lo.toUInt8.toNat = v.toNat := by
      rw [hlo, Nat.add_sub_cancel_left]
      have := Nat.div_add_mod (v.toNat - tagNEnd1 f) 256
      omega
    rw [hrec, nat_toUInt64_toNat]
    exact Reads.pure (TagN.mk flag v)
  simp only [h2, ↓reduceIte]
  by_cases h3 : v.toNat < tagNEnd3 f
  · simp only [h3, ↓reduceIte]
    have hp : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) < 2 ^ (8 - f) := by rcases hf with rfl | rfl <;> decide
    have hlt : (v.toNat - tagNEnd2 f).toUInt64.toNat < 2 ^ (8 * 2) := by
      have : v.toNat - tagNEnd2 f < 2 ^ 16 := by unfold tagNEnd3 at h3; omega
      rw [nat_toUInt64_toNat_of_lt (by omega)]; exact this
    refine (RoundTrips.u8 (tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2)))).seq ?_
    rw [hflagEq _ hp, (hhdr _ hp).2]
    have hcond : ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) < 2 ^ (8 - f - 1)) ∧
        ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2)) := by
      rcases hf with rfl | rfl <;> decide
    rw [ite_eq_right hcond.1, ite_eq_right hcond.2]
    have hc0 : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2) = 0 := by omega
    rw [hc0]; unfold getTagNWide; rw [ite_eq_left rfl]
    refine (u64Trimmed_roundTrips 2 _ (by decide) hlt).seq_pure ?_
    have hrec : tagNEnd2 f + (v.toNat - tagNEnd2 f).toUInt64.toNat = v.toNat := by
      rw [nat_toUInt64_toNat_of_lt (by omega)]; omega
    rw [hrec, nat_toUInt64_toNat]
    exact Reads.pure (TagN.mk flag v)
  simp only [h3, ↓reduceIte]
  by_cases h4 : v.toNat < tagNEnd4 f
  · simp only [h4, ↓reduceIte]
    have hp : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 1 < 2 ^ (8 - f) := by rcases hf with rfl | rfl <;> decide
    have hlt : (v.toNat - tagNEnd3 f).toUInt64.toNat < 2 ^ (8 * 3) := by
      have : v.toNat - tagNEnd3 f < 2 ^ 24 := by unfold tagNEnd4 at h4; omega
      rw [nat_toUInt64_toNat_of_lt (by omega)]; exact this
    refine (RoundTrips.u8 (tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 1))).seq ?_
    rw [hflagEq _ hp, (hhdr _ hp).2]
    have hcond : ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 1 < 2 ^ (8 - f - 1)) ∧
        ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 1 - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2)) := by
      rcases hf with rfl | rfl <;> decide
    rw [ite_eq_right hcond.1, ite_eq_right hcond.2]
    have hc1 : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 1 - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2) = 1 := by omega
    rw [hc1]; unfold getTagNWide; rw [ite_eq_right (by decide), ite_eq_left rfl]
    refine (u64Trimmed_roundTrips 3 _ (by decide) hlt).seq_pure ?_
    have hrec : tagNEnd3 f + (v.toNat - tagNEnd3 f).toUInt64.toNat = v.toNat := by
      rw [nat_toUInt64_toNat_of_lt (by omega)]; omega
    rw [hrec, nat_toUInt64_toNat]
    exact Reads.pure (TagN.mk flag v)
  simp only [h4, ↓reduceIte]
  by_cases h5 : v.toNat < tagNEnd5 f
  · simp only [h5, ↓reduceIte]
    have hp : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 2 < 2 ^ (8 - f) := by rcases hf with rfl | rfl <;> decide
    have hlt : (v.toNat - tagNEnd4 f).toUInt64.toNat < 2 ^ (8 * 4) := by
      have : v.toNat - tagNEnd4 f < 2 ^ 32 := by unfold tagNEnd5 at h5; omega
      rw [nat_toUInt64_toNat_of_lt (by omega)]; exact this
    refine (RoundTrips.u8 (tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 2))).seq ?_
    rw [hflagEq _ hp, (hhdr _ hp).2]
    have hcond : ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 2 < 2 ^ (8 - f - 1)) ∧
        ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 2 - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2)) := by
      rcases hf with rfl | rfl <;> decide
    rw [ite_eq_right hcond.1, ite_eq_right hcond.2]
    have hc2 : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 2 - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2) = 2 := by omega
    rw [hc2]; unfold getTagNWide; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    refine (u64Trimmed_roundTrips 4 _ (by decide) hlt).seq_pure ?_
    have hrec : tagNEnd4 f + (v.toNat - tagNEnd4 f).toUInt64.toNat = v.toNat := by
      rw [nat_toUInt64_toNat_of_lt (by omega)]; omega
    rw [hrec, nat_toUInt64_toNat]
    exact Reads.pure (TagN.mk flag v)
  simp only [h5, ↓reduceIte]
  have hp : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 3 < 2 ^ (8 - f) := by rcases hf with rfl | rfl <;> decide
  have hlt : (v.toNat - tagNEnd5 f).toUInt64.toNat < 2 ^ (8 * 8) := UInt64.toNat_lt _
  refine (RoundTrips.u8 (tagNHeader f flag (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 3))).seq ?_
  rw [hflagEq _ hp, (hhdr _ hp).2]
  have hcond : ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 3 < 2 ^ (8 - f - 1)) ∧
      ¬ (2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 3 - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2)) := by
    rcases hf with rfl | rfl <;> decide
  rw [ite_eq_right hcond.1, ite_eq_right hcond.2]
  have hc3 : 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2) + 3 - 2 ^ (8 - f - 1) - 2 ^ (8 - f - 2) = 3 := by omega
  rw [hc3]; unfold getTagNWide
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  refine (u64Trimmed_roundTrips 8 _ (by decide) hlt).seq_pure ?_
  have hrec : tagNEnd5 f + (v.toNat - tagNEnd5 f).toUInt64.toNat = v.toNat := by
    rw [nat_toUInt64_toNat_of_lt (by omega)]; omega
  rw [hrec, ite_eq_left hvlt, nat_toUInt64_toNat]
  exact Reads.pure (TagN.mk flag v)

private theorem RoundTrips.tag0 (n : UInt64) :
    RoundTrips (putTagN 0 0 n) getTagN0Value n :=
  (tagN_roundTrips 0 (Or.inl rfl) 0 n (by decide)).seq_pure (Reads.pure n)

private theorem RoundTrips.addr {a : Address} (h : a.hash.size = 64) :
    RoundTrips (Serialize.put a) Serialize.get a := by
  refine ⟨a.hash, putBytes_writes a.hash, ?_⟩
  change Reads (Address.mk <$> getBytes 64) a.hash a
  rw [← h]
  simpa using (getBytes_reads a.hash).map Address.mk

private theorem RoundTrips.optAddr {oa : Option Address} (h : ∀ a, oa = some a → a.hash.size = 64) :
    RoundTrips (putOptAddr oa) getOptAddr oa := by
  cases oa with
  | none =>
    unfold putOptAddr getOptAddr
    exact (RoundTrips.u8 0).seq_pure (Reads.pure none)
  | some a =>
    unfold putOptAddr getOptAddr
    refine (RoundTrips.u8 1).seq ?_
    exact (RoundTrips.addr (h a rfl)).seq_pure (Reads.pure (some a))

private theorem RoundTrips.boolField (b : Bool) :
    RoundTrips (putBoolField b) getBoolField b := by
  cases b with
  | false =>
    unfold putBoolField getBoolField
    exact (RoundTrips.u8 0).seq_pure (Reads.pure false)
  | true =>
    unfold putBoolField getBoolField
    exact (RoundTrips.u8 1).seq_pure (Reads.pure true)

private theorem RoundTrips.defKind (k : DefKind) :
    RoundTrips (putDefKind k) getDefKind k := by
  cases k <;> (unfold putDefKind getDefKind; exact (RoundTrips.u8 _).seq_pure (Reads.pure _))

private theorem RoundTrips.defSafety (s : DefinitionSafety) :
    RoundTrips (putDefSafety s) getDefSafety s := by
  cases s <;> (unfold putDefSafety getDefSafety; exact (RoundTrips.u8 _).seq_pure (Reads.pure _))

private theorem RoundTrips.quotKind (k : QuotKind) :
    RoundTrips (putQuotKind k) getQuotKind k := by
  cases k <;> (unfold putQuotKind getQuotKind; exact (RoundTrips.u8 _).seq_pure (Reads.pure _))

private theorem RoundTrips.defAsserts (a : DefAsserts) :
    RoundTrips (putDefAsserts a) getDefAsserts a := by
  unfold putDefAsserts getDefAsserts
  refine (RoundTrips.u8 a.toCode).seq ?_
  simp only [putDefAssertsExt, getDefAssertsExt, DefAsserts.toCode_ext]
  by_cases hx : (a.extCode != 0) = true
  · simp only [hx, ↓reduceIte]
    refine (RoundTrips.u8 a.extCode).seq_pure ?_
    simp only [DefAsserts.ofCodes?_toCode]
    exact Reads.pure a
  · simp only [hx]
    have he : a.extCode = 0 := by simpa [bne] using hx
    have hdec : DefAsserts.ofCodes? a.toCode 0 = some a := by
      rw [← he]; exact DefAsserts.ofCodes?_toCode a
    refine RoundTrips.seq_right (Reads.pure 0) ?_
    simp only [hdec]
    exact RoundTrips.pure a

private theorem RoundTrips.compilePolicy (p : CompilePolicy) :
    RoundTrips (CompilePolicy.put p) CompilePolicy.get p := by
  cases p <;> (unfold CompilePolicy.put CompilePolicy.get; exact (RoundTrips.u8 _).seq_pure (Reads.pure _))

private theorem requireMask_reads {mask : UInt64} {width : Nat} (h : mask.toNat < 2 ^ width) :
    Reads (requireMask mask width) ByteArray.empty () := by
  unfold requireMask
  simp [h]
  exact Reads.pure ()

/-- Handles intermediate `if let some a := o then p a` join points in `do` blocks. -/
private theorem RoundTrips.optThen {mask bit : UInt64} {p : α → PutM Unit} {g : GetM α}
    {k : Option α → GetM β} {pOpt rest : PutM Unit} {o : Option α} {v : β}
    (hp : pOpt = match o with | some a => (p a >>= fun _ => rest) | none => rest)
    (hbit : (mask &&& bit != 0) = o.isSome)
    (h : ∀ a, o = some a → RoundTrips (p a) g a)
    (hrest : RoundTrips rest (k o) v) :
    RoundTrips pOpt (getOpt mask bit g >>= k) v := by
  rw [hp]
  cases o with
  | none =>
    simp only [Option.isSome_none] at hbit
    unfold getOpt
    simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    exact RoundTrips.seq_right (Reads.pure none) hrest
  | some a =>
    simp only [Option.isSome_some] at hbit
    unfold getOpt
    simp only [hbit, ↓reduceIte]
    exact ((h a rfl).map some).seq hrest

/-- Handles the trailing `if let some a := o then p a` field before `pure result`. -/
private theorem RoundTrips.optLast {mask bit : UInt64} {p : α → PutM Unit} {g : GetM α}
    {k : Option α → GetM β} {pOpt : PutM Unit} {o : Option α} {v : β}
    (hp : pOpt = match o with | some a => p a | none => Pure.pure ())
    (hbit : (mask &&& bit != 0) = o.isSome)
    (h : ∀ a, o = some a → RoundTrips (p a) g a)
    (hret : Reads (k o) ByteArray.empty v) :
    RoundTrips pOpt (getOpt mask bit g >>= k) v := by
  rw [hp]
  cases o with
  | none =>
    simp only [Option.isSome_none] at hbit
    unfold getOpt
    simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ByteArray.empty, Writes.pure, by simpa using (Reads.pure none).bind hret⟩
  | some a =>
    simp only [Option.isSome_some] at hbit
    unfold getOpt
    simp only [hbit, ↓reduceIte]
    exact ((h a rfl).map some).seq_pure hret

private theorem computeMask_step (flags : List Bool) (mask : UInt64) (i : Nat)
    (hi : i + flags.length ≤ 16) (hmask : mask.toNat < 2 ^ i) :
    let res := flags.foldl (fun (st : UInt64 × UInt64) f =>
      (if f then st.1 ||| (1 <<< st.2) else st.1, st.2 + 1)) (mask, i.toUInt64)
    res.1.toNat < 2 ^ (i + flags.length) ∧
    (∀ k, k < i → res.1.toNat.testBit k = mask.toNat.testBit k) ∧
    (∀ (j : Nat) (hj : j < flags.length), res.1.toNat.testBit (i + j) = flags[j]) := by
  induction flags generalizing mask i with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    exact ⟨hmask, fun _ _ => trivial, fun _ hj => nomatch hj⟩
  | cons f fs ih =>
    simp only [List.foldl_cons, List.length_cons] at hi ⊢
    have hi64 : i < 64 := by omega
    have hpow64 : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hi64
    have hi_toNat : i.toUInt64.toNat = i := nat_toUInt64_toNat_of_lt (by omega)
    have hsucc_eq : i.toUInt64 + 1 = (i + 1).toUInt64 := by
      apply uint64_eq_of_toNat
      simp [UInt64.toNat_add, hi_toNat, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)]
    have hbit_self : ((1 : UInt64) <<< i.toUInt64).toNat = 2 ^ i := by
      simp [UInt64.toNat_shiftLeft, hi_toNat, Nat.mod_eq_of_lt hi64, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hpow64]
    let mask' : UInt64 := if f then mask ||| (1 <<< i.toUInt64) else mask
    have hmask'_lt : mask'.toNat < 2 ^ (i + 1) := by
      cases f
      · simp only [mask', Bool.false_eq_true, ↓reduceIte]
        have : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · simp only [mask', ↓reduceIte, UInt64.toNat_or, hbit_self]
        have hdisj : mask.toNat ||| 2 ^ i = mask.toNat + 2 ^ i := by
          rw [Nat.or_comm, ← Nat.one_mul (2 ^ i), ← Nat.shiftLeft_eq,
            ← Nat.shiftLeft_add_eq_or_of_lt hmask, Nat.add_comm]
        rw [hdisj, Nat.pow_succ]
        omega
    have hmask'_test : ∀ k, mask'.toNat.testBit k =
        if k = i then f else mask.toNat.testBit k := by
      intro k
      cases f
      · simp only [mask', Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k = i
        · subst hk; simp [Nat.testBit_lt_two_pow hmask]
        · simp [hk]
      · simp only [mask', ↓reduceIte, UInt64.toNat_or, hbit_self, Nat.testBit_or,
          Nat.testBit_two_pow]
        by_cases hk : k = i
        · subst hk; simp
        · have hne : i ≠ k := Ne.symm hk
          simp [hk, hne]
    rw [hsucc_eq]
    obtain ⟨hlt, hprev, hnext⟩ := ih mask' (i + 1) (by omega) hmask'_lt
    refine ⟨?_, ?_, ?_⟩
    · simpa [mask', show i + (fs.length + 1) = i + 1 + fs.length by omega] using hlt
    · intro k hk
      rw [hprev k (by omega), hmask'_test k, ite_eq_right (by omega)]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hprev i (by omega), hmask'_test i, ite_eq_left rfl]
      | succ j' =>
        have hidx : i + (j' + 1) = (i + 1) + j' := by omega
        rw [hidx]
        simpa [mask'] using hnext j' (by omega)

private theorem computeMask_eq_foldl (flags : List Bool) :
    computeMask flags =
      (flags.foldl (fun (st : UInt64 × UInt64) f =>
        (if f then st.1 ||| (1 <<< st.2) else st.1, st.2 + 1)) (0, 0)).1 := by
  have haux : ∀ (l : List Bool) (m₀ i₀ : UInt64),
      (Id.run do
        let mut mask : UInt64 := m₀
        let mut i : UInt64 := i₀
        for f in l do
          if f then mask := mask ||| (1 <<< i)
          i := i + 1
        return mask) =
      (l.foldl (fun (st : UInt64 × UInt64) f =>
        (if f then st.1 ||| (1 <<< st.2) else st.1, st.2 + 1)) (m₀, i₀)).1 := by
    intro l
    induction l with
    | nil => intro m₀ i₀; rfl
    | cons f fs ih =>
      intro m₀ i₀
      cases f
      · simpa [Id.run, List.forIn_cons, List.foldl_cons] using ih m₀ (i₀ + 1)
      · simpa [Id.run, List.forIn_cons, List.foldl_cons] using ih (m₀ ||| (1 <<< i₀)) (i₀ + 1)
  exact haux flags 0 0

private theorem computeMask_spec (flags : List Bool) (hlen : flags.length ≤ 16) :
    (computeMask flags).toNat < 2 ^ flags.length ∧
    ∀ (j : Nat) (hj : j < flags.length),
      ((computeMask flags &&& (1 <<< j.toUInt64)) != 0) = flags[j] := by
  rw [computeMask_eq_foldl]
  obtain ⟨hlt, _, hbits⟩ := computeMask_step flags 0 0 (by omega) (by decide)
  refine ⟨by simpa using hlt, fun j hj => ?_⟩
  have hj64 : j < 64 := by omega
  have hj_toNat : j.toUInt64.toNat = j := nat_toUInt64_toNat_of_lt (by omega)
  have hpow64 : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj64
  have hbit : ((1 : UInt64) <<< j.toUInt64).toNat = 2 ^ j := by
    simp [UInt64.toNat_shiftLeft, hj_toNat, Nat.mod_eq_of_lt hj64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hpow64]
  let m := (flags.foldl (fun (st : UInt64 × UInt64) f =>
      (if f then st.1 ||| (1 <<< st.2) else st.1, st.2 + 1)) (0, 0)).1
  have htb : m.toNat.testBit j = flags[j] := by
    simpa [m] using hbits j hj
  have hand : (m &&& (1 <<< j.toUInt64)).toNat = if m.toNat.testBit j then 2 ^ j else 0 := by
    rw [UInt64.toNat_and, hbit]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    cases hb : m.toNat.testBit j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      by_cases hjk : j = k
      · subst hjk; simp [hb]
      · simp [hjk]
    | true =>
      simp only [↓reduceIte, Nat.testBit_two_pow]
      by_cases hjk : j = k
      · subst hjk; simp [hb]
      · simp [hjk]
  rw [htb] at hand
  change (m &&& (1 <<< j.toUInt64) != 0) = flags[j]
  cases hf : flags[j]
  · rw [hf] at hand
    have hz : (m &&& (1 <<< j.toUInt64)) = 0 := uint64_eq_of_toNat hand
    simp [hz]
  · rw [hf] at hand
    have hpos : (m &&& (1 <<< j.toUInt64)).toNat > 0 := by
      rw [hand]; exact Nat.two_pow_pos j
    have hne : (m &&& (1 <<< j.toUInt64)) ≠ 0 := fun h => by
      rw [h] at hpos; exact Nat.lt_irrefl 0 hpos
    simp [bne_iff_ne, hne]

private theorem computeMask_bit {flags : List Bool} (hlen : flags.length ≤ 16)
    (j : Nat) (hj : j < flags.length) (bit : UInt64)
    (hbit : (1 : UInt64) <<< j.toUInt64 = bit) :
    ((computeMask flags &&& bit) != 0) = flags[j] := by
  rw [← hbit]
  exact (computeMask_spec flags hlen).2 j hj

private def listBytes (enc : α → ByteArray) : List α → ByteArray
  | [] => ByteArray.empty
  | x :: xs => enc x ++ listBytes enc xs

private theorem rangeForIn_reads (enc : α → ByteArray) (P : α → Prop)
    (body : Nat → Array α → GetM (ForInStep (Array α)))
    (hbody : ∀ x, P x → ∀ k acc, Reads (body k acc) (enc x) (.yield (acc.push x)))
    (start : Nat) (acc : Array α) (xs : List α) (hP : ∀ x ∈ xs, P x) :
    Reads (forIn (List.range' start xs.length) acc body) (listBytes enc xs) (acc ++ xs.toArray) := by
  induction xs generalizing start acc with
  | nil =>
    simpa [listBytes] using Reads.pure acc
  | cons x xs ih =>
    simp only [List.length_cons, List.range'_succ, List.forIn_cons, listBytes]
    have hhead := hbody x (hP x (by simp)) start acc
    have htail := ih (start + 1) (acc.push x) (fun y hy => hP y (by simp [hy]))
    have hacc : acc ++ (x :: xs).toArray = acc.push x ++ xs.toArray := by simp
    rw [hacc]
    exact hhead.bind htail

private theorem arrayPut_writes (p : α → PutM Unit) (enc : α → ByteArray) (P : α → Prop)
    (xs : Array α) (hP : ∀ x ∈ xs.toList, P x) (hw : ∀ x, P x → Writes (p x) (enc x)) :
    Writes (do for x in xs do p x) (listBytes enc xs.toList) := by
  have heq : (do for x in xs do p x) = xs.toList.foldlM (fun _ x => p x) () := by
    rw [← Array.forIn_toList]; simp
  rw [heq]
  generalize hl : xs.toList = l at hP ⊢
  clear heq hl xs
  induction l with
  | nil => simpa [listBytes] using Writes.pure
  | cons x xs ih =>
    have hh := hw x (hP x (by simp))
    have ht := ih (fun y hy => hP y (by simp [hy]))
    simpa [listBytes] using hh.bind ht

private theorem forIn_range_eq_list (n : Nat) (init : σ) (f : Nat → σ → GetM (ForInStep σ)) :
    forIn [:n] init f = forIn (List.range' 0 n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp

private theorem roundTrips_array {p : α → PutM Unit} {g : GetM α} {P : α → Prop}
    (xs : Array α) (hsize : xs.size < UInt64.size)
    (hElem : ∀ x ∈ xs.toList, P x)
    (hRT : ∀ x, P x → RoundTrips (p x) g x) :
    ∃ bs, Writes (do for x in xs do p x) bs ∧
      Reads (do
        let mut acc := #[]
        for _ in [:xs.size.toUInt64.toNat] do acc := acc.push (← g)
        return acc) bs xs := by
  classical
  have hEx : ∀ x, ∃ bs, P x → Writes (p x) bs ∧ Reads g bs x := fun x =>
    if hx : P x then
      let ⟨bs, hw, hr⟩ := hRT x hx
      ⟨bs, fun _ => ⟨hw, hr⟩⟩
    else ⟨ByteArray.empty, fun h => absurd h hx⟩
  let enc : α → ByteArray := fun x => Classical.choose (hEx x)
  have hEnc : ∀ x, P x → Writes (p x) (enc x) ∧ Reads g (enc x) x :=
    fun x => Classical.choose_spec (hEx x)
  refine ⟨listBytes enc xs.toList, ?_, ?_⟩
  · exact arrayPut_writes p enc P xs hElem (fun x hx => (hEnc x hx).1)
  · rw [nat_toUInt64_toNat_of_lt hsize]
    have hr := rangeForIn_reads enc P
      (fun _ s => do let v ← g; pure (ForInStep.yield (s.push v)))
      (fun x hx _ acc => by
        simpa using (hEnc x hx).2.bind (k := fun v => pure (ForInStep.yield (acc.push v))) (Reads.pure (ForInStep.yield (acc.push x))))
      0 #[] xs.toList hElem
    have hfor : (do
        let mut acc := #[]
        for _ in [:xs.size] do acc := acc.push (← g)
        return acc) =
      (forIn (List.range' 0 xs.toList.length) #[] fun _ s => do let v ← g; pure (.yield (s.push v))) := by
      simp only [forIn_range_eq_list, Array.length_toList, bind_pure]
    rw [hfor]
    simpa [Array.toArray_toList] using hr

set_option maxHeartbeats 400000 in
private theorem revealFieldModes_roundTrips (ms : Array FieldMode) (hsize : ms.size < UInt64.size) :
    RoundTrips (putRevealFieldModes ms) getRevealFieldModes ms := by
  have hLen : ∀ l : List FieldMode,
      (listBytes (fun m => [m.toCode].toByteArray) l).size = l.length := by
    intro l
    induction l with
    | nil => simp [listBytes]
    | cons m l ih => simp [listBytes, ByteArray.size_append, ih]; omega
  let bs := listBytes (fun m => [m.toCode].toByteArray) ms.toList
  have hwArr : Writes (do for m in ms do putU8 m.toCode) bs :=
    arrayPut_writes (fun m : FieldMode => putU8 m.toCode)
      (fun m => [m.toCode].toByteArray) (fun _ => True) ms
      (fun _ _ => trivial) (fun m _ => putU8_writes m.toCode)
  let body : Nat → Array FieldMode → GetM (ForInStep (Array FieldMode)) := fun _ s =>
    getU8 >>= fun b =>
      match FieldMode.ofCode? b with
      | some m => pure (ForInStep.yield (s.push m))
      | none => (fun (_ : PUnit) => ForInStep.yield s) <$> throw s!"getRevealFieldModes: invalid field mode {b}"
  have hBody : ∀ (m : FieldMode), True → ∀ k acc,
      Reads (body k acc) [m.toCode].toByteArray (ForInStep.yield (acc.push m)) := fun m _ k acc => by
    dsimp only [body]
    have h1 := (getU8_reads m.toCode).bind
      (k := fun b => match FieldMode.ofCode? b with
        | some m => pure (ForInStep.yield (acc.push m))
        | none => (fun (_ : PUnit) => ForInStep.yield acc) <$> throw s!"getRevealFieldModes: invalid field mode {b}")
      (by simp only [FieldMode.ofCode?_toCode]; exact Reads.pure (ForInStep.yield (acc.push m)))
    rw [ByteArray.append_empty] at h1
    exact h1
  have hrLoop : Reads (forIn (List.range' 0 ms.toList.length) #[] body) bs ms := by
    simpa [bs, Array.toArray_toList] using
      rangeForIn_reads (fun m => [m.toCode].toByteArray) (fun _ => True) body hBody 0 #[] ms.toList (fun _ _ => trivial)
  refine (RoundTrips.tag0 ms.size.toUInt64).seq ?_
  refine ⟨bs, hwArr, ?_⟩
  intro before after
  have hcount : ms.size.toUInt64.toNat = ms.size := nat_toUInt64_toNat_of_lt hsize
  have hbsSize : bs.size = ms.size := hLen ms.toList
  have hcheck : ¬ (ms.size.toUInt64.toNat > (before ++ bs ++ after).size - before.size) := by
    simp only [ByteArray.size_append, hcount, hbsSize]; omega
  change (EStateM.bind EStateM.get _) _ = _
  simp only [EStateM.bind, EStateM.get, ite_eq_right hcheck]
  rw [hcount]
  have hstep : (do
      let mut modes := Array.mkEmpty ms.size
      for _ in [:ms.size] do
        let b ← getU8
        match FieldMode.ofCode? b with
        | some m => modes := modes.push m
        | none => throw s!"getRevealFieldModes: invalid field mode {b}"
      return modes) = forIn (List.range' 0 ms.toList.length) #[] body := by
    rw [Array.mkEmpty_eq]
    change (forIn [:ms.size] #[] body >>= fun s => pure s) = _
    rw [forIn_range_eq_list, bind_pure]
    rfl
  exact (congrFun hstep _).trans (hrLoop before after)

private theorem revealCtor_roundTrips (info : RevealConstructorInfo) (h : info.WF) :
    RoundTrips (RevealConstructorInfo.put info) RevealConstructorInfo.get info := by
  unfold RevealConstructorInfo.put RevealConstructorInfo.get
  let flags := [info.isUnsafe.isSome, info.lvls.isSome, info.cidx.isSome, info.params.isSome, info.fields.isSome, info.typ.isSome, info.fieldModes.isSome]
  obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
  have h0 : (computeMask flags &&& 1 != 0) = info.isUnsafe.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
  have h1 : (computeMask flags &&& 2 != 0) = info.lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
  have h2 : (computeMask flags &&& 4 != 0) = info.cidx.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
  have h3 : (computeMask flags &&& 8 != 0) = info.params.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 3 (by dsimp [flags]; decide) _ rfl
  have h4 : (computeMask flags &&& 16 != 0) = info.fields.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 4 (by dsimp [flags]; decide) _ rfl
  have h5 : (computeMask flags &&& 32 != 0) = info.typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 5 (by dsimp [flags]; decide) _ rfl
  have h6 : (computeMask flags &&& 64 != 0) = info.fieldModes.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 6 (by dsimp [flags]; decide) _ rfl
  refine (tagN_roundTrips 0 (Or.inl rfl) 0 (computeMask flags) (by decide)).seq ?_
  refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
  refine RoundTrips.optThen (by cases info.isUnsafe <;> rfl) h0 (fun b _ => RoundTrips.boolField b) ?_
  refine RoundTrips.optThen (by cases info.lvls <;> rfl) h1 (fun n _ => RoundTrips.tag0 n) ?_
  refine RoundTrips.optThen (by cases info.cidx <;> rfl) h2 (fun n _ => RoundTrips.tag0 n) ?_
  refine RoundTrips.optThen (by cases info.params <;> rfl) h3 (fun n _ => RoundTrips.tag0 n) ?_
  refine RoundTrips.optThen (by cases info.fields <;> rfl) h4 (fun n _ => RoundTrips.tag0 n) ?_
  refine RoundTrips.optThen (by cases info.typ <;> rfl) h5 (fun a ha => RoundTrips.addr (h.1 a ha)) ?_
  refine RoundTrips.optLast (by cases info.fieldModes <;> rfl) h6 (fun ms hms => revealFieldModes_roundTrips ms (h.2 ms hms)) ?_
  exact Reads.pure info

private theorem revealRule_roundTrips (rule : RevealRecursorRule) (h : rule.WF) :
    RoundTrips (RevealRecursorRule.put rule) RevealRecursorRule.get rule := by
  unfold RevealRecursorRule.put RevealRecursorRule.get
  refine (RoundTrips.tag0 rule.ruleIdx).seq ?_
  refine (RoundTrips.tag0 rule.fields).seq ?_
  refine (RoundTrips.addr h).seq_pure ?_
  exact Reads.pure rule

private theorem rules_roundTrips (rs : Array RevealRecursorRule)
    (hsize : rs.size < UInt64.size) (hElem : ∀ r ∈ rs.toList, r.WF) :
    RoundTrips (putRules rs) getRules rs := by
  unfold putRules getRules
  refine (RoundTrips.tag0 rs.size.toUInt64).seq ?_
  exact roundTrips_array rs hsize hElem revealRule_roundTrips

private theorem roundTrips_pair_array {p₁ : α → PutM Unit} {p₂ : β → PutM Unit}
    {g₁ : GetM α} {g₂ : GetM β} {P : α × β → Prop}
    (xs : Array (α × β)) (hsize : xs.size < UInt64.size)
    (hElem : ∀ x ∈ xs.toList, P x)
    (hRT₁ : ∀ a, RoundTrips (p₁ a) g₁ a)
    (hRT₂ : ∀ a b, P (a, b) → RoundTrips (p₂ b) g₂ b) :
    ∃ bs,
      Writes (do for (a, b) in xs do p₁ a; p₂ b) bs ∧
      Reads (do
        let mut acc := #[]
        for _ in [:xs.size.toUInt64.toNat] do
          let a ← g₁
          let b ← g₂
          acc := acc.push (a, b)
        return acc) bs xs := by
  classical
  have hEx : ∀ x : α × β, ∃ bs, P x →
      Writes (do p₁ x.1; p₂ x.2) bs ∧
      (∀ acc : Array (α × β), Reads (do let a ← g₁; let b ← g₂; pure (ForInStep.yield (acc.push (a, b)))) bs (ForInStep.yield (acc.push x))) := by
    intro ⟨a, b⟩
    if hx : P (a, b) then
      obtain ⟨bs₁, hw₁, hr₁⟩ := hRT₁ a
      obtain ⟨bs₂, hw₂, hr₂⟩ := hRT₂ a b hx
      refine ⟨bs₁ ++ bs₂, fun _ => ⟨hw₁.bind hw₂, fun acc => ?_⟩⟩
      have h2 : Reads (do let b' ← g₂; pure (ForInStep.yield (acc.push (a, b')))) bs₂ (ForInStep.yield (acc.push (a, b))) := by
        simpa using hr₂.bind (k := fun b' => pure (ForInStep.yield (acc.push (a, b')))) (Reads.pure (ForInStep.yield (acc.push (a, b))))
      exact hr₁.bind h2
    else
      exact ⟨ByteArray.empty, fun h => absurd h hx⟩
  let enc : α × β → ByteArray := fun x => Classical.choose (hEx x)
  have hEnc := fun x => Classical.choose_spec (hEx x)
  refine ⟨listBytes enc xs.toList, ?_, ?_⟩
  · have hw := arrayPut_writes (fun x : α × β => do p₁ x.1; p₂ x.2) enc P xs hElem (fun x hx => (hEnc x hx).1)
    have hpeq : (do for (a, b) in xs do p₁ a; p₂ b) = (do for x in xs do p₁ x.1; p₂ x.2) := rfl
    rw [hpeq]
    exact hw
  · rw [nat_toUInt64_toNat_of_lt hsize]
    have hr := rangeForIn_reads enc P
      (fun _ s => do let a ← g₁; let b ← g₂; pure (.yield (s.push (a, b))))
      (fun x hx _ acc => (hEnc x hx).2 acc)
      0 #[] xs.toList hElem
    have hfor : (do
        let mut acc := #[]
        for _ in [:xs.size] do
          let a ← g₁
          let b ← g₂
          acc := acc.push (a, b)
        return acc) =
      forIn (List.range' 0 xs.toList.length) #[] (fun _ s => do let a ← g₁; let b ← g₂; pure (.yield (s.push (a, b)))) := by
      simp only [forIn_range_eq_list, Array.length_toList, bind_pure]
    rw [hfor]
    simpa [Array.toArray_toList] using hr

private theorem ctors_roundTrips (cs : Array (UInt64 × RevealConstructorInfo))
    (hsize : cs.size < UInt64.size) (hElem : ∀ p ∈ cs.toList, p.2.WF) :
    RoundTrips (putCtors cs) getCtors cs := by
  unfold putCtors getCtors
  refine (RoundTrips.tag0 cs.size.toUInt64).seq ?_
  exact roundTrips_pair_array cs hsize hElem RoundTrips.tag0 (fun _ info h => revealCtor_roundTrips info h)

private theorem revealMut_roundTrips (info : RevealMutConstInfo) (h : info.WF) :
    RoundTrips (RevealMutConstInfo.put info) RevealMutConstInfo.get info := by
  cases info with
  | defn kind safety lvls typ value asserts =>
    unfold RevealMutConstInfo.put RevealMutConstInfo.get
    let flags := [kind.isSome, safety.isSome, lvls.isSome, typ.isSome, value.isSome, asserts.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = kind.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = safety.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    have h3 : (computeMask flags &&& 8 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 3 (by dsimp [flags]; decide) _ rfl
    have h4 : (computeMask flags &&& 16 != 0) = value.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 4 (by dsimp [flags]; decide) _ rfl
    have h5 : (computeMask flags &&& 32 != 0) = asserts.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 5 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 0).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases kind <;> rfl) h0 (fun k _ => RoundTrips.defKind k) ?_
    refine RoundTrips.optThen (by cases safety <;> rfl) h1 (fun s _ => RoundTrips.defSafety s) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h2 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases typ <;> rfl) h3 (fun a ha => RoundTrips.addr (h.1 a ha)) ?_
    refine RoundTrips.optThen (by cases value <;> rfl) h4 (fun a ha => RoundTrips.addr (h.2 a ha)) ?_
    refine RoundTrips.optLast (by cases asserts <;> rfl) h5 (fun a _ => RoundTrips.defAsserts a) ?_
    exact Reads.pure _
  | indc isUnsafe lvls params indices typ ctors =>
    unfold RevealMutConstInfo.put RevealMutConstInfo.get
    let flags := [isUnsafe.isSome, lvls.isSome, params.isSome, indices.isSome, typ.isSome, ctors.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = isUnsafe.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = params.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    have h3 : (computeMask flags &&& 8 != 0) = indices.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 3 (by dsimp [flags]; decide) _ rfl
    have h4 : (computeMask flags &&& 16 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 4 (by dsimp [flags]; decide) _ rfl
    have h5 : (computeMask flags &&& 32 != 0) = ctors.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 5 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 1).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases isUnsafe <;> rfl) h0 (fun b _ => RoundTrips.boolField b) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h1 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases params <;> rfl) h2 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases indices <;> rfl) h3 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases typ <;> rfl) h4 (fun a ha => RoundTrips.addr (h.1 a ha)) ?_
    refine RoundTrips.optLast (by cases ctors <;> rfl) h5 (fun cs hcs => ctors_roundTrips cs (h.2 cs hcs).1 (h.2 cs hcs).2) ?_
    exact Reads.pure _
  | recr k isUnsafe lvls params indices motives minors typ rules =>
    unfold RevealMutConstInfo.put RevealMutConstInfo.get
    let flags := [k.isSome, isUnsafe.isSome, lvls.isSome, params.isSome, indices.isSome, motives.isSome, minors.isSome, typ.isSome, rules.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = k.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = isUnsafe.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    have h3 : (computeMask flags &&& 8 != 0) = params.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 3 (by dsimp [flags]; decide) _ rfl
    have h4 : (computeMask flags &&& 16 != 0) = indices.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 4 (by dsimp [flags]; decide) _ rfl
    have h5 : (computeMask flags &&& 32 != 0) = motives.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 5 (by dsimp [flags]; decide) _ rfl
    have h6 : (computeMask flags &&& 64 != 0) = minors.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 6 (by dsimp [flags]; decide) _ rfl
    have h7 : (computeMask flags &&& 128 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 7 (by dsimp [flags]; decide) _ rfl
    have h8 : (computeMask flags &&& 256 != 0) = rules.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 8 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 2).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases k <;> rfl) h0 (fun b _ => RoundTrips.boolField b) ?_
    refine RoundTrips.optThen (by cases isUnsafe <;> rfl) h1 (fun b _ => RoundTrips.boolField b) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h2 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases params <;> rfl) h3 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases indices <;> rfl) h4 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases motives <;> rfl) h5 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases minors <;> rfl) h6 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases typ <;> rfl) h7 (fun a ha => RoundTrips.addr (h.1 a ha)) ?_
    refine RoundTrips.optLast (by cases rules <;> rfl) h8 (fun rs hrs => rules_roundTrips rs (h.2 rs hrs).1 (h.2 rs hrs).2) ?_
    exact Reads.pure _

private theorem revealConst_roundTrips (info : RevealConstantInfo) (h : info.WF) :
    RoundTrips (RevealConstantInfo.put info) RevealConstantInfo.get info := by
  cases info with
  | defn kind safety lvls typ value asserts =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [kind.isSome, safety.isSome, lvls.isSome, typ.isSome, value.isSome, asserts.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = kind.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = safety.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    have h3 : (computeMask flags &&& 8 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 3 (by dsimp [flags]; decide) _ rfl
    have h4 : (computeMask flags &&& 16 != 0) = value.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 4 (by dsimp [flags]; decide) _ rfl
    have h5 : (computeMask flags &&& 32 != 0) = asserts.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 5 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 0).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases kind <;> rfl) h0 (fun k _ => RoundTrips.defKind k) ?_
    refine RoundTrips.optThen (by cases safety <;> rfl) h1 (fun s _ => RoundTrips.defSafety s) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h2 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases typ <;> rfl) h3 (fun a ha => RoundTrips.addr (h.1 a ha)) ?_
    refine RoundTrips.optThen (by cases value <;> rfl) h4 (fun a ha => RoundTrips.addr (h.2 a ha)) ?_
    refine RoundTrips.optLast (by cases asserts <;> rfl) h5 (fun a _ => RoundTrips.defAsserts a) ?_
    exact Reads.pure _
  | recr k isUnsafe lvls params indices motives minors typ rules =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [k.isSome, isUnsafe.isSome, lvls.isSome, params.isSome, indices.isSome, motives.isSome, minors.isSome, typ.isSome, rules.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = k.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = isUnsafe.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    have h3 : (computeMask flags &&& 8 != 0) = params.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 3 (by dsimp [flags]; decide) _ rfl
    have h4 : (computeMask flags &&& 16 != 0) = indices.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 4 (by dsimp [flags]; decide) _ rfl
    have h5 : (computeMask flags &&& 32 != 0) = motives.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 5 (by dsimp [flags]; decide) _ rfl
    have h6 : (computeMask flags &&& 64 != 0) = minors.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 6 (by dsimp [flags]; decide) _ rfl
    have h7 : (computeMask flags &&& 128 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 7 (by dsimp [flags]; decide) _ rfl
    have h8 : (computeMask flags &&& 256 != 0) = rules.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 8 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 1).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases k <;> rfl) h0 (fun b _ => RoundTrips.boolField b) ?_
    refine RoundTrips.optThen (by cases isUnsafe <;> rfl) h1 (fun b _ => RoundTrips.boolField b) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h2 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases params <;> rfl) h3 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases indices <;> rfl) h4 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases motives <;> rfl) h5 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases minors <;> rfl) h6 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases typ <;> rfl) h7 (fun a ha => RoundTrips.addr (h.1 a ha)) ?_
    refine RoundTrips.optLast (by cases rules <;> rfl) h8 (fun rs hrs => rules_roundTrips rs (h.2 rs hrs).1 (h.2 rs hrs).2) ?_
    exact Reads.pure _
  | axio isUnsafe lvls typ =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [isUnsafe.isSome, lvls.isSome, typ.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = isUnsafe.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 2).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases isUnsafe <;> rfl) h0 (fun b _ => RoundTrips.boolField b) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h1 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optLast (by cases typ <;> rfl) h2 (fun a ha => RoundTrips.addr (h a ha)) ?_
    exact Reads.pure _
  | quot kind lvls typ =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [kind.isSome, lvls.isSome, typ.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = kind.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = lvls.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = typ.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 3).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases kind <;> rfl) h0 (fun k _ => RoundTrips.quotKind k) ?_
    refine RoundTrips.optThen (by cases lvls <;> rfl) h1 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optLast (by cases typ <;> rfl) h2 (fun a ha => RoundTrips.addr (h a ha)) ?_
    exact Reads.pure _
  | cPrj idx cidx block =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [idx.isSome, cidx.isSome, block.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = idx.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = cidx.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    have h2 : (computeMask flags &&& 4 != 0) = block.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 2 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 4).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases idx <;> rfl) h0 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optThen (by cases cidx <;> rfl) h1 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optLast (by cases block <;> rfl) h2 (fun a ha => RoundTrips.addr (h a ha)) ?_
    exact Reads.pure _
  | rPrj idx block =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [idx.isSome, block.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = idx.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = block.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 5).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases idx <;> rfl) h0 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optLast (by cases block <;> rfl) h1 (fun a ha => RoundTrips.addr (h a ha)) ?_
    exact Reads.pure _
  | iPrj idx block =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [idx.isSome, block.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = idx.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = block.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 6).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases idx <;> rfl) h0 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optLast (by cases block <;> rfl) h1 (fun a ha => RoundTrips.addr (h a ha)) ?_
    exact Reads.pure _
  | dPrj idx block =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    let flags := [idx.isSome, block.isSome]
    obtain ⟨hmaskLt, _⟩ := computeMask_spec flags (by dsimp [flags]; decide)
    have h0 : (computeMask flags &&& 1 != 0) = idx.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 0 (by dsimp [flags]; decide) _ rfl
    have h1 : (computeMask flags &&& 2 != 0) = block.isSome := computeMask_bit (flags := flags) (by dsimp [flags]; decide) 1 (by dsimp [flags]; decide) _ rfl
    refine (RoundTrips.u8 7).seq ?_
    refine (RoundTrips.tag0 (computeMask flags)).seq ?_
    refine RoundTrips.seq_right (requireMask_reads hmaskLt) ?_
    refine RoundTrips.optThen (by cases idx <;> rfl) h0 (fun n _ => RoundTrips.tag0 n) ?_
    refine RoundTrips.optLast (by cases block <;> rfl) h1 (fun a ha => RoundTrips.addr (h a ha)) ?_
    exact Reads.pure _
  | muts components =>
    unfold RevealConstantInfo.put RevealConstantInfo.get
    dsimp only
    refine (RoundTrips.u8 8).seq ?_
    by_cases hemp : components.isEmpty
    · have hnil : components = #[] := Array.isEmpty_iff.mp hemp
      subst hnil
      simp only [Array.isEmpty_empty, ↓reduceIte]
      refine (RoundTrips.tag0 0).seq ?_
      refine RoundTrips.seq_right (requireMask_reads (by decide)) ?_
      simpa using RoundTrips.pure (RevealConstantInfo.muts #[])
    · simp only [hemp, ↓reduceIte, Bool.not_false]
      refine (RoundTrips.tag0 1).seq ?_
      refine RoundTrips.seq_right (requireMask_reads (by decide)) ?_
      refine (RoundTrips.tag0 components.size.toUInt64).seq ?_
      have hne : components.size.toUInt64 ≠ 0 := by
        intro hz
        have hs := nat_toUInt64_toNat_of_lt (n := components.size) h.1
        rw [hz] at hs
        exact hemp (by simp [Array.isEmpty, ← hs])
      simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨bs, hw, hr⟩ := roundTrips_pair_array components h.1 h.2 RoundTrips.tag0 (fun _ info hw => revealMut_roundTrips info hw)
      exact ⟨bs, hw, by simpa using hr.bind (k := fun cs => pure (RevealConstantInfo.muts cs)) (Reads.pure (RevealConstantInfo.muts components))⟩

private theorem compileClaim_roundTrips (cc : CompileClaim) (h : cc.WF) :
    RoundTrips (CompileClaim.put cc) CompileClaim.get cc := by
  unfold CompileClaim.put CompileClaim.get
  refine (RoundTrips.addr h.1).seq ?_
  cases hrole : cc.roleTable with
  | none =>
    dsimp only
    refine (RoundTrips.u8 0).seq ?_
    refine RoundTrips.seq_right (Reads.pure none) ?_
    refine (RoundTrips.addr h.2.2.1).seq ?_
    refine (RoundTrips.compilePolicy cc.policy).seq ?_
    refine (RoundTrips.tag0 cc.abiArity).seq ?_
    refine (RoundTrips.addr h.2.2.2).seq_pure ?_
    cases cc; simp at hrole; subst hrole; exact Reads.pure _
  | some a =>
    dsimp only
    refine (RoundTrips.u8 1).seq ?_
    refine ((RoundTrips.addr (h.2.1 a hrole)).map some).seq ?_
    refine (RoundTrips.addr h.2.2.1).seq ?_
    refine (RoundTrips.compilePolicy cc.policy).seq ?_
    refine (RoundTrips.tag0 cc.abiArity).seq ?_
    refine (RoundTrips.addr h.2.2.2).seq_pure ?_
    cases cc; simp at hrole; subst hrole; exact Reads.pure _

private theorem context_roundTrips (ctx : ClaimContext) (h : ctx.WF) :
    RoundTrips (putContext ctx) getContext
      { spec := ctx.spec, binding := ctx.binding, axioms := ctx.axioms } := by
  unfold putContext getContext
  refine (RoundTrips.addr h.1).seq ?_
  refine (RoundTrips.addr h.2.1).seq ?_
  refine (RoundTrips.optAddr h.2.2).seq_pure ?_
  exact Reads.pure _

private theorem elabFlags_bits (sp imp stx exp fc : Bool) :
    let f : UInt8 :=
      (if sp then Ixon.ElabClaim.FLAG_SEED_PRELUDE else 0) |||
      (if imp then Ixon.ElabClaim.FLAG_HAS_IMPORTS else 0) |||
      (if stx then Ixon.ElabClaim.FLAG_HAS_SYNTAX else 0) |||
      (if exp then Ixon.ElabClaim.FLAG_HAS_EXPORTS else 0) |||
      (if fc then Ixon.ElabClaim.FLAG_FULL_COMPILER else 0)
    ((f &&& 0xE0) != 0) = false ∧
    ((f &&& Ixon.ElabClaim.FLAG_SEED_PRELUDE) != 0) = sp ∧
    ((f &&& Ixon.ElabClaim.FLAG_HAS_IMPORTS) != 0) = imp ∧
    ((f &&& Ixon.ElabClaim.FLAG_HAS_SYNTAX) != 0) = stx ∧
    ((f &&& Ixon.ElabClaim.FLAG_HAS_EXPORTS) != 0) = exp ∧
    ((f &&& Ixon.ElabClaim.FLAG_FULL_COMPILER) != 0) = fc := by
  cases sp <;> cases imp <;> cases stx <;> cases exp <;> cases fc <;> decide

private theorem elabPayload_roundTrips (ec : Ixon.ElabClaim) (h : ec.WF) :
    RoundTrips (putElabPayload ec) getElabPayload ec := by
  rcases ec with ⟨kind, sp, fc, src, out, imp, stx, exp⟩
  obtain ⟨hfc, hsrc, hout, himp, hstx, hexp⟩ := h
  unfold putElabPayload getElabPayload Ixon.ElabClaim.flagsByte
  dsimp only
  have hbits := elabFlags_bits sp imp.isSome stx.isSome exp.isSome fc
  dsimp only at hbits
  obtain ⟨hres, hsp, himpb, hstxb, hexpb, hfcb⟩ := hbits
  have hfcOk : (fc && (kind == .parseOnly || kind == .alphaEnv)) = false := by
    cases fc with
    | false => rfl
    | true =>
      have ⟨h1, h2⟩ := hfc rfl
      cases kind with
      | parseOnly => exact absurd rfl h1
      | alphaEnv => exact absurd rfl h2
      | ixonEnv => rfl
      | singleConst => rfl
  refine (RoundTrips.u8 kind.toU8).seq ?_
  rw [Ixon.ElabOutputKind.ofU8?_toU8]
  dsimp only
  refine (RoundTrips.u8 _).seq ?_
  rw [hres, hfcb, hfcOk, himpb, hstxb, hexpb, hsp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (RoundTrips.addr hsrc).seq ?_
  refine (RoundTrips.addr hout).seq ?_
  have rOpt : ∀ (o : Option Address) (_ : ∀ a, o = some a → a.hash.size = 64),
      RoundTrips (putFlagOptAddr o) (getFlagOptAddr o.isSome) o := by
    intro o ho
    cases o with
    | none => exact RoundTrips.pure none
    | some a =>
      unfold putFlagOptAddr getFlagOptAddr
      simp only [Option.isSome_some, ↓reduceIte]
      exact (RoundTrips.addr (ho a rfl)).map some
  refine (rOpt imp himp).seq ?_
  refine (rOpt stx hstx).seq ?_
  refine (rOpt exp hexp).seq_pure ?_
  exact Reads.pure _

private theorem scope_roundTrips (c : Claim) :
    RoundTrips (putScope (validatorOf c)) (getScope (variantOf c)) (validatorOf c) := by
  unfold putScope getScope
  refine (RoundTrips.u8 Ixon.Env.OBJECT_FORMAT).seq ?_
  have hfmt : (Ixon.Env.OBJECT_FORMAT == Ixon.Env.OBJECT_FORMAT) = true := BEq.rfl
  simp only [hfmt, ↓reduceIte]
  refine (RoundTrips.u8 (validatorOf c)).seq_pure ?_
  cases c with
  | check ctx _ _ =>
    cases h : ctx.bindingAssumed <;>
      (simp only [validatorOf, variantOf, validatorForVariant, variantMayAssume, h,
        Bool.false_eq_true, ↓reduceIte, BEq.rfl,
        VALIDATOR_ERASED_LEAN, VALIDATOR_ERASED_LEAN_ASSUMED, VARIANT_CHECK_CLAIM];
       try (rw [ite_eq_right (by decide)]);
       exact Reads.pure _)
  | checkEnv ctx _ _ =>
    cases hl : ctx.literalClass <;> cases hb : ctx.bindingAssumed <;>
      (simp only [validatorOf, variantOf, validatorForVariant, variantMayAssume, hl, hb,
        Bool.false_eq_true, ↓reduceIte, BEq.rfl, Bool.and_self,
        VALIDATOR_ERASED_LEAN, VALIDATOR_ERASED_LEAN_ASSUMED, VALIDATOR_ERASED_LEAN_CLASS,
        VARIANT_CHECK_ENV_CLAIM];
       repeat (rw [ite_eq_right (by decide)]);
       exact Reads.pure _)
  | eval _ _ _ _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _
  | reveal _ _ _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _
  | contains _ _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _
  | catalog _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _
  | binding _ _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _
  | compile _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _
  | «elab» _ =>
    simp only [validatorOf, variantOf, validatorForVariant, BEq.rfl, ↓reduceIte]
    exact Reads.pure _

private theorem put_get_roundTrips (c : Claim) (hwf : c.WF) :
    RoundTrips (put c) get c := by
  unfold put get
  refine (tagN_roundTrips 4 (Or.inr rfl) FLAG_CLAIM (variantOf c) (by decide)).seq ?_
  have hflag : (FLAG_CLAIM != FLAG_CLAIM) = false := by decide
  have hret : (variantOf c == VARIANT_RESOURCE_CLAIM_RETIRED) = false := by
    cases c <;> simp [variantOf, VARIANT_RESOURCE_CLAIM_RETIRED,
      VARIANT_EVAL_CLAIM, VARIANT_CHECK_CLAIM, VARIANT_CHECK_ENV_CLAIM,
      VARIANT_REVEAL_CLAIM, VARIANT_CONTAINS_CLAIM, VARIANT_CATALOG_CLAIM,
      VARIANT_BINDING_CLAIM, VARIANT_COMPILE_CLAIM, VARIANT_ELAB_CLAIM]
  simp only [hflag, hret, Bool.false_eq_true, ↓reduceIte]
  refine (scope_roundTrips c).seq ?_
  cases c with
  | eval ctx input output asm =>
    rcases ctx with ⟨spec, binding, axioms, bAssumed, lClass⟩
    obtain ⟨hctx, rfl, rfl, hin, hout, hasm⟩ := hwf
    unfold putPayload getPayload variantOf validatorOf
    simp only [BEq.rfl, ↓reduceIte]
    refine (context_roundTrips _ hctx).seq ?_
    refine (RoundTrips.addr hin).seq ?_
    refine (RoundTrips.addr hout).seq ?_
    refine (RoundTrips.optAddr hasm).seq_pure ?_
    exact Reads.pure _
  | check ctx const asm =>
    rcases ctx with ⟨spec, binding, axioms, bAssumed, lClass⟩
    obtain ⟨hctx, rfl, hconst, hasm⟩ := hwf
    unfold putPayload getPayload variantOf validatorOf
    have hne : (VARIANT_CHECK_CLAIM == VARIANT_EVAL_CLAIM) = false := by decide
    simp only [hne, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    refine (context_roundTrips _ hctx).seq ?_
    refine (RoundTrips.addr hconst).seq ?_
    refine (RoundTrips.optAddr hasm).seq_pure ?_
    cases bAssumed <;> exact Reads.pure _
  | checkEnv ctx root asm =>
    rcases ctx with ⟨spec, binding, axioms, bAssumed, lClass⟩
    obtain ⟨hctx, hflags, hroot, hasm⟩ := hwf
    unfold putPayload getPayload variantOf validatorOf
    have hne1 : (VARIANT_CHECK_ENV_CLAIM == VARIANT_EVAL_CLAIM) = false := by decide
    have hne2 : (VARIANT_CHECK_ENV_CLAIM == VARIANT_CHECK_CLAIM) = false := by decide
    simp only [hne1, hne2, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    refine (context_roundTrips _ hctx).seq ?_
    refine (RoundTrips.addr hroot).seq ?_
    refine (RoundTrips.optAddr hasm).seq_pure ?_
    cases lClass with
    | false => cases bAssumed <;> exact Reads.pure _
    | true =>
      obtain rfl : bAssumed = false := hflags rfl
      exact Reads.pure _
  | reveal comm info binders =>
    obtain ⟨hcomm, hinfo, hbind⟩ := hwf
    unfold putPayload getPayload variantOf validatorOf
    refine (RoundTrips.addr hcomm).seq ?_
    refine (revealConst_roundTrips info hinfo).seq ?_
    refine (RoundTrips.optAddr hbind).seq_pure ?_
    exact Reads.pure _
  | contains tree const =>
    obtain ⟨htree, hconst⟩ := hwf
    unfold putPayload getPayload variantOf validatorOf
    refine (RoundTrips.addr htree).seq ?_
    refine (RoundTrips.addr hconst).seq_pure ?_
    exact Reads.pure _
  | catalog members =>
    unfold putPayload getPayload variantOf validatorOf
    refine (RoundTrips.addr hwf).seq_pure ?_
    exact Reads.pure _
  | binding spec bound =>
    obtain ⟨hspec, hbound⟩ := hwf
    unfold putPayload getPayload variantOf validatorOf
    refine (RoundTrips.addr hspec).seq ?_
    refine (RoundTrips.addr hbound).seq_pure ?_
    exact Reads.pure _
  | compile cc =>
    unfold putPayload getPayload variantOf validatorOf
    refine (compileClaim_roundTrips cc hwf).seq_pure ?_
    exact Reads.pure _
  | «elab» ec =>
    unfold putPayload getPayload variantOf validatorOf
    refine (elabPayload_roundTrips ec hwf).seq_pure ?_
    exact Reads.pure _

end RoundTripProof

/-- **Serialization round-trip theorem for `Ix.Claim` (`IX-61`)**:
every wire-well-formed claim `c` (32-byte addresses, array lengths fitting in
`UInt64`, and validator-compatible context flags) decodes back to itself from
its canonical serialization `ser c`. -/
theorem de_ser (c : Claim) (hwf : c.WF) : de (ser c) = .ok c := by
  obtain ⟨bs, hw, hr⟩ := put_get_roundTrips c hwf
  unfold de ser
  rw [hw.runPut]
  exact hr.runGetExact

/-- The claim assuming its binding meets the specifications: `check` and
    `checkEnv` with validator 4; any other claim unchanged, since only those
    two may assume it. -/
def assumingBinding : Claim → Claim
  | .check ctx c asm => .check { ctx with bindingAssumed := true } c asm
  | .checkEnv ctx r asm => .checkEnv { ctx with bindingAssumed := true } r asm
  | c => c

/-- The claim's context, for the typing claims. -/
def context? : Claim → Option ClaimContext
  | .eval ctx .. | .check ctx .. | .checkEnv ctx .. => some ctx
  | _ => none

instance : ToString ClaimContext where
  toString ctx :=
    if ctx.literalClass then
      s!"spec {ctx.spec}, any binding with literal class {ctx.binding}, axioms {ctx.axioms}"
    else
      let base := s!"spec {ctx.spec}, binding {ctx.binding}, axioms {ctx.axioms}"
      if ctx.bindingAssumed then s!"{base}, assuming the binding meets the spec" else base

instance : ToString Claim where
  toString c := match c with
    | .eval ctx i o asm => s!"Eval({i}, {o}, {asm}; {ctx})"
    | .check ctx v asm => s!"Check({v}, {asm}; {ctx})"
    | .checkEnv ctx r asm => s!"CheckEnv({r}, {asm}; {ctx})"
    | .reveal comm info binders => s!"Reveal({comm}, {repr info}, {binders})"
    | .contains t c => s!"Contains({t}, {c})"
    | .catalog m => s!"Catalog({m})"
    | .binding spec bound => s!"Binding({bound} meets spec {spec})"
    | .compile cc => s!"Compile({cc.env}, {cc.target}, {cc.policy}, {cc.abiArity}, {cc.elfHash})"
    | .elab ec => s!"Elab(kind={repr ec.kind}, source={ec.sourceAddr}, output={ec.outputAddr})"

end Claim

end Ix

/-! ## Seeds in Lean's logic

A typing claim (`check`, `checkEnv`) certifies its seeds, the `check` target
and the `checkEnv` owned leaves, only in Lean's logic. IxVM
refuses a seed whose record, or the block it projects from, is unsafe or
partial (`KernelClaim::assert_claimable`): Lean's kernel accepts an unsafe
constant of any type, `False` included, and a `partial` block (Lean's
`_unsafe_rec` companions) may refer to itself. The test is the reader's safety
policy (`Ix.Kernel.Reader.safetyDeclineOf`, `readInductive`, `readRecord`).
The claim builders leave such constants out of seed and owned lists. A safe
constant never references one (`KernelCheck::assert_safety`), so an owned set
stays closed under the claim walk when they are left out. They also leave out
the inert axioms and every constant that uses one (`IxVM.ClaimHarness.inertUsers`),
which IxVM refuses as seeds or on their walks. -/

namespace Ixon

/-- A definition record outside Lean's logic: an unsafe or partial `def`, or an
unsafe opaque. A theorem never is, and a `partial` opaque (the face of a
`partial def`) is not (`Ingress::defn_is_unsafe_ci`). -/
def Definition.outsideLogic (d : Definition) : Bool :=
  match d.kind with
  | .defn => d.safety != .safe
  | .opaq => d.safety == .unsaf
  | .thm => false

/-- A block member outside Lean's logic: such a definition, an unsafe inductive
or one with an unsafe constructor, or an unsafe recursor. -/
def MutConst.outsideLogic : MutConst → Bool
  | .defn d => d.outsideLogic
  | .indc i => i.isUnsafe || i.ctors.any (·.isUnsafe)
  | .recr r => r.isUnsafe

/-- A record outside Lean's logic (`KernelClaim::record_unsafe`): such a
definition, an unsafe axiom or recursor, or a block holding a member outside
it. A projection record never is by itself; its block is tested
(`Env.outsideLogicAt`). -/
def Constant.outsideLogic (c : Constant) : Bool :=
  match c.info with
  | .defn d => d.outsideLogic
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .muts ms => ms.any (·.outsideLogic)
  | _ => false

/-- The block a projection record at `addr` projects from; `addr` for any other
record. -/
def Constant.ownerAt (addr : Address) (c : Constant) : Address :=
  match c.info with
  | .iPrj p => p.block
  | .cPrj p => p.block
  | .rPrj p => p.block
  | .dPrj p => p.block
  | _ => addr

/-- `addr` is a seed no typing claim may name (`KernelClaim::assert_claimable`):
its record, or the block it projects from, is outside Lean's logic. An address
`env` holds no record for is not; IxVM refuses it when it loads it. -/
def Env.outsideLogicAt (env : Env) (addr : Address) : Bool :=
  match env.getConst? addr with
  | none => false
  | some c =>
    c.outsideLogic || ((env.getConst? (c.ownerAt addr)).map (·.outsideLogic)).getD false

/-- The addresses of `env`'s records outside Lean's logic
(`Constant.outsideLogic`), each record parsed once. The constant `c` at `a` is
outside it (`outsideLogicAt`) exactly when this set holds `c.ownerAt a`. -/
def Env.outsideLogicRecords (env : Env) : Std.HashSet Address :=
  env.consts.fold (init := {}) fun s addr lc =>
    match lc.get? with
    | some c => if c.outsideLogic then s.insert addr else s
    | none => s

/-- `addrs` without the constants outside Lean's logic (`outsideLogicAt`), in
order; each block record is parsed once. -/
def Env.dropOutsideLogic (env : Env) (addrs : Array Address) : Array Address := Id.run do
  let mut blocks : Std.HashMap Address Bool := {}
  let mut out : Array Address := #[]
  for a in addrs do
    match env.getConst? a with
    | none => out := out.push a
    | some c =>
      let o := c.ownerAt a
      let mut outside := c.outsideLogic
      if !outside && o != a then
        match blocks.get? o with
        | some v => outside := v
        | none =>
          let v := ((env.getConst? o).map (·.outsideLogic)).getD false
          blocks := blocks.insert o v
          outside := v
      unless outside do out := out.push a
  return out

/-- The addresses of `env`'s constants in Lean's logic, in `env.consts` order:
all but those `outsideLogicAt` sets aside, each record parsed once. -/
def Env.inLogicConsts (env : Env) : Array Address := Id.run do
  let mut aside : Std.HashSet Address := {}
  let mut entries : Array (Address × Address) := #[]
  for (addr, lc) in env.consts do
    match lc.get? with
    | none => entries := entries.push (addr, addr)
    | some c =>
      if c.outsideLogic then aside := aside.insert addr
      entries := entries.push (addr, c.ownerAt addr)
  return entries.filterMap fun (a, o) => if aside.contains o then none else some a

end Ixon

-- ============================================================================
-- Ixon.Proof — wraps a Claim with its opaque ZK proof bytes.
-- Mirrors `Proof` in `crates/ixon/src/proof.rs`. Lives under flag 0xF (vs claims
-- under 0xE) so the first serialized byte alone disambiguates kind.
-- ============================================================================

namespace Ixon

structure Proof where
  claim : Ix.Claim
  proof : ByteArray
  deriving Inhabited

namespace Proof

/-- The proof variant matching this claim, used as the TagN (`f = 4`) value
    field under `FLAG_PROOF = 0xF`. -/
def variantOf : Ix.Claim → UInt64
  | .eval ..     => Ix.Claim.VARIANT_EVAL_PROOF
  | .check ..    => Ix.Claim.VARIANT_CHECK_PROOF
  | .checkEnv .. => Ix.Claim.VARIANT_CHECK_ENV_PROOF
  | .reveal ..   => Ix.Claim.VARIANT_REVEAL_PROOF
  | .contains .. => Ix.Claim.VARIANT_CONTAINS_PROOF
  | .catalog ..  => Ix.Claim.VARIANT_CATALOG_PROOF
  | .binding ..  => Ix.Claim.VARIANT_BINDING_PROOF
  | .compile ..  => Ix.Claim.VARIANT_COMPILE_PROOF
  | .elab ..     => Ix.Claim.VARIANT_ELAB_PROOF

def put (p : Proof) : PutM Unit := do
  putTagN 4 Ix.Claim.FLAG_PROOF (variantOf p.claim)
  Ix.Claim.putScope (Ix.Claim.validatorOf p.claim)
  Ix.Claim.putPayload p.claim
  putTagN 0 0 p.proof.size.toUInt64
  putBytes p.proof

def get : GetM Proof := do
  let tag ← getTagN 4
  if tag.flag != Ix.Claim.FLAG_PROOF then
    throw s!"Ixon.Proof.get: expected flag 0xF, got {tag.flag}"
  if tag.value > Ix.Claim.VARIANT_COMPILE_PROOF && tag.value != Ix.Claim.VARIANT_ELAB_PROOF then
    throw s!"Ixon.Proof.get: invalid proof variant {tag.value}"
  if tag.value == Ix.Claim.VARIANT_RESOURCE_PROOF_RETIRED then
    throw s!"proof: variant {tag.value} (the resource proof) is retired"
  let variant := Ix.Claim.claimVariantOfProof tag.value
  let validator ← Ix.Claim.getScope variant
  let claim ← Ix.Claim.getPayload variant validator
  let lenTag ← getTagN 0
  let bytes ← getBytes lenTag.value.toNat
  pure { claim, proof := bytes }

instance : Serialize Proof where
  put := put
  get := get

def ser (p : Proof) : ByteArray := runPut (put p)
def de (bytes : ByteArray) : Except String Proof := runGetExact get bytes

end Proof

end Ixon

/-! ## `Ix 0.6.0` Claims (`[tag: TagN(4)] [0x00, 0x06] [validator: TagN(0)]`) -/

namespace Ix.ClaimV1

open Ixon

/-- Read-only legacy `v0.5` claim decoder for archive verification and migration. -/
def deV05ReadOnly (bytes : ByteArray) : Except String Ix.Claim :=
  Ix.Claim.de bytes

private def putAddrV1 (a : AddressV1) : PutM Unit := putBytes a.hash

private def getAddrV1 : GetM AddressV1 := do
  let bs ← getBytes 64
  pure ⟨bs⟩

private def putOptAddrV1 : Option AddressV1 → PutM Unit
  | none => putU8 0x00
  | some a => do putU8 0x01; putAddrV1 a

private def getOptAddrV1 : GetM (Option AddressV1) := do
  match (← getU8) with
  | 0x00 => return none
  | 0x01 => return some (← getAddrV1)
  | b => throw s!"ClaimV1.getOptAddrV1: invalid tag {b}"

private def getBoolV1 : GetM Bool := do
  match (← getU8) with
  | 0 => return false
  | 1 => return true
  | v => throw s!"ClaimV1: invalid bool byte {v}"

private def getTagN0V1 : GetM UInt64 := return (← getTagN 0).value

private def requireMaskV1 (mask : UInt64) (width : Nat) : GetM Unit :=
  unless mask.toNat < 2 ^ width do
    throw s!"ClaimV1: reveal mask {mask} sets bits beyond {width} fields"

private def computeMaskV1 (flags : List Bool) : UInt64 := Id.run do
  let mut mask : UInt64 := 0
  let mut i : UInt64 := 0
  for f in flags do
    if f then mask := mask ||| (1 <<< i)
    i := i + 1
  return mask

private def putDefKindV1 : DefKind → PutM Unit
  | .defn => putU8 0 | .opaq => putU8 1 | .thm => putU8 2

private def getDefKindV1 : GetM DefKind := do
  match (← getU8) with
  | 0 => return .defn | 1 => return .opaq | 2 => return .thm
  | v => throw s!"ClaimV1: invalid DefKind {v}"

private def putDefSafetyV1 : DefinitionSafety → PutM Unit
  | .unsaf => putU8 0 | .safe => putU8 1 | .part => putU8 2

private def getDefSafetyV1 : GetM DefinitionSafety := do
  match (← getU8) with
  | 0 => return .unsaf | 1 => return .safe | 2 => return .part
  | v => throw s!"ClaimV1: invalid DefinitionSafety {v}"

private def putQuotKindV1 : QuotKind → PutM Unit
  | .type => putU8 0 | .ctor => putU8 1 | .lift => putU8 2 | .ind => putU8 3

private def getQuotKindV1 : GetM QuotKind := do
  match (← getU8) with
  | 0 => return .type | 1 => return .ctor | 2 => return .lift | 3 => return .ind
  | v => throw s!"ClaimV1: invalid QuotKind {v}"

private def putDefAssertsV1 (a : DefAsserts) : PutM Unit := do
  putU8 a.toCode
  putDefAssertsExt a

private def getDefAssertsV1 : GetM DefAsserts := do
  let v ← getU8
  let ext ← getDefAssertsExt v
  match DefAsserts.ofCodes? v ext with
  | some a => return a
  | none => throw s!"ClaimV1: invalid DefAsserts ({v}, {ext})"

/-- Revealed fields of a `ConstantInfo` behind an `Ix 1.0` `CommV1`. -/
inductive RevealConstantInfoV1 where
  | defn (kind : Option DefKind) (safety : Option DefinitionSafety)
         (lvls : Option UInt64) (typ : Option AddressV1) (value : Option AddressV1)
         (asserts : Option DefAsserts)
  | axio (isUnsafe : Option Bool) (lvls : Option UInt64) (typ : Option AddressV1)
  | quot (kind : Option QuotKind) (lvls : Option UInt64) (typ : Option AddressV1)
  | cPrj (idx : Option UInt64) (cidx : Option UInt64) (block : Option AddressV1)
  | rPrj (idx : Option UInt64) (block : Option AddressV1)
  | iPrj (idx : Option UInt64) (block : Option AddressV1)
  | dPrj (idx : Option UInt64) (block : Option AddressV1)
  deriving BEq, Repr, Inhabited

def RevealConstantInfoV1.put : RevealConstantInfoV1 → PutM Unit
  | .defn kind safety lvls typ value asserts => do
    putU8 0
    putTagN 0 0 (computeMaskV1 [kind.isSome, safety.isSome, lvls.isSome, typ.isSome, value.isSome, asserts.isSome])
    match kind with | some k => putDefKindV1 k | none => pure ()
    match safety with | some s => putDefSafetyV1 s | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => putAddrV1 a | none => pure ()
    match value with | some a => putAddrV1 a | none => pure ()
    match asserts with | some a => putDefAssertsV1 a | none => pure ()
  | .axio isUnsafe lvls typ => do
    putU8 2
    putTagN 0 0 (computeMaskV1 [isUnsafe.isSome, lvls.isSome, typ.isSome])
    match isUnsafe with | some b => putU8 (if b then 1 else 0) | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => putAddrV1 a | none => pure ()
  | .quot kind lvls typ => do
    putU8 3
    putTagN 0 0 (computeMaskV1 [kind.isSome, lvls.isSome, typ.isSome])
    match kind with | some k => putQuotKindV1 k | none => pure ()
    match lvls with | some n => putTagN 0 0 n | none => pure ()
    match typ with | some a => putAddrV1 a | none => pure ()
  | .cPrj idx cidx block => do
    putU8 4
    putTagN 0 0 (computeMaskV1 [idx.isSome, cidx.isSome, block.isSome])
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match cidx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => putAddrV1 a | none => pure ()
  | .rPrj idx block => do
    putU8 5
    putTagN 0 0 (computeMaskV1 [idx.isSome, block.isSome])
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => putAddrV1 a | none => pure ()
  | .iPrj idx block => do
    putU8 6
    putTagN 0 0 (computeMaskV1 [idx.isSome, block.isSome])
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => putAddrV1 a | none => pure ()
  | .dPrj idx block => do
    putU8 7
    putTagN 0 0 (computeMaskV1 [idx.isSome, block.isSome])
    match idx with | some n => putTagN 0 0 n | none => pure ()
    match block with | some a => putAddrV1 a | none => pure ()

def RevealConstantInfoV1.get : GetM RevealConstantInfoV1 := do
  let variant ← getU8
  let mask ← getTagN0V1
  match variant with
  | 0 => do
    requireMaskV1 mask 6
    let kind ← if mask &&& 1 != 0 then some <$> getDefKindV1 else pure none
    let safety ← if mask &&& 2 != 0 then some <$> getDefSafetyV1 else pure none
    let lvls ← if mask &&& 4 != 0 then some <$> getTagN0V1 else pure none
    let typ ← if mask &&& 8 != 0 then some <$> getAddrV1 else pure none
    let value ← if mask &&& 16 != 0 then some <$> getAddrV1 else pure none
    let asserts ← if mask &&& 32 != 0 then some <$> getDefAssertsV1 else pure none
    return .defn kind safety lvls typ value asserts
  | 2 => do
    requireMaskV1 mask 3
    let isUnsafe ← if mask &&& 1 != 0 then some <$> getBoolV1 else pure none
    let lvls ← if mask &&& 2 != 0 then some <$> getTagN0V1 else pure none
    let typ ← if mask &&& 4 != 0 then some <$> getAddrV1 else pure none
    return .axio isUnsafe lvls typ
  | 3 => do
    requireMaskV1 mask 3
    let kind ← if mask &&& 1 != 0 then some <$> getQuotKindV1 else pure none
    let lvls ← if mask &&& 2 != 0 then some <$> getTagN0V1 else pure none
    let typ ← if mask &&& 4 != 0 then some <$> getAddrV1 else pure none
    return .quot kind lvls typ
  | 4 => do
    requireMaskV1 mask 3
    let idx ← if mask &&& 1 != 0 then some <$> getTagN0V1 else pure none
    let cidx ← if mask &&& 2 != 0 then some <$> getTagN0V1 else pure none
    let block ← if mask &&& 4 != 0 then some <$> getAddrV1 else pure none
    return .cPrj idx cidx block
  | 5 => do
    requireMaskV1 mask 2
    let idx ← if mask &&& 1 != 0 then some <$> getTagN0V1 else pure none
    let block ← if mask &&& 2 != 0 then some <$> getAddrV1 else pure none
    return .rPrj idx block
  | 6 => do
    requireMaskV1 mask 2
    let idx ← if mask &&& 1 != 0 then some <$> getTagN0V1 else pure none
    let block ← if mask &&& 2 != 0 then some <$> getAddrV1 else pure none
    return .iPrj idx block
  | 7 => do
    requireMaskV1 mask 2
    let idx ← if mask &&& 1 != 0 then some <$> getTagN0V1 else pure none
    let block ← if mask &&& 2 != 0 then some <$> getAddrV1 else pure none
    return .dPrj idx block
  | v => throw s!"ClaimV1.RevealConstantInfoV1: unsupported variant {v}"

/-- `Ix 1.0` claim context over 64-byte `B2M16` addresses. -/
structure ClaimContextV1 where
  spec : AddressV1
  binding : AddressV1
  axioms : Option AddressV1 := none
  bindingAssumed : Bool := false
  literalClass : Bool := false
  deriving BEq, Repr, Inhabited

def putContextV1 (ctx : ClaimContextV1) : PutM Unit := do
  putAddrV1 ctx.spec
  putAddrV1 ctx.binding
  putOptAddrV1 ctx.axioms

def getContextV1 : GetM ClaimContextV1 := do
  let spec ← getAddrV1
  let binding ← getAddrV1
  let axioms ← getOptAddrV1
  return { spec, binding, axioms }

/-- `Ix 1.0` certified compilation claim (`E8 05`) over 64-byte `B2M16` addresses. -/
structure CompileClaimV1 where
  env : AddressV1
  roleTable : Option AddressV1
  target : AddressV1
  policy : Ix.CompilePolicy
  abiArity : UInt64
  elfHash : AddressV1
  deriving BEq, Repr, Inhabited

def CompileClaimV1.put (c : CompileClaimV1) : PutM Unit := do
  putAddrV1 c.env
  putOptAddrV1 c.roleTable
  putAddrV1 c.target
  Ix.CompilePolicy.put c.policy
  putTagN 0 0 c.abiArity
  putAddrV1 c.elfHash

def CompileClaimV1.get : GetM CompileClaimV1 := do
  let env ← getAddrV1
  let roleTable ← getOptAddrV1
  let target ← getAddrV1
  let policy ← Ix.CompilePolicy.get
  let abiArity ← getTagN0V1
  let elfHash ← getAddrV1
  return { env, roleTable, target, policy, abiArity, elfHash }

/-- `Ix 0.6.0` unified content-addressed elaboration claim (`E8 0B | 00 06 03`)
over 64-byte `B2M16` `AddressV1` digests.

Wire layout (`135 B` base, up to `327 B` with all three optional addresses):
`[0xE8, 0x0B] [0x00, 0x06, 0x03] [kind: u8 (0..3)] [flags: u8 (0x00..0x0F)]
 [sourceAddr: 64B] [outputAddr: 64B]
 [importsAddr?: 64B] [syntaxAddr?: 64B] [exportsAddr?: 64B]`

`FLAG_FULL_COMPILER` (`0x10`) and bits `0x20..0x80` are retired/reserved and
strictly rejected (`flags &&& 0xF0 == 0`). -/
structure ElabClaimV1 where
  kind : Ixon.ElabOutputKind := .alphaEnv
  seedPrelude : Bool := true
  sourceAddr : AddressV1
  outputAddr : AddressV1
  importsAddr : Option AddressV1 := none
  syntaxAddr : Option AddressV1 := none
  exportsAddr : Option AddressV1 := none
  deriving BEq, Repr, Inhabited

namespace ElabClaimV1

def FLAG_SEED_PRELUDE : UInt8 := 0x01
def FLAG_HAS_IMPORTS  : UInt8 := 0x02
def FLAG_HAS_SYNTAX   : UInt8 := 0x04
def FLAG_HAS_EXPORTS  : UInt8 := 0x08
def FLAG_RESERVED_MASK : UInt8 := 0xF0

def flagsByte (c : ElabClaimV1) : UInt8 :=
  (if c.seedPrelude then FLAG_SEED_PRELUDE else 0) |||
  (if c.importsAddr.isSome then FLAG_HAS_IMPORTS else 0) |||
  (if c.syntaxAddr.isSome then FLAG_HAS_SYNTAX else 0) |||
  (if c.exportsAddr.isSome then FLAG_HAS_EXPORTS else 0)

def WF (c : ElabClaimV1) : Prop :=
  c.sourceAddr.hash.size = 64 ∧
  c.outputAddr.hash.size = 64 ∧
  (∀ a, c.importsAddr = some a → a.hash.size = 64) ∧
  (∀ a, c.syntaxAddr = some a → a.hash.size = 64) ∧
  (∀ a, c.exportsAddr = some a → a.hash.size = 64)

def putFlagOptAddrV1 : Option AddressV1 → PutM Unit
  | none => pure ()
  | some a => putAddrV1 a

def getFlagOptAddrV1 (present : Bool) : GetM (Option AddressV1) :=
  if present then some <$> getAddrV1 else pure none

def put (c : ElabClaimV1) : PutM Unit := do
  putU8 c.kind.toU8
  putU8 c.flagsByte
  putAddrV1 c.sourceAddr
  putAddrV1 c.outputAddr
  putFlagOptAddrV1 c.importsAddr
  putFlagOptAddrV1 c.syntaxAddr
  putFlagOptAddrV1 c.exportsAddr

def get : GetM ElabClaimV1 := do
  let kindByte ← getU8
  let some kind := Ixon.ElabOutputKind.ofU8? kindByte
    | throw s!"ElabClaimV1.get: invalid output kind {kindByte}"
  let flags ← getU8
  if (flags &&& FLAG_RESERVED_MASK) != 0 then
    throw s!"ElabClaimV1.get: reserved/retired flag bits set in {flags} (flags &&& 0xF0 must be 0)"
  let sourceAddr ← getAddrV1
  let outputAddr ← getAddrV1
  let importsAddr ← getFlagOptAddrV1 ((flags &&& FLAG_HAS_IMPORTS) != 0)
  let syntaxAddr ← getFlagOptAddrV1 ((flags &&& FLAG_HAS_SYNTAX) != 0)
  let exportsAddr ← getFlagOptAddrV1 ((flags &&& FLAG_HAS_EXPORTS) != 0)
  return {
    kind
    seedPrelude := (flags &&& FLAG_SEED_PRELUDE) != 0
    sourceAddr
    outputAddr
    importsAddr
    syntaxAddr
    exportsAddr
  }

end ElabClaimV1

/-- `Ix 0.6.0` claim with wire scope `[tag] [0x00, 0x06] [validator: TagN(0)]`,
matching `crates/ixon/src/claim_v1.rs` bit-for-bit. -/
inductive ClaimV1 where
  | eval (ctx : ClaimContextV1) (input output : AddressV1) (assumptions : Option AddressV1)
  | check (ctx : ClaimContextV1) (constAddr : AddressV1) (assumptions : Option AddressV1)
  | checkEnv (ctx : ClaimContextV1) (root : AddressV1) (assumptions : Option AddressV1)
  | reveal (comm : AddressV1) (info : RevealConstantInfoV1) (binders : Option AddressV1)
  | contains (tree constAddr : AddressV1)
  | catalog (members : AddressV1)
  | binding (spec binding : AddressV1)
  | compile (c : CompileClaimV1)
  | «elab» (e : ElabClaimV1)
  deriving BEq, Repr, Inhabited

def variantOf : ClaimV1 → UInt64
  | .eval .. => Ix.Claim.VARIANT_EVAL_CLAIM
  | .check .. => Ix.Claim.VARIANT_CHECK_CLAIM
  | .checkEnv .. => Ix.Claim.VARIANT_CHECK_ENV_CLAIM
  | .reveal .. => Ix.Claim.VARIANT_REVEAL_CLAIM
  | .contains .. => Ix.Claim.VARIANT_CONTAINS_CLAIM
  | .catalog .. => Ix.Claim.VARIANT_CATALOG_CLAIM
  | .binding .. => Ix.Claim.VARIANT_BINDING_CLAIM
  | .compile .. => Ix.Claim.VARIANT_COMPILE_CLAIM
  | .elab .. => Ix.Claim.VARIANT_ELAB_CLAIM

def validatorOf : ClaimV1 → UInt8
  | .checkEnv ctx .. =>
    if ctx.literalClass then Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS
    else if ctx.bindingAssumed then Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED
    else Ix.Claim.VALIDATOR_ERASED_LEAN
  | .check ctx .. =>
    if ctx.bindingAssumed then Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED
    else Ix.Claim.VALIDATOR_ERASED_LEAN
  | c => Ix.Claim.validatorForVariant (variantOf c)

/-- Write `[major, minor] [validator: TagN(0)]`. -/
def putScopeV1 (validator : UInt8) (ver : Ix.IxVersion := Ix.IxVersion.current) : PutM Unit := do
  putBytes ver.toBytes
  putTagN 0 0 validator.toUInt64

/-- Read and validate `[major, minor] [validator: TagN(0)]` fail-closed. -/
def getScopeV1 (variant : UInt64) (maxMinor? : Option UInt8 := none) :
    GetM (Ix.IxVersion × UInt8) := do
  let verBytes ← getBytes 2
  let ver ← match Ix.IxVersion.ofBytesAt? verBytes 0 with
    | .ok v => pure v
    | .error e => throw s!"ClaimV1: {e.toMessage}"
  let validVer ← match maxMinor? with
    | some mm =>
      match Ix.IxVersion.validateSupported ver mm with
      | .ok v => pure v
      | .error e => throw s!"ClaimV1: {e.toMessage}"
    | none =>
      match Ix.IxVersion.validateProduction ver with
      | .ok v => pure v
      | .error e => throw s!"ClaimV1: {e.toMessage}"
  let found64 ← getTagN0V1
  if found64.toNat > 255 then
    throw s!"ClaimV1: validator {found64} out of UInt8 range"
  let found := found64.toUInt8
  if found == Ix.Claim.VALIDATOR_COMPILE_V2 && variant == Ix.Claim.VARIANT_COMPILE_CLAIM then
    return (validVer, found)
  if found == Ix.Claim.VALIDATOR_ERASED_LEAN_RETIRED then
    throw "ClaimV1: validator erased-lean-v1 is retired"
  if found == Ix.Claim.VALIDATOR_RESOURCE_RETIRED then
    throw "ClaimV1: validator resource-v1 is retired"
  if found == Ix.Claim.VALIDATOR_COMPILE_V1_RETIRED ||
     found == Ix.Claim.VALIDATOR_COMPILE_V2 ||
     found == Ix.Claim.VALIDATOR_ERASED_LEAN_MODES_RESERVED ||
     found == Ix.Claim.VALIDATOR_COMPILE_V3_RESERVED then
    throw s!"ClaimV1: validator {found} is reserved, not read"
  match Ix.TagRegistry.validateValidatorId found with
  | .error _ => throw s!"ClaimV1: invalid validator {found}"
  | .ok _ => pure ()
  let expected := Ix.Claim.validatorForVariant variant
  if found == expected ||
     (found == Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED && Ix.Claim.variantMayAssume variant) ||
     (found == Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS && variant == Ix.Claim.VARIANT_CHECK_ENV_CLAIM) then
    return (validVer, found)
  throw s!"ClaimV1: wrong validator {found} for claim variant {variant}"

def put (claim : ClaimV1) (ver : Ix.IxVersion := Ix.IxVersion.current) : PutM Unit := do
  putTagN 4 Ix.Claim.FLAG_CLAIM (variantOf claim)
  putScopeV1 (validatorOf claim) ver
  match claim with
  | .eval ctx input output asm => do
    putContextV1 ctx; putAddrV1 input; putAddrV1 output; putOptAddrV1 asm
  | .check ctx constAddr asm => do
    putContextV1 ctx; putAddrV1 constAddr; putOptAddrV1 asm
  | .checkEnv ctx root asm => do
    putContextV1 ctx; putAddrV1 root; putOptAddrV1 asm
  | .reveal comm info binders => do
    putAddrV1 comm; RevealConstantInfoV1.put info; putOptAddrV1 binders
  | .contains tree constAddr => do
    putAddrV1 tree; putAddrV1 constAddr
  | .catalog members => putAddrV1 members
  | .binding spec bound => do putAddrV1 spec; putAddrV1 bound
  | .compile cc => CompileClaimV1.put cc
  | .elab ec => ElabClaimV1.put ec

def get (maxMinor? : Option UInt8 := none) : GetM ClaimV1 := do
  let tag ← getTagN 4
  if tag.flag != Ix.Claim.FLAG_CLAIM then
    throw s!"ClaimV1.get: expected flag 0xE, got {tag.flag}"
  if tag.value == Ix.Claim.VARIANT_RESOURCE_CLAIM_RETIRED then
    throw s!"ClaimV1: variant {tag.value} (resource claim) is retired"
  let (_, validator) ← getScopeV1 tag.value maxMinor?
  let assumed := validator == Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED
  if tag.value == Ix.Claim.VARIANT_EVAL_CLAIM then
    return .eval (← getContextV1) (← getAddrV1) (← getAddrV1) (← getOptAddrV1)
  else if tag.value == Ix.Claim.VARIANT_CHECK_CLAIM then
    let ctx ← getContextV1
    return .check { ctx with bindingAssumed := assumed } (← getAddrV1) (← getOptAddrV1)
  else if tag.value == Ix.Claim.VARIANT_CHECK_ENV_CLAIM then
    let ctx ← getContextV1
    let literalClass := validator == Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS
    return .checkEnv { ctx with bindingAssumed := assumed, literalClass } (← getAddrV1) (← getOptAddrV1)
  else if tag.value == Ix.Claim.VARIANT_REVEAL_CLAIM then
    return .reveal (← getAddrV1) (← RevealConstantInfoV1.get) (← getOptAddrV1)
  else if tag.value == Ix.Claim.VARIANT_CONTAINS_CLAIM then
    return .contains (← getAddrV1) (← getAddrV1)
  else if tag.value == Ix.Claim.VARIANT_CATALOG_CLAIM then
    return .catalog (← getAddrV1)
  else if tag.value == Ix.Claim.VARIANT_BINDING_CLAIM then
    return .binding (← getAddrV1) (← getAddrV1)
  else if tag.value == Ix.Claim.VARIANT_COMPILE_CLAIM then
    return .compile (← CompileClaimV1.get)
  else if tag.value == Ix.Claim.VARIANT_ELAB_CLAIM then
    return .elab (← ElabClaimV1.get)
  else
    throw s!"ClaimV1.get: invalid claim variant {tag.value}"

def ser (c : ClaimV1) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  runPut (put c ver)

def de (bytes : ByteArray) (maxMinor? : Option UInt8 := none) : Except String ClaimV1 :=
  runGetExact (get maxMinor?) bytes

/-- Compute the 64-byte `B2M16` commitment digest of an `Ix 1.0` claim. -/
def commit (c : ClaimV1) : AddressV1 :=
  AddressV1.b2m16Pure (ser c)

theorem commit_size (c : ClaimV1) : (commit c).hash.size = 64 :=
  AddressV1.b2m16Pure_size _

/-- Base wire size (`135 B`) for an `ElabClaimV1` with no optional addresses. -/
def ElabClaimV1.baseWireSize : Nat := 135

theorem ElabClaimV1.ser_base_size (ec : ElabClaimV1)
    (hsrc : ec.sourceAddr.hash.size = 64) (hout : ec.outputAddr.hash.size = 64)
    (himp : ec.importsAddr = none) (hstx : ec.syntaxAddr = none) (hexp : ec.exportsAddr = none) :
    (ser (.elab ec)).size = 135 := by
  have hvar : variantOf (.elab ec) = 19 := rfl
  have hval : validatorOf (.elab ec) = 3 := rfl
  have hhdr1 : putTagN 4 Ix.Claim.FLAG_CLAIM 19 = (putU8 0xE8 >>= fun _ => putU8 0x0B) := by
    simp [putTagN, tagNEnd1, tagNEnd2, tagNHeader, Ix.Claim.FLAG_CLAIM]
  have hhdr2 : putTagN 0 0 (UInt8.toUInt64 3) = putU8 0x03 := by
    simp [putTagN, tagNEnd1, tagNHeader]
  unfold ser ClaimV1.put putScopeV1 ElabClaimV1.put ElabClaimV1.putFlagOptAddrV1 putAddrV1
  rw [hvar, hval, hhdr1, hhdr2]
  dsimp only
  rw [himp, hstx, hexp]
  simp [runPut, putU8, putBytes, IxVersion.toBytes, IxVersion.current,
    Bind.bind, StateT.bind, StateT.run, StateT.modifyGet, Pure.pure, StateT.pure,
    ByteArray.size_push, ByteArray.size_append, ByteArray.emptyWithCapacity, hsrc, hout]
  rfl

/-- Compute the 64-byte `B2M16` commitment digest of an `ElabClaimV1`. -/
def ElabClaimV1.commitV1 (ec : ElabClaimV1) : AddressV1 :=
  commit (.elab ec)

theorem ElabClaimV1.commitV1_size (ec : ElabClaimV1) : ec.commitV1.hash.size = 64 :=
  commit_size (.elab ec)

end Ix.ClaimV1

end
