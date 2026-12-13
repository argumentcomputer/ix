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
- `binding`: the binding hash, the BLAKE3 hash of the role table's section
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
`abiArity` to an x86-64 ELF64 object whose BLAKE3 digest is `elfHash`. A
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

Eight active variants in six families (variant 9 `resource` is retired):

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
  BLAKE3 digest `elfHash` (tag 13, 2-byte header `E8 05`, object format `04`,
  validator `07`, followed by `env` (32B), `roleTable` (`00`, or `01` and 32B),
  `target` (32B), `policy` (1B), `putTagN 0 0 abiArity`, and `elfHash` (32B)).
  The former format (validator `06`, without `roleTable`) is refused. Values 11
  and 12 of the tag space are the role-binding section (`E8 03`) and the
  literal-class preimage (`E8 04`).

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

This table is the registry of record (`crates/ixon/src/proof.rs` mirrors it). It
lists every number in use under the claim flag `0xE`, the proof flag `0xF` and
the validator byte of a claim's scope, in this tree and in the IxCC and frontend
trees, with this tree's allocation. Under `0xE` and `0xF` a value below 8 is the
one byte `E0`–`E7` (`F0`–`F7`); from 8 on the TagN header is two bytes (`E8 00`
is 8). A claim's scope is two bytes: the object format's version
(`Ixon.Env.OBJECT_FORMAT`) first, then the validator byte.

| Space | Value (bytes) | Allocation |
|---|---|---|
| 0xE | 0 (`E0`) | reserved |
| 0xE | 1 (`E1`) | commitment (`Ixon.Comm`) |
| 0xE | 2–7 (`E2`–`E7`) | assumption tree, eval, check, checkEnv, reveal, contains |
| 0xE | 4, 5 (`E4`, `E5`) also | `.ixe` header: envelope version 4 / 5 (the same bytes as check / checkEnv, told apart by position; a version reset of the header moves them) |
| 0xE | 8 (`E8 00`) | catalog claim |
| 0xE | 9 (`E8 01`) | **retired** (resource claim): refused |
| 0xE | 10 (`E8 02`) | binding claim |
| 0xE | 11 (`E8 03`) | role-table section preimage |
| 0xE | 12 (`E8 04`) | literal-class preimage (`Ix.ClaimContext`) |
| 0xE | 13 (`E8 05`) | IxCC compile claim (Lean-only; refused by Rust `crates/ixon`) |
| 0xE | 14 (`E8 06`) | reserved: frontend `.ixsp` header |
| 0xE | 15–18 (`E8 07`–`E8 0A`) | reserved: frontend `.ixc`, `.ixes`, `.ixprof` and host-admission tags (this tree's files of those kinds use ASCII magic) |
| 0xE | 19 (`E8 0B`) | reserved: frontend elaboration claim |
| 0xE | 20 (`E8 0C`) | reserved: frontend `.ixs` header |
| 0xF | 0–5, 7 (`F0`–`F5`, `F7`) | eval, check, checkEnv, reveal, contains, catalog, binding proofs |
| 0xF | 6 (`F6`) | **retired** (resource proof): refused |
| 0xF | 8 (`F8 00`) | IxCC compile proof (Lean-only; refused by Rust `crates/ixon`) |
| validator | 0, 3, 4, 5 | structural-v1, erased-lean-v2, erased-lean-v2-assumed, erased-lean-v2-class |
| validator | 1 | retired (erased-lean-v1): refused |
| validator | 2 | **retired** (resource-v1): refused |
| validator | 6 | **retired** (IxCC compile-v1, without role table): refused |
| validator | 7 | IxCC compile-v2 (`compile` claim, Lean-only; reserved/refused by Rust) |
| validator | 8 | reserved: erased-lean-v2-modes (claims about modes): refused until a validator for it exists |
| validator | 9 | reserved: IxCC compile-v3 (future compile-claim version): refused |

`E9` is not a tag value: under TagN `E9` opens a two-byte header. -/

-- TagN (`f = 4`) value dispatch (variants 2–10 mirror crates/ixon/src/proof.rs;
-- variant 13 `compile` is Lean-only for IxCC).
-- Flag 0xE holds Comm, AssumptionTree, and claims. Variants 0–7 are in
-- rung 1, the single bytes 0xE0–0xE7; from 8 on the header is two bytes,
-- so catalog is `E8 00`, binding `E8 02`, and compile `E8 05` (`E8 01`, the
-- resource claim, is retired: refused). The `.ixe` header also uses flag 0xE,
-- with the format version as the value (`0xE4` for version 4, the same byte as
-- the check claim tag).
-- Flag 0xF holds proofs (single-byte tags 0xF0–0xF7 for variants 0–7, where
-- 0xF6 is retired/refused, and two-byte tag `F8 00` for variant 8 `compile`).
-- Proof variant `v` wraps claim variant `v + 3`, except `compile`'s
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

def VARIANT_EVAL_PROOF       : UInt64 := 0
def VARIANT_CHECK_PROOF      : UInt64 := 1
def VARIANT_CHECK_ENV_PROOF  : UInt64 := 2
def VARIANT_REVEAL_PROOF     : UInt64 := 3
def VARIANT_CONTAINS_PROOF   : UInt64 := 4
def VARIANT_CATALOG_PROOF    : UInt64 := 5
def VARIANT_RESOURCE_PROOF_RETIRED : UInt64 := 6
def VARIANT_BINDING_PROOF    : UInt64 := 7
def VARIANT_COMPILE_PROOF    : UInt64 := 8

/-- The claim variant a proof variant wraps: `v + 3`, except the compile proof
(`8`), which wraps the compile claim (`13`). -/
def claimVariantOfProof (variant : UInt64) : UInt64 :=
  if variant == VARIANT_COMPILE_PROOF then VARIANT_COMPILE_CLAIM else variant + 3

/-- Encode an `Option Address` as `[0x00]` (none) or `[0x01][addr:32]`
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
def de (bytes : ByteArray) : Except String Claim := runGetExact get bytes
def commit (c : Claim) : Address := Address.blake3 (ser c)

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
  if tag.value > Ix.Claim.VARIANT_COMPILE_PROOF then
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

end
