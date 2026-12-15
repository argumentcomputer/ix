module
public import Ix.Ixon

/-! # Leaf Data Types for Unified Elaboration Claims (`Ix.ElabClaimTypes`)

Defines `Ixon.ElabOutputKind` and `Ixon.ElabClaim` in a leaf module with no
dependency on `Ix.Claim` or `Ix.Frontend`, so both `Ix.Claim` (variant 19,
`0xE8 0x0B`) and `Ix.Ixon.ElabClaim` share the exact same types without circular
imports. -/

@[expose] public section

set_option autoImplicit false

namespace Ixon

/-- What `ElabClaim.outputAddr` commits to. -/
inductive ElabOutputKind where
  /-- `0`: parse-only claim (`outputAddr` = canonical syntax tree digest). -/
  | parseOnly
  /-- `1`: alpha-canonical elaborated environment digest (omitting binder names / cached hashes). -/
  | alphaEnv
  /-- `2`: canonical `Ixon.Env` / Merkle root of elaborated `Ixon.Constant`s. -/
  | ixonEnv
  /-- `3`: single canonical `Ixon.Constant` content address. -/
  | singleConst
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ElabOutputKind

def toU8 : ElabOutputKind → UInt8
  | .parseOnly   => 0
  | .alphaEnv    => 1
  | .ixonEnv     => 2
  | .singleConst => 3

def ofU8? : UInt8 → Option ElabOutputKind
  | 0 => some .parseOnly
  | 1 => some .alphaEnv
  | 2 => some .ixonEnv
  | 3 => some .singleConst
  | _ => none

theorem ofU8?_toU8 (k : ElabOutputKind) : ofU8? k.toU8 = some k := by
  cases k <;> rfl

end ElabOutputKind

/-- Unified content-addressed elaboration claim (`0xE8 0x0B | 04 03`). -/
structure ElabClaim where
  /-- Commitment kind for `outputAddr`. -/
  kind        : ElabOutputKind := .alphaEnv
  /-- Whether elaboration seeds the standard Ix prelude. -/
  seedPrelude : Bool := true
  /-- Whether `ixonEnv`/`singleConst` was produced by the host-only full compiler
      (`Ix.CompileM` with K16 sharing, `FLAG_FULL_COMPILER = 0x10`) rather than the
      circuit-certified E12-lite compiler (`flags < 16`). Must be `false` for
      `parseOnly` and `alphaEnv`. -/
  fullCompiler : Bool := false
  /-- BLAKE3 digest of the UTF-8 `.ix` source text blob. -/
  sourceAddr  : Address
  /-- Content address of the elaborated output (semantics governed by `kind`). -/
  outputAddr  : Address
  /-- Optional content address of imported Ixon environment / dependency map. -/
  importsAddr : Option Address := none
  /-- Optional canonical digest of the parsed syntax tree. -/
  syntaxAddr  : Option Address := none
  /-- Optional content address of sorted `Name -> Address` export bindings. -/
  exportsAddr : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ElabClaim

def FLAG_SEED_PRELUDE  : UInt8 := 0x01
def FLAG_HAS_IMPORTS   : UInt8 := 0x02
def FLAG_HAS_SYNTAX    : UInt8 := 0x04
def FLAG_HAS_EXPORTS   : UInt8 := 0x08
def FLAG_FULL_COMPILER : UInt8 := 0x10

/-- Construct a minimal single-constant elaboration claim (`kind = .singleConst`, `flags = 0`). -/
def ofStatement (sourceAddr constAddr : Address) : ElabClaim :=
  { kind := .singleConst, seedPrelude := false, fullCompiler := false,
    sourceAddr, outputAddr := constAddr }

def flagsByte (c : ElabClaim) : UInt8 :=
  (if c.seedPrelude then FLAG_SEED_PRELUDE else 0) |||
  (if c.importsAddr.isSome then FLAG_HAS_IMPORTS else 0) |||
  (if c.syntaxAddr.isSome then FLAG_HAS_SYNTAX else 0) |||
  (if c.exportsAddr.isSome then FLAG_HAS_EXPORTS else 0) |||
  (if c.fullCompiler then FLAG_FULL_COMPILER else 0)

/-- Wire well-formedness of an `ElabClaim`: every embedded `Address` has width 32
and `fullCompiler = true` is only set for `ixonEnv` or `singleConst`. -/
def WF (c : ElabClaim) : Prop :=
  (c.fullCompiler = true → c.kind ≠ .parseOnly ∧ c.kind ≠ .alphaEnv) ∧
  c.sourceAddr.hash.size = 32 ∧
  c.outputAddr.hash.size = 32 ∧
  (∀ a, c.importsAddr = some a → a.hash.size = 32) ∧
  (∀ a, c.syntaxAddr = some a → a.hash.size = 32) ∧
  (∀ a, c.exportsAddr = some a → a.hash.size = 32)

end ElabClaim

end Ixon

namespace Ix.Frontend.Circuit.Witness

/-- Which of the four certified `VerifyParams`-ABI frontend circuits proves an `ElabClaim`. -/
inductive FrontendCircuitKind where
  /-- `IxCCAiur.Frontend.verifyParsePure` (`kind = .parseOnly`). -/
  | parse
  /-- `IxCCAiur.Frontend.verifyElabStxPure` (`kind = .alphaEnv`, `sourceAddr = 0`, `syntaxAddr = some`). -/
  | elabStx
  /-- `IxCCAiur.Frontend.verifyElabPure` (`kind = .parseOnly` or `.alphaEnv` from UTF-8 source). -/
  | elab
  /-- `IxCCAiur.Frontend.verifyElabIxonLitePure` (`kind = .ixonEnv` or `.singleConst`, E12-lite). -/
  | elabIxonLite
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FrontendCircuitKind

/-- Program name in `tools/formal-aiur.keys` and `tools/<name>.pin.json`. -/
def programName : FrontendCircuitKind → String
  | .parse        => "frontend-parse"
  | .elabStx      => "frontend-elab-stx"
  | .elab         => "frontend-elab"
  | .elabIxonLite => "frontend-ixon-lite"

/-- Lean root constant compiled by `ixcc-aiur`. -/
def rootName : FrontendCircuitKind → String
  | .parse        => "IxCCAiur.Frontend.verifyParsePure"
  | .elabStx      => "IxCCAiur.Frontend.verifyElabStxPure"
  | .elab         => "IxCCAiur.Frontend.verifyElabPure"
  | .elabIxonLite => "IxCCAiur.Frontend.verifyElabIxonLitePure"

/-- Parse CLI circuit selector (`parse`, `elab-stx`, `elab`, `ixon-lite`). -/
def ofString? : String → Option FrontendCircuitKind
  | "parse" | "frontend-parse" => some .parse
  | "elab-stx" | "frontend-elab-stx" => some .elabStx
  | "elab" | "frontend-elab" => some .elab
  | "ixon-lite" | "frontend-ixon-lite" => some .elabIxonLite
  | _ => none

instance : ToString FrontendCircuitKind where
  toString := programName

end FrontendCircuitKind

/-- All-zero 32-byte sentinel address used as `sourceAddr` on compositional `verifyElabStxPure` claims. -/
def zeroAddress : Address :=
  ⟨ByteArray.mk (Array.replicate 32 0)⟩

/-- Select the canonical certified frontend circuit for `claim`, failing closed on
    host-only `fullCompiler` claims (`FLAG_FULL_COMPILER = 0x10`) and unsupported fields. -/
def selectForClaim (claim : Ixon.ElabClaim) : Except String FrontendCircuitKind := do
  if claim.fullCompiler then
    throw "host-only fullCompiler ElabClaim (FLAG_FULL_COMPILER = 0x10) cannot be proved by a \
      circuit-certified E12-lite frontend; re-run `ix elab --lite`"
  if claim.importsAddr.isSome then
    throw "ElabClaim with importsAddr is not supported by the certified frontend circuits"
  match claim.kind with
  | .parseOnly =>
    if claim.seedPrelude || claim.syntaxAddr.isSome || claim.exportsAddr.isSome then
      throw "parseOnly ElabClaim cannot set seedPrelude, syntaxAddr, or exportsAddr"
    return .parse
  | .alphaEnv =>
    if claim.sourceAddr == zeroAddress then
      if claim.syntaxAddr.isSome then
        return .elabStx
      else
        throw "alphaEnv ElabClaim with zero sourceAddr requires syntaxAddr"
    else
      return .elab
  | .ixonEnv =>
    return .elabIxonLite
  | .singleConst =>
    if claim.exportsAddr.isSome then
      throw "singleConst ElabClaim cannot set exportsAddr"
    return .elabIxonLite

/-- Validate that `claim` satisfies the exact precondition of `kind`, and return the
    32-byte channel-4 blob address the circuit will read via `p.blobs`. -/
def expectedBlobAddrFor (kind : FrontendCircuitKind) (claim : Ixon.ElabClaim) :
    Except String Address := do
  if claim.fullCompiler then
    throw "host-only fullCompiler ElabClaim (FLAG_FULL_COMPILER = 0x10) cannot be proved in circuit"
  if claim.importsAddr.isSome then
    throw "ElabClaim with importsAddr is not supported in circuit"
  match kind with
  | .parse =>
    unless claim.kind == .parseOnly && !claim.seedPrelude &&
        claim.syntaxAddr.isNone && claim.exportsAddr.isNone do
      throw "frontend-parse requires kind=parseOnly with no flags (seedPrelude/syntax/exports)"
    return claim.sourceAddr
  | .elabStx =>
    unless claim.kind == .alphaEnv && claim.sourceAddr == zeroAddress do
      throw "frontend-elab-stx requires kind=alphaEnv with zero sourceAddr"
    let some stxAddr := claim.syntaxAddr
      | throw "frontend-elab-stx requires syntaxAddr"
    return stxAddr
  | .elab =>
    match claim.kind with
    | .parseOnly =>
      unless !claim.seedPrelude && claim.syntaxAddr.isNone && claim.exportsAddr.isNone do
        throw "frontend-elab on parseOnly forbids seedPrelude/syntaxAddr/exportsAddr"
      return claim.sourceAddr
    | .alphaEnv =>
      return claim.sourceAddr
    | _ =>
      throw "frontend-elab supports only kind=parseOnly or kind=alphaEnv"
  | .elabIxonLite =>
    match claim.kind with
    | .ixonEnv =>
      return claim.sourceAddr
    | .singleConst =>
      if claim.exportsAddr.isSome then
        throw "frontend-ixon-lite on singleConst forbids exportsAddr"
      return claim.sourceAddr
    | _ =>
      throw "frontend-ixon-lite supports only kind=ixonEnv or kind=singleConst"

end Ix.Frontend.Circuit.Witness

end
