import Lean
import IxCC.X86.ExternBlob

/-!
# `@[extern_certified]` Lean 4 Attribute (`IxCC.ExternCertified`)

Attaches certified Argument-Carrying FFI (`AccFfi`) metadata to an ordinary pure
Lean `def` **without removing, replacing, or mutating its pure Lean body**!

## Zero-TCB-Expansion Guarantee

* Unlike Lean's `@[extern]` (which erases the Lean body into an unverified C symbol),
  `@[extern_certified ...]` stores ONLY sidecar metadata in `externCertifiedExt`
  (`SimpleScopedEnvExtension`).
* The elaborated `Lean.ConstantInfo` and Ixon content address of the annotated `def`
  remain 100% untouched: Lean's kernel, `IxCK`, `con-ix`, `--isa base` portable
  compilation, and all Lean proofs continue to see the exact pure Lean specification `f`.
* Only safe definitions (`ConstantInfo.defnInfo` with `safety == .safe`) may carry
  `@[extern_certified]`; theorems, axioms, and unsafe/partial declarations are rejected
  fail-closed.
* Multiple `@[extern_certified]` attributes may be stacked on one `def` (one per ISA
  tier, e.g. `modern` scalar ADX/BMI2 and `avx512` 8-wide EVEX) so `IxCC` selects the
  strongest certified implementation permitted by `--isa`.

## Syntax

```lean
@[extern_certified "ixmp_add_n" modern]
@[extern_certified "ixmp_add_n" modern 4 0 1 0]
@[extern_certified "ixmp_add_n" modern 4 0 1 0 ct]
@[extern_certified "ixmp_add_n" modern 4 0 1 0 ct IxCC.X86.IxMP.KernelBridge.ixmpKernel_add_n_safeSteps]
```

Fields:
1. `symbolName : String` (non-empty NUL-free UTF-8 ELF symbol name)
2. `requiredIsa : base | modern | avx512`
3. Optional ABI tuple: `regArity stackParamWords retRegs maxStackBytes`
4. Optional `ct` flag (marks `abi.ctRequired := true`)
5. Optional `refTheoremName : Name` (must resolve to a theorem when supplied)
-/

set_option autoImplicit false

namespace IxCC.ExternCertified

open Lean

/-- Target ISA tier required by an `@[extern_certified]` annotation. -/
inductive RequiredIsaTier where
  | base
  | modern
  | avx512
  deriving BEq, DecidableEq, Repr, Inhabited

namespace RequiredIsaTier

def toString : RequiredIsaTier → String
  | .base => "base"
  | .modern => "modern"
  | .avx512 => "avx512"

def defaultFeatureMask : RequiredIsaTier → UInt64
  | .base => X86.isaMaskBase
  | .modern => X86.isaMaskAdxBmi2
  | .avx512 => X86.isaMaskAvx512Ntt

def rank : RequiredIsaTier → Nat
  | .base => 0
  | .modern => 1
  | .avx512 => 2

/-- Whether a host/target ISA mask admits this required tier. -/
def allowedByMask (req : RequiredIsaTier) (allowedMask : UInt64) : Bool :=
  (req.defaultFeatureMask &&& (~~~allowedMask)) == 0

end RequiredIsaTier

/-- Sidecar metadata record attached to a pure Lean `def` by `@[extern_certified ...]`. -/
structure Entry where
  /-- Fully qualified Lean declaration name of the pure specification `f`. -/
  declName : Name
  /-- External ELF / `.ixffi` symbol name. -/
  symbolName : String
  /-- Minimum ISA tier required by the external implementation. -/
  requiredIsa : RequiredIsaTier
  /-- Declared System V AMD64 ABI contract (matching `IxCC.X86.ExternAbi`). -/
  abi : X86.ExternAbi
  /-- Optional Lean refinement theorem name certifying `symbolName` refines `declName`. -/
  refTheoremName : Option Name := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Environment state mapping each annotated Lean declaration name to its registered
`@[extern_certified]` entries (allowing one entry per ISA tier). -/
abbrev State := NameMap (List Entry)

initialize externCertifiedExt : SimpleScopedEnvExtension Entry State ←
  registerSimpleScopedEnvExtension {
    name := `ixccExternCertifiedExtension
    addEntry := fun s e =>
      let prev := s.find? e.declName |>.getD []
      let filtered := prev.filter fun p => p.requiredIsa != e.requiredIsa || p.symbolName != e.symbolName
      s.insert e.declName (e :: filtered)
    initial := {}
  }

/-! ## Attribute Parser (`nonReservedSymbol` — Zero Global Keyword Pollution) -/

namespace AttrSyntax

open Lean.Parser

def isaTierToken := leading_parser
  nonReservedSymbol "base" <|> nonReservedSymbol "modern" <|> nonReservedSymbol "avx512"

def ctFlagToken := leading_parser
  nonReservedSymbol "ct"

/-- Optional explicit ABI tuple: `regArity stackParamWords retRegs maxStackBytes`. -/
def abiTuple := leading_parser
  ppSpace >> numLit >> ppSpace >> numLit >> ppSpace >> numLit >> ppSpace >> numLit

/-- `@[extern_certified "symbol" (base|modern|avx512) [regArity stackWords retRegs maxStack] [ct] [refTheorem]]`. -/
def extern_certified := leading_parser
  nonReservedSymbol "extern_certified" >>
  ppSpace >> strLit >>
  ppSpace >> isaTierToken >>
  optional abiTuple >>
  optional (ppSpace >> ctFlagToken) >>
  optional (ppSpace >> ident)

attribute [attr_parser] extern_certified

end AttrSyntax

private def parseIsaTier (stx : Syntax) : AttrM RequiredIsaTier := do
  let atom := stx[0]
  if !atom.isAtom then
    throwErrorAt stx "expected 'base', 'modern', or 'avx512' in @[extern_certified]"
  match atom.getAtomVal with
  | "base" => return .base
  | "modern" => return .modern
  | "avx512" => return .avx512
  | other =>
      throwErrorAt stx
        "invalid @[extern_certified] ISA tier '{other}' (expected 'base', 'modern', or 'avx512')"

private def parseAbiTuple (isa : RequiredIsaTier) (stx : Syntax) (ctRequired : Bool) :
    AttrM X86.ExternAbi := do
  if stx.isNone then
    return {
      regArity := 0
      argRegMask := 0
      stackParamWords := 0
      retRegs := 1
      maxStackBytes := 0
      isaFeatureMask := isa.defaultFeatureMask
      ctRequired
    }
  let tup := stx[0]
  let some regArity := tup[0].isNatLit?
    | throwErrorAt tup "expected regArity natural literal in @[extern_certified]"
  let some stackWords := tup[1].isNatLit?
    | throwErrorAt tup "expected stackParamWords natural literal in @[extern_certified]"
  let some retRegs := tup[2].isNatLit?
    | throwErrorAt tup "expected retRegs natural literal in @[extern_certified]"
  let some maxStack := tup[3].isNatLit?
    | throwErrorAt tup "expected maxStackBytes natural literal in @[extern_certified]"
  if regArity > 6 then
    throwErrorAt tup "invalid @[extern_certified] regArity {regArity} (must be <= 6)"
  if stackWords > X86.ExternAbi.maxStackParamWords then
    throwErrorAt tup "invalid @[extern_certified] stackParamWords {stackWords} (must be <= {X86.ExternAbi.maxStackParamWords})"
  if retRegs > 2 then
    throwErrorAt tup "invalid @[extern_certified] retRegs {retRegs} (must be <= 2)"
  if maxStack ≥ 2 ^ 64 then
    throwErrorAt tup "invalid @[extern_certified] maxStackBytes {maxStack} (must be < 2^64)"
  if maxStack % 8 != 0 then
    throwErrorAt tup "invalid @[extern_certified] maxStackBytes {maxStack} (must be a multiple of 8)"
  let regU8 := UInt8.ofNat regArity
  return {
    regArity := regU8
    argRegMask := X86.ExternAbi.defaultArgRegMask regU8
    stackParamWords := UInt8.ofNat stackWords
    retRegs := UInt8.ofNat retRegs
    maxStackBytes := UInt64.ofNat maxStack
    isaFeatureMask := isa.defaultFeatureMask
    ctRequired
  }

initialize registerBuiltinAttribute {
  name := `extern_certified
  descr := "Attach certified Argument-Carrying FFI metadata to a pure Lean def without altering its body"
  add := fun declName stx kind => do
    unless kind == AttributeKind.global do
      throwError "@[extern_certified] must be a global attribute"
    let env ← getEnv
    let lookupEnv := env.setExporting false
    match lookupEnv.find? declName with
    | some (.defnInfo d) =>
        unless d.safety == .safe do
          throwError "@[extern_certified] subject '{declName}' must be a safe definition"
    | some _ =>
        throwError "@[extern_certified] can only be applied to a safe definition, got '{declName}'"
    | none =>
        throwUnknownConstant declName
    let some symbolName := stx[1].isStrLit?
      | throwErrorAt stx "expected string literal symbolName in @[extern_certified]"
    unless X86.validExternSymbolName symbolName do
      throwErrorAt stx "invalid @[extern_certified] symbolName '{symbolName}' (must be non-empty NUL-free UTF-8)"
    let requiredIsa ← parseIsaTier stx[2]
    let ctRequired := !stx[4].isNone
    let abi ← parseAbiTuple requiredIsa stx[3] ctRequired
    let refTheoremName? ←
      if stx[5].isNone then
        pure none
      else
        let thmId : Ident := ⟨stx[5][0]⟩
        let fullThm ← Lean.resolveGlobalConstNoOverload thmId
        match lookupEnv.find? fullThm with
        | some (.thmInfo _) => pure (some fullThm)
        | some _ =>
            throwErrorAt thmId "@[extern_certified] refTheoremName '{fullThm}' must be a theorem"
        | none => throwUnknownConstant fullThm
    let entry : Entry := {
      declName
      symbolName
      requiredIsa
      abi
      refTheoremName := refTheoremName?
    }
    modifyEnv fun env => externCertifiedExt.addEntry env entry
}

/-! ## Environment Inspection & `.ixffi` Manifest / Table Lookup Helpers -/

/-- All `@[extern_certified]` entries registered on `declName` in `env`. -/
def getEntries (env : Environment) (declName : Name) : List Entry :=
  (externCertifiedExt.getState env).find? declName |>.getD []

/-- Whether `declName` carries at least one `@[extern_certified]` entry in `env`. -/
def isExternCertified (env : Environment) (declName : Name) : Bool :=
  !(getEntries env declName).isEmpty

/-- All `@[extern_certified]` entries registered across `env`, sorted deterministically
by `(declName.toString, requiredIsa.rank, symbolName)`. -/
def getAllEntries (env : Environment) : List Entry :=
  let all := (externCertifiedExt.getState env).foldl (init := []) fun acc _ es => es ++ acc
  all.mergeSort fun a b =>
    if a.declName.toString != b.declName.toString then a.declName.toString < b.declName.toString
    else if a.requiredIsa.rank != b.requiredIsa.rank then a.requiredIsa.rank < b.requiredIsa.rank
    else a.symbolName ≤ b.symbolName

/-- Look up the highest-tier `@[extern_certified]` entry for `declName` admitted by
`allowedMask` (e.g. `X86.isaMaskBase`, `X86.isaMaskModern`, `X86.isaMaskAvx512`). -/
def lookupEntry (env : Environment) (declName : Name) (allowedMask : UInt64) : Option Entry :=
  let matching := (getEntries env declName).filter fun e => e.requiredIsa.allowedByMask allowedMask
  matching.foldl (init := none) fun best e =>
    match best with
    | none => some e
    | some prev => if e.requiredIsa.rank > prev.requiredIsa.rank then some e else some prev

/-- Match an `@[extern_certified]` entry in `env` against a verified `X86.ExternTable`
for `declName` under `allowedMask` (matching `declName.toString` in `table` and verifying
exact `symbolName` agreement). -/
def lookupInExternTable (env : Environment) (table : X86.ExternTable)
    (declName : Name) (allowedMask : UInt64) : Option (Nat × X86.ExternEntry) := do
  let e ← lookupEntry env declName allowedMask
  let (idx, found) ← table.lookup? allowedMask none (some declName.toString)
  if found.blob.symbolName == e.symbolName then some (idx, found) else none

/-- Build an `X86.ExternTable` from decoded & structurally validated `.ixffi` artifacts.
Fails closed on any artifact whose `codeHash64`, Pure-`v7` STARK envelope, or ABI is invalid,
and rejects duplicate keys via `ExternTable.insert`.

**SECURITY (`P2-11`):** Strips unverified `declNames` (`declNames := []`) rather than
attaching `@[extern_certified]` declaration names by unauthenticated `symbolName`; entries
bind ONLY by content-addressed 64-byte `specConstAddr`. Callers admitting grounded externs
MUST verify the Pure-`v7` STARK proof and pinned VK via
`IxCCArgument.AccFfi.verifyAccFfiProduction`. -/
def buildExternTableFromArtifacts (_env : Environment)
    (artifacts : Array X86.AccFfiArtifact) : Except String X86.ExternTable := do
  let mut tbl : X86.ExternTable := .empty
  for art in artifacts do
    let blob ← art.toExternBlob
    tbl ← tbl.insert {
      blob
      specConstAddr := some art.claim.specConstAddr
      declNames := []
      adapterTag := "direct"
    }
  return tbl

/-- Decode raw `.ixffi` file bytes into a structurally validated `X86.ExternEntry` (checking
canonical wire format, `B2M16(codeBytes) == codeHash64`, non-header-only `F9 00`/`F9 02`
envelope framing, and `ExternBlob.wellFormed`).
**SECURITY:** Does NOT verify the cryptographic Pure-`v7` STARK proof or VK pin (verify
arbitrary external `.ixffi` STARK proofs via `IxCCArgument.AccFfi.verifyAccFfiProduction`).
Defaults `declNames := []` so external blobs bind only by content-addressed `specConstAddr`. -/
def loadIxffiEntry (rawBytes : ByteArray) (declNames : List String := [])
    (adapterTag : String := "direct") : Except String X86.ExternEntry := do
  let art ← X86.decodeAccFfiArtifact rawBytes
  let blob ← art.toExternBlob
  return {
    blob
    specConstAddr := some art.claim.specConstAddr
    declNames := declNames
    adapterTag := adapterTag
  }

end IxCC.ExternCertified
