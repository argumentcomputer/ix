module
public import Cli
public import Ix.Cli.Options
public import Ix.Frontend
public import Ix.Frontend.Circuit.Entry
public import Ix.Frontend.Circuit.IxonLite

/-! # `ix elab`: Deterministic Frontend Elaboration & `ElabClaim` CLI

Parses and elaborates a `.ix` source file using `Ix.Frontend` (pure parser,
Tarjan SCC scheduler, elaborator, canonicalizer, and Ixon v5 / `E12-lite`
compiler), emitting:
- canonical `Ixon.ElabClaim` (`0xE8 0x0B | 04 03`) bytes (`--claim-out`),
- compiled `.ixe` environment bytes (`--out`),
- canonical `Stx` wire stream (`--stx-out`),
and/or fail-closed verifying an existing `ElabClaim` against `<source.ix>`
(`--verify-claim`) across all four commitment kinds (`parseOnly`, `alphaEnv`,
`ixonEnv`, `singleConst`).

By default the elaborator never adds the decision-oracle axiom `_Ix.decideCert : ∀ (p : Prop), p`:
a `norm_num`/`ring`/`omega` goal with no proof term is an error. `--decide-oracle` opts in
(`buildOracleEnv`); it emits an environment that contains the axiom and no claim. -/

public section

namespace Ix.Cli.ElabCmd

open Ix.Cli.Options

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab
open Ix.Frontend.Circuit.Wire
open Ix.Frontend.Circuit.Entry
open Ix.Frontend.Circuit.IxonLite

private def parseKindFlag (s : String) : Except String Ixon.ElabOutputKind :=
  match s with
  | "parse" | "parseOnly"     => .ok .parseOnly
  | "alpha" | "alphaEnv"      => .ok .alphaEnv
  | "ixon" | "ixonEnv"        => .ok .ixonEnv
  | "single" | "singleConst"  => .ok .singleConst
  | other => .error s!"elab: unknown --kind '{other}' (expected parse|alpha|ixon|single)"

private def kindLabel : Ixon.ElabOutputKind → String
  | .parseOnly   => "parseOnly"
  | .alphaEnv    => "alphaEnv"
  | .ixonEnv     => "ixonEnv"
  | .singleConst => "singleConst"

private def toHexLower (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun b =>
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    let ch (d : Nat) : Char :=
      if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))
    [ch hi, ch lo]

/-- Fail-closed verification of an `Ixon.ElabClaim` against UTF-8 source text across all four
    commitment kinds (`parseOnly`, `alphaEnv`, `ixonEnv`, `singleConst`).
    For `ixonEnv` and `singleConst`, compiler mode is read directly from `claim.fullCompiler`
    (`FLAG_FULL_COMPILER = 0x10`): `false` dispatches to circuit-certified E12-lite, `true`
    dispatches to the host-only full compiler. Passing `requireLite := true` fails closed if
    `claim.fullCompiler` is set. -/
def verifyElabClaimAnyKind (claimBytes : ByteArray) (srcText : String)
    (requireLite : Bool := false) : Except String Bool := do
  let claim ← Ixon.ElabClaim.de claimBytes
  if requireLite && claim.fullCompiler then
    throw "elab: claim carries FLAG_FULL_COMPILER (host full compiler); refused under --lite"
  let claimWire := byteListOfByteArray claimBytes
  let srcWire := byteListOfByteArray srcText.toUTF8
  match claim.kind with
  | .parseOnly =>
    pure (verifyParse claimWire srcWire == 1)
  | .alphaEnv =>
    pure (verifyElab claimWire srcWire == 1)
  | .ixonEnv =>
    if !claim.fullCompiler then
      pure (verifyElabIxonLite claimWire srcWire == 1)
    else
      verifyElabClaimPure claim srcText
  | .singleConst =>
    if claim.importsAddr.isSome || claim.exportsAddr.isSome then
      pure false
    else if !claim.fullCompiler then
      pure (verifyElabSingleConstLite claimWire srcWire == 1)
    else do
      if hashSourceText srcText != claim.sourceAddr then
        return false
      let (stx, _pEnv) ← parseModuleWithEnv srcText "<input>" defaultParserEnv
      if let some expStx := claim.syntaxAddr then
        if hashSyntax stx != expStx then
          return false
      let modIdx ← buildModuleIndex stx
      match lastElem? modIdx.decls.toList with
      | none => pure false
      | some lastDecl =>
        let elabEnv ← elabModuleSyntax stx IxElabEnv.empty claim.seedPrelude
        let (ixonEnv, _cenv) ← compileElabEnvToIxon elabEnv
        match ixonEnv.getAddr? (Ix.Frontend.Name.rehash lastDecl.fullName) with
        | none => pure false
        | some addr =>
          let claimable := IxVM.ClaimHarness.claimableConsts ixonEnv
          pure (claimable.contains addr && addr == claim.outputAddr)

/-- Build a canonical `Ixon.ElabClaim` plus optional compiled `Ixon.Env` and `Stx` wire bytes. -/
def buildElabArtifacts (srcText : String) (fileName : String)
    (kind : Ixon.ElabOutputKind) (seedPrelude : Bool)
    (withSyntax withExports useLite : Bool) :
    Except String (Ixon.ElabClaim × ByteArray × Option Ixon.Env × Nat) := do
  let srcBytes := srcText.toUTF8
  let sourceAddr := Address.blake3Pure srcBytes
  let (stx, _pEnv) ← parseModuleWithEnv srcText fileName defaultParserEnv
  let stxWire := encodeSyntaxAcc stx .nil
  let stxBytes := byteListToByteArray stxWire
  let stxAddr := Address.blake3Pure stxBytes
  match kind with
  | .parseOnly =>
    if withSyntax || withExports then
      throw "elab: --with-syntax and --with-exports are unsupported for --kind parse"
    let claim : Ixon.ElabClaim := {
      kind := .parseOnly
      seedPrelude := false
      sourceAddr
      outputAddr := stxAddr
      importsAddr := none
      syntaxAddr := none
      exportsAddr := none
    }
    return (claim, stxBytes, none, 0)
  | .alphaEnv =>
    let elabEnv ←
      match Ix.Frontend.Elab.elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude with
      | .ok env => .ok env
      | .error err => .error s!"elab (CorePure): {err}"
    let some alphaWire := encodeAlphaEnv? elabEnv
      | throw "elab: failed to encode canonical alphaEnv wire stream"
    let alphaBytes := byteListToByteArray alphaWire
    let outputAddr := Address.blake3Pure alphaBytes
    let exportsAddr ←
      if withExports then
        match hashExportsHost? elabEnv with
        | some a => pure (some a)
        | none => throw "elab: failed to encode canonical exports table"
      else pure none
    let claim : Ixon.ElabClaim := {
      kind := .alphaEnv
      seedPrelude
      sourceAddr
      outputAddr
      importsAddr := none
      syntaxAddr := if withSyntax then some stxAddr else none
      exportsAddr
    }
    return (claim, stxBytes, none, elabEnv.constOrder.length)
  | .ixonEnv =>
    if useLite then
      let elabEnv ←
        match Ix.Frontend.Elab.elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude with
        | .ok env => .ok env
        | .error err => .error s!"elab (CorePure): {err}"
      let liteEnv ← compileClosedEnvLite elabEnv
      let ixonEnv ← ixonLiteEnvToIxonEnv liteEnv (some elabEnv)
      let some rootDig := canonicalMerkleRoot liteEnv.claimable
        | throw "elab: no claimable constants in E12-lite environment"
      let outputAddr := addressOfDigestWords rootDig
      let exportsAddr ←
        if withExports then
          match hashExportsHost? elabEnv with
          | some a => pure (some a)
          | none => throw "elab: failed to encode canonical exports table"
        else pure none
      let claim : Ixon.ElabClaim := {
        kind := .ixonEnv
        seedPrelude
        fullCompiler := false
        sourceAddr
        outputAddr
        importsAddr := none
        syntaxAddr := if withSyntax then some stxAddr else none
        exportsAddr
      }
      return (claim, stxBytes, some ixonEnv, liteEnv.consts.length)
    else
      if withExports then
        throw "elab: --with-exports is unsupported for non-lite --kind ixon (pass --lite or omit --with-exports)"
      let elabEnv ← elabModuleSyntax stx IxElabEnv.empty seedPrelude
      let (ixonEnv, _cenv) ← compileElabEnvToIxon elabEnv
      let outputAddr ← hashIxonEnv ixonEnv
      let claim : Ixon.ElabClaim := {
        kind := .ixonEnv
        seedPrelude
        fullCompiler := true
        sourceAddr
        outputAddr
        importsAddr := none
        syntaxAddr := if withSyntax then some stxAddr else none
        exportsAddr := none
      }
      return (claim, stxBytes, some ixonEnv, ixonEnv.consts.size)
  | .singleConst =>
    if withExports then
      throw "elab: --with-exports is unsupported for --kind single"
    if useLite then
      let elabEnv ←
        match Ix.Frontend.Elab.elabModuleSyntaxCorePure stx IxElabEnv.empty seedPrelude with
        | .ok env => .ok env
        | .error err => .error s!"elab (CorePure): {err}"
      let liteEnv ← compileClosedEnvLite elabEnv
      let ixonEnv ← ixonLiteEnvToIxonEnv liteEnv (some elabEnv)
      let some (_, targetDig) := resolveSingleConstTarget stx liteEnv
        | throw "elab: no claimable final user declaration in E12-lite environment"
      let outputAddr := addressOfDigestWords targetDig
      let claim : Ixon.ElabClaim := {
        kind := .singleConst
        seedPrelude
        fullCompiler := false
        sourceAddr
        outputAddr
        importsAddr := none
        syntaxAddr := if withSyntax then some stxAddr else none
        exportsAddr := none
      }
      return (claim, stxBytes, some ixonEnv, liteEnv.consts.length)
    else
      let modIdx ← buildModuleIndex stx
      let some lastDecl := lastElem? modIdx.decls.toList
        | throw "elab: no user declarations in module"
      let elabEnv ← elabModuleSyntax stx IxElabEnv.empty seedPrelude
      let (ixonEnv, _cenv) ← compileElabEnvToIxon elabEnv
      let some outputAddr := ixonEnv.getAddr? (Ix.Frontend.Name.rehash lastDecl.fullName)
        | throw s!"elab: constant '{lastDecl.fullName}' missing from compiled Ixon.Env"
      let claimable := IxVM.ClaimHarness.claimableConsts ixonEnv
      if !claimable.contains outputAddr then
        throw s!"elab: constant '{lastDecl.fullName}' is not claimable (unsafe/partial/inert)"
      let claim : Ixon.ElabClaim := {
        kind := .singleConst
        seedPrelude
        fullCompiler := true
        sourceAddr
        outputAddr
        importsAddr := none
        syntaxAddr := if withSyntax then some stxAddr else none
        exportsAddr := none
      }
      return (claim, stxBytes, some ixonEnv, ixonEnv.consts.size)

/-- Names of the axioms of a compiled environment, sorted: every named constant whose record is
    an axiom, read from the record's own tag and not from the display metadata. -/
def envAxiomNames (env : Ixon.Env) : Array String :=
  let names := env.named.fold (init := (#[] : Array String)) fun acc name named =>
    match (env.consts.get? named.addr).map (·.peekTag) with
    | some (.ok .axio) => acc.push (toString name)
    | _                => acc
  names.qsort (· < ·)

/-- What `ixck check` will make of an environment `ix elab` wrote, said at the time it is
    written. The seeded prelude is not Lean's `Init`: its `Nat`/`Char`/`String` primitives (and,
    on demand, the order relations and `Decidable` instances) are axioms, which IxCK declines as
    non-standard, and it rejects some of the prelude's own auxiliary declarations. No role
    binding is attached, so the best outcome is a partial check. -/
def kernelNotes (env : Ixon.Env) (seedPrelude : Bool) : List String :=
  let axioms := envAxiomNames env
  let axiomNote : List String :=
    if axioms.isEmpty then []
    else [s!"[elab] note: {axioms.size} axiom(s) in this environment: {String.intercalate ", " axioms.toList}. 'ixck check' declines every non-standard axiom and blocks each declaration that depends on one."]
  let preludeNote : List String :=
    if seedPrelude then
      ["[elab] note: elaborated over the seeded Ix prelude, which is not Lean's Init. 'ixck check' does not accept this environment: besides the axioms it rejects some of the prelude's own declarations (docs/quickstart.md). --no-prelude elaborates a module that declares everything it uses."]
    else []
  axiomNote ++ preludeNote ++
    ["[elab] note: no role binding is attached, so 'ixck check' runs the per-declaration checks only and reports a partial check (exit 4) when all of them pass."]

/-- Opt-in oracle elaboration (`ix elab --decide-oracle`). The source is elaborated by the monadic
    elaborator from an environment that already holds `axiom _Ix.decideCert : ∀ (p : Prop), p`
    (`enableDecisionOracle`), so `norm_num`, `ring` and `omega` may close with it the goals they
    have no proof term for. The returned environment always contains that axiom under its name,
    which is its marker: `ixck check` declines it and blocks every declaration that depends on it.
    No `ElabClaim` is built here: the claim format has no bit that records the oracle, so a claim
    could not carry the marker. Returns the `Stx` wire bytes and the compiled environment. -/
def buildOracleEnv (srcText : String) (fileName : String) (seedPrelude : Bool) :
    Except String (ByteArray × Ixon.Env) := do
  let (stx, _pEnv) ← parseModuleWithEnv srcText fileName defaultParserEnv
  let stxBytes := byteListToByteArray (encodeSyntaxAcc stx .nil)
  let elabEnv ← elabModuleSyntax stx (enableDecisionOracle IxElabEnv.empty) seedPrelude
  let (ixonEnv, _cenv) ← compileElabEnvToIxon elabEnv
  if (ixonEnv.getAddr? (Ix.Frontend.Name.rehash decisionCertName)).isNone then
    throw "elab: the oracle marker '_Ix.decideCert' is missing from the compiled environment"
  return (stxBytes, ixonEnv)

/-- `ix elab --decide-oracle`: write the environment (and syntax) only, and say on every output
    channel that the oracle axiom is in it. Every claim-related flag is refused. -/
private def runElabOracle (p : Cli.Parsed) (srcPath srcText : String) : IO UInt32 := do
  let refused : List String :=
    (if p.hasFlag "lite" then ["--lite"] else []) ++
    (if p.hasFlag "with-syntax" then ["--with-syntax"] else []) ++
    (if p.hasFlag "with-exports" then ["--with-exports"] else []) ++
    (if (p.flag? "claim-out").isSome then ["--claim-out"] else []) ++
    (if (p.flag? "kind").isSome then ["--kind"] else [])
  if !refused.isEmpty then
    IO.eprintln s!"[elab] error: --decide-oracle cannot be combined with {String.intercalate ", " refused}: it emits an Ixon environment only (--out, --stx-out), never an ElabClaim, and only from the default (non-lite) elaborator"
    return 1
  let seedPrelude := !p.hasFlag "no-prelude"
  match buildOracleEnv srcText srcPath seedPrelude with
  | .error err =>
    IO.eprintln s!"[elab] error: {err}"
    return 1
  | .ok (stxBytes, ixonEnv) =>
    if let some stxOutFlag := p.flag? "stx-out" then
      IO.FS.writeBinFile (stxOutFlag.as! String) stxBytes
    if let some outFlag := p.flag? "out" then
      let ixeBytes ← IO.ofExcept (Ixon.serEnv ixonEnv)
      IO.FS.writeBinFile (outFlag.as! String) ixeBytes
    if p.hasFlag "json" then
      let j := Lean.Json.mkObj [
        ("ok", .bool true),
        ("kind", .str "ixonEnv"),
        ("consts", .num ixonEnv.consts.size),
        ("decideOracle", .bool true),
        ("oracleAxiom", .str "_Ix.decideCert"),
        ("claim", .null),
        ("axioms", .arr ((envAxiomNames ixonEnv).map Lean.Json.str)),
        ("preludeSeeded", .bool seedPrelude),
        ("roleBinding", .bool false)
      ]
      IO.println j.compress
    else
      IO.println s!"[elab] {srcPath} (ixonEnv, DECISION ORACLE ON): {ixonEnv.consts.size} const(s), no claim"
      IO.println "[elab] oracle axiom '_Ix.decideCert : ∀ (p : Prop), p' is in this environment: it is inconsistent, 'ixck check' declines it and blocks every declaration that depends on it"
      for line in kernelNotes ixonEnv seedPrelude do IO.println line
    return 0

def runElab (p : Cli.Parsed) : IO UInt32 := do
  let some srcPathArg := p.positionalArg? "source"
    | p.printError "error: must specify input .ix source file"
      return exitUsage
  let srcPath := srcPathArg.as! String
  let srcText ← IO.FS.readFile srcPath
  let useLite := p.hasFlag "lite"
  let asJson := p.hasFlag "json"
  let decideOracle := p.hasFlag "decide-oracle"
  if decideOracle && (p.flag? "verify-claim").isSome then
    IO.eprintln "[elab] error: --decide-oracle cannot be combined with --verify-claim: no ElabClaim is made or replayed for an oracle environment"
    return 1
  if decideOracle then
    return ← runElabOracle p srcPath srcText
  if let some claimPathFlag := p.flag? "verify-claim" then
    let claimPath := claimPathFlag.as! String
    let claimBytes ← IO.FS.readBinFile claimPath
    match verifyElabClaimAnyKind claimBytes srcText useLite with
    | .error err =>
      IO.eprintln s!"[elab] verify error: {err}"
      return exitError
    | .ok true =>
      let claim ← IO.ofExcept (Ixon.ElabClaim.de claimBytes)
      let modeLabel := if claim.fullCompiler then "full" else "lite"
      if asJson then
        let j := Lean.Json.mkObj [
          ("ok", .bool true),
          ("checkOnly", .bool true),
          ("checkKind", .str "native-elab-claim-replay"),
          ("proofVerified", .bool false),
          ("typingChecked", .bool false),
          ("theorem", .null),
          ("kind", .str (kindLabel claim.kind)),
          ("compilerMode", .str modeLabel),
          ("claimCommit", .str (toHexLower claim.commit.hash)),
          ("sourceAddr", .str (toHexLower claim.sourceAddr.hash)),
          ("outputAddr", .str (toHexLower claim.outputAddr.hash))
        ]
        IO.println j.compress
      else
        IO.println s!"[elab] CLAIM CHECK MATCHED ({kindLabel claim.kind}, mode={modeLabel}) claim={toHexLower claim.commit.hash}"
        IO.println "[elab] note: native frontend elaboration/commitment replay only — no typing judgment, no frontend circuit proof, not an end-to-end certified proof acceptance (theorem: none)"
      return exitOk
    | .ok false =>
      IO.eprintln s!"[elab] REJECTED claim {claimPath} against {srcPath}"
      return exitError
  let seedPrelude := !p.hasFlag "no-prelude"
  let withSyntax := p.hasFlag "with-syntax"
  let withExports := p.hasFlag "with-exports"
  let kindStr := ((p.flag? "kind").map (·.as! String)).getD "ixon"
  let kind ← match parseKindFlag kindStr with
    | .ok k => pure k
    | .error e =>
      p.printError e
      return exitUsage
  -- Validate `--out` compatibility before elaborating or writing any sidecar files.
  if p.hasFlag "out" then
    let canEmitEnv := kind == .ixonEnv || kind == .singleConst
    unless canEmitEnv do
      p.printError "error: -o/--out requires --kind ixon|single"
      return exitUsage
  let (claim, stxBytes, ixonEnv?, constCount) ←
    match buildElabArtifacts srcText srcPath kind seedPrelude withSyntax withExports useLite with
    | .ok res => pure res
    | .error err =>
      IO.eprintln s!"[elab] error: {err}"
      return exitError
  if let some outFlag := p.flag? "out" then
    let outPath := outFlag.as! String
    match ixonEnv? with
    | some ixonEnv =>
      let ixeBytes ← IO.ofExcept (Ixon.serEnv ixonEnv)
      writeAtomic outPath ixeBytes
    | none =>
      IO.eprintln "[elab] error: --out requires --kind ixon|single"
      return exitUsage
  if let some stxOutFlag := p.flag? "stx-out" then
    writeAtomic (stxOutFlag.as! String) stxBytes
  let claimBytes := Ixon.ElabClaim.ser claim
  if let some claimOutFlag := p.flag? "claim-out" then
    writeAtomic (claimOutFlag.as! String) claimBytes
  if asJson then
    -- For an Ixon environment (`--kind ixon|single` without `--lite`): what `ixck check` will
    -- meet in it (`kernelNotes`).
    let kernelFields : List (String × Lean.Json) :=
      match ixonEnv? with
      | some ixonEnv =>
        [("axioms", .arr ((envAxiomNames ixonEnv).map Lean.Json.str)),
         ("preludeSeeded", .bool seedPrelude),
         ("roleBinding", .bool false)]
      | none => []
    let j := Lean.Json.mkObj ([
      ("ok", .bool true),
      ("kind", .str (kindLabel claim.kind)),
      ("consts", .num constCount),
      ("claimBytes", .num claimBytes.size),
      ("claimCommit", .str (toHexLower claim.commit.hash)),
      ("sourceAddr", .str (toHexLower claim.sourceAddr.hash)),
      ("outputAddr", .str (toHexLower claim.outputAddr.hash))
    ] ++ kernelFields)
    IO.println j.compress
  else
    IO.println s!"[elab] {srcPath} ({kindLabel claim.kind}): {constCount} const(s), claim={claimBytes.size} B"
    IO.println s!"[elab] sourceAddr  {toHexLower claim.sourceAddr.hash}"
    IO.println s!"[elab] outputAddr  {toHexLower claim.outputAddr.hash}"
    IO.println s!"[elab] claimCommit {toHexLower claim.commit.hash}"
    if let some ixonEnv := ixonEnv? then
      for line in kernelNotes ixonEnv seedPrelude do IO.println line
  return exitOk

end Ix.Cli.ElabCmd

open Ix.Cli.ElabCmd Ix.Cli.Options in
def elabCmd : Cli.Cmd :=
  withFlags `[Cli|
    "elab" VIA runElab;
    "Parse, elaborate, and emit/verify content-addressed ElabClaim (0xE8 0x0B) artifacts for .ix sources"

    FLAGS:
      kind : String; "Output commitment kind: parse | alpha | ixon (default) | single."
      "no-prelude"; "Do not seed the Ix core prelude. The prelude is not Lean's Init: its Nat/Char/String primitives are axioms, and ixck check does not accept an environment elaborated over it."
      "with-syntax"; "Include canonical syntaxAddr (flags |= 0x04) in the emitted ElabClaim."
      "with-exports"; "Include canonical exportsAddr (flags |= 0x08) in the emitted ElabClaim."
      lite; "Use the self-contained first-order E12-lite Ixon v5 compiler (closed non-mutual modules)."
      "stx-out" : String; "Write canonical Stx wire bytes to path."
      "claim-out" : String; "Write canonical ElabClaim (0xE8 0x0B | 04 03) bytes to path."
      "verify-claim" : String; "Fail-closed check of an existing ElabClaim file by native frontend replay (commitments only; no typing judgment or certified proof acceptance)."
      "decide-oracle"; "UNSOUND opt-in: let norm_num/ring/omega close goals they have no proof term for with the axiom _Ix.decideCert : ∀ (p : Prop), p. The emitted environment contains that axiom (ixck declines it) and no ElabClaim is emitted. Off by default: such goals are errors."

    ARGS:
      source : String; "Input .ix source file."
  ] #[
    outFlag "Write compiled Ixon.Env (.ixe) bytes to path. No role binding is attached: ixck check on it is a partial check at best.",
    jsonFlag "Emit compact JSON summary to stdout."
  ]

end
