import IxDE.IxonData
import IxDE.Audit

/-!
# `IxDETests.IxonDataTest` — Ergonomic `.ixon` Data/Config Test Suite

Exercises:
1. Positive roundtrips (`parse -> elab -> IxON v6 + B2M16 == parse(print(val)) -> elab -> B2M16`)
   both with full explicit fields AND with `omitDefaults := true`.
2. Binary `IxON v6` decode -> schema-aware pretty-print -> re-parse -> re-elab -> identical `B2M16` `Address`
   (plus 1-bit tamper rejection on `CompiledData.wireBytes`).
3. Default-omission, field-reordering, whitespace/comment, `let`-unfolding, and `{ base with ... }`
   exact `64 B` `B2M16` address invariance.
4. Full realistic `IxDE.RepoConfig` and `IxDE.Infra.Bundle` `.ixon` configs
   (from `docs/0.7-ixde-plan.md` & `ixde-scout-terraform.md`), exercising `{ ... }`,
   `{ base with ... }`, omitted defaults, `.ctor` dot-shorthand, `[...]`, `#[...]`,
   `⟨a, b⟩`, `#<128-hex>` `B2M16` `Address`, `Nat` (incl. `> 2^64` `BigNatV6`), `Int`
   (negative & positive), `Bool`, `String` (with escapes), `ByteArray`, local `let`,
   and optional `schema TypeName` header.
5. Fail-closed negative controls: `sorry`, `admit`, `by` tactics, `calc`, `unsafe`,
   `partial`, `IO`, macros, lambdas, unknown field, duplicate field, missing required
   field, type mismatch, schema header mismatch, malformed `#hash` (64-hex legacy
   BLAKE3, short `#deadbeef`, 129-hex, uppercase hex, bad chars).

Zero JSON anywhere in `IxDE/**`.
-/

set_option autoImplicit false

namespace IxDETests.IxonDataTest

open IxDE.IxonData
open IxDE.IxonData.Schemas

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"[FAIL] {msg}")

private def expectOk {α : Type} (label : String) : Except IxonDataError α → IO α
  | .ok a => pure a
  | .error e => failIO s!"{label}: unexpected error: {e}"

private def expectErr {α : Type} (label : String) (pred : IxonDataError → Bool)
    (res : Except IxonDataError α) : IO Unit :=
  match res with
  | .ok _ => failIO s!"{label}: expected REJECT, but ACCEPTED!"
  | .error e =>
    if pred e then pure ()
    else failIO s!"{label}: rejected with unexpected error variant: {repr e}"

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    failIO s!"{label}: got {repr actual}, expected {repr expected}"

private def hex128 (fill : Char) (tail : String := "") : String :=
  let prefixLen := 128 - tail.length
  String.ofList (List.replicate prefixLen fill) ++ tail

/-- Verify full roundtrip:
`parse -> elab -> compile (IxON v6 + 64B B2M16)`
`== decode binary -> print (explicit & omitDefaults) -> parse -> elab -> compile (same B2M16)`! -/
private def verifyFullRoundtrip (label : String) (env : SchemaEnv) (src : String)
    (expected? : Option DataType := none) : IO CompiledData := do
  let (ty, val, comp1) ← expectOk s!"{label}: compileSource" (compileSource env src expected?)
  assertEq s!"{label}: B2M16 address width == 64" comp1.address.hash.size 64
  -- 1. Binary IxON v6 decode + explicit print -> re-parse -> exact same B2M16!
  let (decodedVal, printedFull) ← expectOk s!"{label}: decodeAndPrint(full)" <|
    decodeAndPrint env ty comp1 { includeSchemaHeader := true, omitDefaults := false }
  if decodedVal != val then
    failIO s!"{label}: decoded DataVal != original DataVal"
  let (_, _, compFull) ← expectOk s!"{label}: recompile(full)" <|
    compileSource env printedFull (some ty)
  assertEq s!"{label}: full roundtrip B2M16 match" compFull.address comp1.address
  assertEq s!"{label}: full roundtrip wireBytes match" compFull.wireBytes comp1.wireBytes
  -- 2. Default-elided ergonomic print -> re-parse -> exact same B2M16!
  let (_, printedShort) ← expectOk s!"{label}: decodeAndPrint(omitDefaults)" <|
    decodeAndPrint env ty comp1 { includeSchemaHeader := true, omitDefaults := true }
  let (_, _, compShort) ← expectOk s!"{label}: recompile(omitDefaults)" <|
    compileSource env printedShort (some ty)
  assertEq s!"{label}: omitDefaults roundtrip B2M16 match" compShort.address comp1.address
  assertEq s!"{label}: omitDefaults roundtrip wireBytes match" compShort.wireBytes comp1.wireBytes
  -- 3. 1-bit tamper on wireBytes MUST fail closed in `decodeCompiled`!
  if comp1.wireBytes.size > 0 then
    let b0 := comp1.wireBytes.data[0]!
    let tamperedBytes := ByteArray.mk (comp1.wireBytes.data.set! 0 (b0 ^^^ 1))
    let tamperedComp := { comp1 with wireBytes := tamperedBytes }
    expectErr s!"{label}: 1-bit tamper rejected" (fun e => match e with | .decodeError _ => true | _ => false) <|
      decodeCompiled env ty tamperedComp
  return comp1

def runAll : IO Unit := do
  IO.println "=== IxDE.IxonData Ergonomic .ixon Test Suite ==="
  let env := builtinEnv
  let mut passed : Nat := 0

  let hEnv    := hex128 'a' "0102"
  let hIxns   := hex128 'b' "0304"
  let hTrust1 := hex128 '1' "c0de"
  let hTrust2 := hex128 '2' "beef"
  let hDev    := hex128 'a' "0064"
  let hPrice  := hex128 '9' "c412"
  let hCedar  := hex128 '7' "8810"
  let hNixos  := hex128 '4' "119e"
  let hDlami  := hex128 'c' "0a3f"

  -- 1. Sample `IxDE.RepoConfig` — minimal (omitting all defaulted fields) vs explicit reordered!
  let repoMinimal := s!"
-- Minimal IxDE.RepoConfig omitting all 9 defaulted fields
schema IxDE.RepoConfig

\{ name := \"ix-0.7\" }
"
  let repoExplicit := s!"
schema IxDE.RepoConfig

let defaultBoundaries : Array String := #[\"flake.nix\", \"Cargo.toml\", \"docs/claims.md\"]
\{
  boundaryPaths := defaultBoundaries,
  trustedRoots := [],
  ixnsRoot := .none,
  envRoot := none,
  inlineProofMaxBytes := 614400,
  inlineMetadataMaxBytes := 65536,
  inlineProofs := .anchored,
  refFormat := .reftable,
  gitFormat := .sha256,
  name := \"ix-0.7\"
}
"
  let cRepoMin ← verifyFullRoundtrip "RepoConfig minimal" env repoMinimal
  let cRepoExp ← verifyFullRoundtrip "RepoConfig explicit+reordered+let" env repoExplicit
  assertEq "RepoConfig default-omission + reordering + let B2M16 invariance"
    cRepoMin.address cRepoExp.address
  assertEq "RepoConfig default-omission wireBytes identical"
    cRepoMin.wireBytes cRepoExp.wireBytes
  passed := passed + 3

  -- 2. Rich `IxDE.RepoConfig` with `#<128-hex>` `B2M16` addresses, `.some`, `[...]`, `#[...]`, and `{ base with ... }`
  let repoRich := s!"
schema IxDE.RepoConfig

let baseRepo : IxDE.RepoConfig := \{
  name := \"ix-monorepo\",
  gitFormat := .sha1,
  inlineProofs := .anchored,
  envRoot := .some #{hEnv}
}

\{ baseRepo with
  gitFormat := .sha256,
  ixnsRoot := some #{hIxns},
  trustedRoots := [#{hTrust1}, #{hTrust2}],
  boundaryPaths := #[\"flake.nix\", \"Cargo.toml\", \"docs/claims.md\", \"IxDE/lakefile.lean\"]
}
"
  let repoRichExpanded := s!"
schema IxDE.RepoConfig

\{
  name := \"ix-monorepo\",
  gitFormat := .sha256,
  refFormat := .reftable,
  inlineProofs := .anchored,
  inlineMetadataMaxBytes := 65536,
  inlineProofMaxBytes := 614400,
  envRoot := .some #{hEnv},
  ixnsRoot := .some #{hIxns},
  trustedRoots := [#{hTrust1}, #{hTrust2}],
  boundaryPaths := #[\"flake.nix\", \"Cargo.toml\", \"docs/claims.md\", \"IxDE/lakefile.lean\"]
}
"
  let cRich1 ← verifyFullRoundtrip "RepoConfig with-update" env repoRich
  let cRich2 ← verifyFullRoundtrip "RepoConfig expanded" env repoRichExpanded
  assertEq "RepoConfig `{ base with ... }` B2M16 invariance" cRich1.address cRich2.address
  passed := passed + 3

  -- 3. Full realistic `IxDE.Infra.Bundle` (from `docs/0.7-ixde-plan.md` §7.3 & `ixde-scout-terraform.md` §4!)
  let infraBundleSrc := s!"
-- infra/ixde-fleet.ixon (pure-data, elaborated against schema IxDE.Infra.Bundle)
schema IxDE.Infra.Bundle

let commonNet : NetSpec := \{
  access := .ssmAndTailscale \{ deviceCert := #{hDev} },
  allowedInbound := #[],
  enforceImdsV2 := true,
  publicIp := false
}

let defaultCost : CostPolicy := \{
  hardCapCents := 25000,
  warnPct := 75,
  idleReapMin := 90,
  maxLeaseHours := 12,
  maxKeepaliveMin := 240,
  stopOnCapHit := .stopAndAlert,
  priceTableAddr := #{hPrice},
  reconcileMode := .costExplorerAndCur \{ everyHours := 6, maxDriftPct := 5 },
  stopLaneBypass := true
}

\{
  accountId := \"123456789012\",
  project := .ix,
  regions := #[\"us-east-1\", \"us-east-2\", \"us-west-2\", \"eu-west-2\"],
  iamPolicy := .cedarChecked \{ policyAddr := #{hCedar}, requireEncryptedEbs := true },
  fleets := #[
    \{
      name := .xeonBuild,
      types := #[\"r8i.16xlarge\"],
      regions := #[\"us-east-1\", \"us-east-2\", \"us-west-2\"],
      market := .onDemand,
      image := .nixosAmi \{ closureAddr := #{hNixos} },
      rootEbs := \{ sizeGiB := 512, kind := .gp3, encrypted := true, kmsAlias := some \"alias/ixde\" },
      shutdown := .stop,
      net := commonNet,
      cost := \{ defaultCost with hardCapCents := 12000, idleReapMin := 60 }
    },
    \{
      name := .gpuBlackwell,
      types := #[\"g7e.8xlarge\", \"g7e.12xlarge\", \"g7e.24xlarge\", \"g6e.24xlarge\"],
      regions := #[\"us-east-1\", \"us-west-2\", \"eu-north-1\"],
      market := .onDemandOrReservation \{ useOpenFirst := true, maxReserveDays := 3 },
      image := .dlamiLayered \{
        baseFilter := \"Deep Learning Base OSS Nvidia Driver GPU AMI (Ubuntu 26.04)*\",
        cudaMajor := 13,
        nixProfileAddr := #{hDlami}
      },
      rootEbs := \{ sizeGiB := 256, kmsAlias := .some \"alias/ixde\" },
      shutdown := .stop,
      net := commonNet,
      cost := \{ defaultCost with hardCapCents := 5000000, idleReapMin := 45, maxLeaseHours := 24 }
    }
  ],
  storage := #[
    .s3Cas \{
      bucket := \"ixde-cas-v10\",
      region := \"us-east-1\",
      rules := #[
        \{ prefix := \"v10/epochs/\", objectLock := .governanceDays 365, tiering := .standardToGlacierIR 90 },
        \{ prefix := \"v10/cache/\", expireDays := some 21 }
      ]
    },
    .gitHost \{
      forgejo := \{ version := \"10.x\", instanceType := \"t4g.medium\" },
      inlineMaxKiB := 64
    }
  ],
  labels := [⟨\"env\", \"prod\"⟩, ⟨\"team\", \"argument\\ninfra\"⟩],
  budgetDeltaCents := -4250,
  extraSeed := ByteArray.mk #[0xde, 0xad, 0xbe, 0xef]
}
"
  let cInfra ← verifyFullRoundtrip "IxDE.Infra.Bundle full" env infraBundleSrc
  -- Confirm `ByteArray.ofHex` produces identical B2M16 address as `ByteArray.mk #[0xde, 0xad, 0xbe, 0xef]`
  let infraHexSeed := infraBundleSrc.replace "ByteArray.mk #[0xde, 0xad, 0xbe, 0xef]" "ByteArray.ofHex \"deadbeef\""
  let cInfraHex ← verifyFullRoundtrip "IxDE.Infra.Bundle ofHex" env infraHexSeed
  assertEq "ByteArray.ofHex vs ByteArray.mk #[] B2M16 invariance" cInfra.address cInfraHex.address
  passed := passed + 3

  -- 4. BigNat (`>= 2^64` via `BigNatV6`), negative `Int`, `⟨...⟩` anonymous struct ctor, headerless expected-type mode
  let bigNatSrc := "340282366920938463463374607431768211455" -- 2^128 - 1 (tests BigNatV6!)
  let _ ← verifyFullRoundtrip "BigNat >= 2^64" env bigNatSrc (some .nat)
  let negIntSrc := "-98765432109876543210987654321"
  let _ ← verifyFullRoundtrip "Negative BigInt" env negIntSrc (some .int)
  let anonPairSrc := "⟨\"gpu-0\", 72⟩"
  let _ ← verifyFullRoundtrip "AnonCtor Prod ⟨a, b⟩" env anonPairSrc (some (.prod .string .nat))
  let anonStructSrc := s!"⟨#{hDev}⟩"
  let _ ← verifyFullRoundtrip "AnonCtor Struct ⟨#addr⟩" env anonStructSrc
    (some (.named "IxDE.Infra.SsmTailscaleOpts"))
  passed := passed + 4

  -- 5. FAIL-CLOSED NEGATIVE CONTROLS (ALL MUST REJECT!)
  let isForbidden : IxonDataError → Bool
    | .forbiddenConstruct _ _ => true
    | _ => false
  let isMalformedHash : IxonDataError → Bool
    | .malformedHash _ _ => true
    | _ => false

  -- 5a. `sorry` and `admit`
  expectErr "reject sorry" isForbidden <|
    compileSource env "schema IxDE.RepoConfig\n{ name := sorry }"
  expectErr "reject admit" isForbidden <|
    compileSource env "schema IxDE.RepoConfig\n{ name := admit }"

  -- 5b. `by` tactics and `calc`
  expectErr "reject by tactic" isForbidden <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", inlineMetadataMaxBytes := by rfl }"
  expectErr "reject calc" isForbidden <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", inlineMetadataMaxBytes := calc 1 = 1 := rfl }"

  -- 5c. `unsafe`, `partial`, `IO`, `do`, macros, lambdas
  expectErr "reject unsafe" isForbidden <|
    compileSource env "unsafe { name := \"x\" }" (some (.named "IxDE.RepoConfig"))
  expectErr "reject partial" isForbidden <|
    compileSource env "partial { name := \"x\" }" (some (.named "IxDE.RepoConfig"))
  expectErr "reject IO" isForbidden <|
    compileSource env "schema IxDE.RepoConfig\n{ name := IO.println \"pwn\" }"
  expectErr "reject do" isForbidden <|
    compileSource env "schema IxDE.RepoConfig\n{ name := do return \"x\" }"
  expectErr "reject macro" isForbidden <|
    compileSource env "macro \"boom\" : term => `(\"x\")" (some .string)
  expectErr "reject lambda fun" isForbidden <|
    compileSource env "fun x => x" (some .nat)

  -- 5d. Unknown field, duplicate field, missing required field
  expectErr "reject unknown field"
    (fun e => match e with | .unknownField "IxDE.RepoConfig" "bogusField" => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", bogusField := 123 }"
  expectErr "reject duplicate field"
    (fun e => match e with | .duplicateField "IxDE.RepoConfig" "name" => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"a\", name := \"b\" }"
  expectErr "reject missing required field"
    (fun e => match e with | .missingRequiredField "IxDE.RepoConfig" "name" => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ gitFormat := .sha256 }"

  -- 5e. Type mismatch, wrong constructor, schema mismatch, negative Nat
  expectErr "reject type mismatch (Nat for String)"
    (fun e => match e with | .typeMismatch .string _ => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ name := 42 }"
  expectErr "reject negative Nat"
    (fun e => match e with | .typeMismatch .nat _ => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", inlineMetadataMaxBytes := -5 }"
  expectErr "reject unknown enum ctor"
    (fun e => match e with | .unknownConstructor "IxDE.InlineProofPolicy" "bogus" => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", inlineProofs := .bogus }"
  expectErr "reject schema header mismatch"
    (fun e => match e with | .schemaMismatch _ _ => true | _ => false) <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\" }" (some (.named "IxDE.Infra.Bundle"))

  -- 5f. Malformed `#hash` literals (64-hex legacy BLAKE3, short `#deadbeef`, 129-hex, uppercase, invalid hex)
  let legacy64 := String.ofList (List.replicate 64 'a')
  let tooLong129 := String.ofList (List.replicate 129 'a')
  let upper128 := String.ofList (List.replicate 128 'A')
  expectErr "reject legacy 64-hex BLAKE3 hash" isMalformedHash <|
    compileSource env s!"schema IxDE.RepoConfig\n\{ name := \"x\", envRoot := .some #{legacy64} }"
  expectErr "reject short #deadbeef" isMalformedHash <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", envRoot := .some #deadbeef }"
  expectErr "reject 129-hex hash" isMalformedHash <|
    compileSource env s!"schema IxDE.RepoConfig\n\{ name := \"x\", envRoot := .some #{tooLong129} }"
  expectErr "reject uppercase 128-hex hash" isMalformedHash <|
    compileSource env s!"schema IxDE.RepoConfig\n\{ name := \"x\", envRoot := .some #{upper128} }"
  expectErr "reject non-hex #hash" isMalformedHash <|
    compileSource env "schema IxDE.RepoConfig\n{ name := \"x\", envRoot := .some #zzzzzzzz }"

  passed := passed + 22
  IO.println s!"[PASS] IxDE.IxonData: {passed}/{passed} positive roundtrips, invariance checks & negative controls passed!"

end IxDETests.IxonDataTest

def main : IO Unit := IxDETests.IxonDataTest.runAll
