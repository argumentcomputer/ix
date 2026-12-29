/-
  Tests/Ix/ElabV2Tests.lean: Comprehensive Positive & Adversarial Negative Controls for
  Ix 0.7 ("Gauss") Phase 1 Track P1-C:
  1. Lean 4.35–4.37 Module Visibility (`Ix.Frontend.Visibility`):
     - `ExportVisibility` (`exported` vs `privateOnly`) & `ExportForm` (`asIs`, `asAxiom`, `absent`),
     - `@[expose]`, `@[no_expose]`, `@[expose] meta section`,
     - multi-hop `import` vs uninterrupted `import all` chains,
     - private-name resolution order (current module before effective `import all`),
     - hidden-target exclusion, and `realizeConst` visibility scoping.
  2. `ImportManifestV2` & `ElabClaimV2` Canonical Wire Codec & Validation:
     - `irRoot`, `extRoot`, `visibilityMap`, `pinnedOptions` round-trip & tamper/trailing rejection,
     - retired `FLAG_FULL_COMPILER` (`0x10`) wire rejection.
  3. Safe `set_option` Allowlist vs Hard-Banned Options:
     - Allows `maxSynthPendingDepth`, `backward.isDefEq.respectTransparency*`, `pp.*`, `linter.*`,
     - Hard-bans `autoImplicit`, `relaxedAutoImplicit`, comment-interleaved bypasses, `debug.*`,
       `compiler.*`, `unsafe*`, unknown options, and manifest-pinned conflicts.
  4. Tier-1 Proof-Irrelevant Statement Certification (`VerifyElabV2` + `VerifyElabV2Sound`):
     - Positive: `theorem nat_self_eq (n : Nat) : n = n := by ring` (skips `by ring`!), `where`
       clause, mixed `def` + witnessed `theorem`, paired `ClaimV1.checkEnv` & `ClaimV1.check`,
     - Negative: `proofWitness?` on `def` (both `Nat` and `Prop`!), `abbrev`, `opaque`, `inductive`,
       `structure`, non-`Prop` `theorem`, `by sorry`/`native_decide` smuggling, Defense 5 on witnesses
       (`_Ix.decideCert`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `sorryAx`).
  5. End-to-End `import all` Private Import Leak & Paired Context Negative Controls.
-/
import Ix.Claim
import Ix.Address.Pure
import Ix.Merkle
import Ix.IxonV6.RoleTableV6
import Ix.Frontend.Sym
import Ix.Frontend.Parser.Command
import Ix.Frontend.Elab.CorePure
import Ix.Frontend.ImportManifest
import Ix.Frontend.Visibility
import Ix.Frontend.ImportManifestV2
import Ix.Frontend.Circuit.IxonLiteV6
import Ix.Frontend.VerifyElabV1
import Ix.Frontend.VerifyElabV2
import Ix.Frontend.Elab.MetaIrBridge
import Ix.Frontend.Elab.ImportBridge
import Ix.Frontend.Elab.AttrGen
import Ix.Cert.Frontend.VerifyElabV2Sound

set_option autoImplicit false

namespace Tests.Ix.ElabV2Tests

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.Frontend.VerifyElabV1
open _root_.Ix.Frontend.VerifyElabV2
open _root_.Ix.Frontend.Elab.MetaIrBridge
open _root_.Ix.Frontend.Elab.ImportBridge
open _root_.Ix.Frontend.MetaIr
open _root_.Ix.IxonV6.RoleTableV6

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  unless cond do throw <| IO.userError s!"FAIL: {label}"

private def assertOk {α : Type} (label : String) (r : Except String α) : IO α := do
  match r with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"FAIL ({label}): unexpected error: {e}"

private def assertErr {α : Type} (label : String) (r : Except String α) : IO Unit := do
  match r with
  | .ok _ => throw <| IO.userError s!"FAIL ({label}): expected error, got ok"
  | .error _ => pure ()

private def a64 (tag : String) : AddressV1 :=
  AddressV1.b2m16Pure tag.toUTF8

private def mkCoreRoleTableV6 : Except String (RoleTableV6 × ByteArray × AddressV1) := do
  let bound : Array (Nat × Ixon.V6.Addr64) :=
    (List.range tier0Count).toArray.map fun i =>
      (i, ⟨(a64 s!"ix/v2test/role/{i}").hash⟩)
  let rt : RoleTableV6 := {
    version := IxVersion.current
    bound
    evidence := #[]
  }
  let bytes ← rt.encode
  let (decoded, dig) ← validateRoleTableV6Bytes bytes
  pure (decoded, bytes, dig)

/-! ## Test 1: Lean 4.35–4.37 Module Visibility & `realizeConst` Scoping -/

private def testVisibilityModelAndRealizeConst : IO Unit := do
  -- 1a. ExportForm rules: `@[expose]`, `@[no_expose]`, `@[expose] meta section`, `privateOnly`.
  let pubSec : SectionVisibilityCtx := { isPublicSection := true, inMetaSection := false, sectionExpose := .none }
  let exposeMetaSec : SectionVisibilityCtx := { isPublicSection := true, inMetaSection := true, sectionExpose := .expose }
  assertTrue "default module def exports asAxiom"
    (computeExportForm .exported .defn .none pubSec == .asAxiom)
  assertTrue "@[expose] def exports asIs"
    (computeExportForm .exported .defn .expose pubSec == .asIs)
  assertTrue "@[no_expose] def exports asAxiom"
    (computeExportForm .exported .defn .noExpose pubSec == .asAxiom)
  assertTrue "abbrev exports asIs by default"
    (computeExportForm .exported .abbrev .none pubSec == .asIs)
  assertTrue "theorem exports asAxiom even with @[expose]"
    (computeExportForm .exported .thm .expose pubSec == .asAxiom)
  assertTrue "metaDef in @[expose] meta section inherits asIs"
    (computeExportForm .exported .metaDef .none exposeMetaSec == .asIs)
  assertTrue "privateOnly ALWAYS exports as absent even in @[expose] meta section"
    (computeExportForm .privateOnly .defn .expose exposeMetaSec == .absent)

  -- 1b. Multi-hop import graph:
  --   M2 --(import all)--> M1 --(import all)--> M0   (uninterrupted `import all`: sees M0 private!)
  --   M4 --(import all)--> M3 --(plain import)--> M0 (broken chain: does NOT see M0 private!)
  let graph : List (String × List ImportEdge) := [
    ("M0", []),
    ("M1", [{ target := "M0", isExported := true, importAll := true }]),
    ("M2", [{ target := "M1", isExported := true, importAll := true }]),
    ("M3", [{ target := "M0", isExported := true, importAll := false }]),
    ("M4", [{ target := "M3", isExported := true, importAll := true }])
  ]
  let accM2 := computeModuleAccesses graph "M2" true 64
  let accM4 := computeModuleAccesses graph "M4" true 64
  let m0PrivEntry : VisibilityEntry := {
    constName := mkPrivateName "M0" "secret"
    ownerModule := "M0"
    visibility := .privateOnly
    exportForm := .absent
  }
  let m2PrivEntry : VisibilityEntry := {
    constName := mkPrivateName "M2" "secret"
    ownerModule := "M2"
    visibility := .privateOnly
    exportForm := .absent
  }
  let m0PubAxiomEntry : VisibilityEntry := {
    constName := "M0.unexposedDef"
    ownerModule := "M0"
    visibility := .exported
    exportForm := .asAxiom
  }
  let envM2 : VisibilityEnv := {
    currModule := "M2"
    isModuleFile := true
    moduleAccesses := accM2
    entries := [m0PrivEntry, m2PrivEntry, m0PubAxiomEntry]
    hiddenTargets := []
  }
  let envM4 : VisibilityEnv := {
    currModule := "M4"
    isModuleFile := true
    moduleAccesses := accM4
    entries := [m0PrivEntry, m0PubAxiomEntry]
    hiddenTargets := []
  }
  assertTrue "M2 sees M0 private via uninterrupted import all chain"
    (envM2.canSeeEntry false m0PrivEntry)
  assertTrue "M2 NEVER leaks M0 private into public scope"
    (!envM2.canSeeEntry true m0PrivEntry)
  assertTrue "M4 CANNOT see M0 private across broken import-all chain"
    (!envM4.canSeeEntry false m0PrivEntry)
  assertTrue "M4 sees M0 exported declaration"
    (envM4.canSeeEntry true m0PubAxiomEntry)
  assertTrue "M4 cannot see unexposed M0.unexposedDef body in public scope"
    (!envM4.canSeeBody true m0PubAxiomEntry)

  -- 1c. Private-name resolution order: currModule beats effective `import all`!
  assertTrue "resolvePrivateName resolves currModule M2 before import-all M0"
    (envM2.resolvePrivateName "secret" == some m2PrivEntry)
  -- When M2's own private entry is hidden, falls back to import-all M0:
  let envM2HiddenSelf := { envM2 with hiddenTargets := [m2PrivEntry.constName] }
  assertTrue "resolvePrivateName excludes hidden target and falls back to import-all M0"
    (envM2HiddenSelf.resolvePrivateName "secret" == some m0PrivEntry)
  -- M4 (without import all on M0) resolves NONE!
  assertTrue "M4 resolvePrivateName never leaks non-import-all M0 private"
    (envM4.resolvePrivateName "secret" == none)

  -- 1d. Hidden-target exclusion & `realizeConst` visibility scoping.
  let envHiddenM0 := { envM2 with hiddenTargets := [m0PubAxiomEntry.constName] }
  assertTrue "hidden target excluded from canSeeEntry"
    (!envHiddenM0.canSeeEntry false m0PubAxiomEntry)
  assertErr "realizeConst rejects hidden parent"
    (envHiddenM0.checkRealizeConst {
      parentName := m0PubAxiomEntry.constName
      realizedName := "M0.unexposedDef.eq_1"
      realizedVis := .exported
      realizedForm := .asAxiom
    })
  assertErr "realizeConst rejects exporting realization of private parent"
    (envM2.checkRealizeConst {
      parentName := m2PrivEntry.constName
      realizedName := "M2.secret.eq_1"
      realizedVis := .exported
      realizedForm := .asAxiom
    })
  assertErr "realizeConst rejects private parent from non-import-all module M0 in M4"
    (envM4.checkRealizeConst {
      parentName := m0PrivEntry.constName
      realizedName := "M4.leaked.eq_1"
      realizedVis := .privateOnly
      realizedForm := .absent
    })
  let realizedOk ← assertOk "realizeConst accepts private realization of own private parent"
    (envM2.checkRealizeConst {
      parentName := m2PrivEntry.constName
      realizedName := mkPrivateName "M2" "secret.eq_1"
      realizedVis := .privateOnly
      realizedForm := .absent
    })
  assertTrue "realized entry marks isRealized=true" realizedOk.isRealized
  let envWithRealized := { envM2 with entries := realizedOk :: envM2.entries }
  assertErr "realizeConst rejects realizing from an already-realized constant"
    (envWithRealized.checkRealizeConst {
      parentName := realizedOk.constName
      realizedName := mkPrivateName "M2" "secret.eq_1.congr"
      realizedVis := .privateOnly
      realizedForm := .absent
    })

/-! ## Test 2: `ImportManifestV2` & `ElabClaimV2` Canonical Wire Round-Trip & Rejection -/

private def mkTestManifestV2 (extraVis : List VisibilityEntry := [])
    (pinnedOpts : List (String × OptionVal) := [
      ("maxSynthPendingDepth", .ofNat 3),
      ("backward.isDefEq.respectTransparency", .ofBool false),
      ("pp.raw", .ofBool true),
      ("linter.unusedVariables", .ofBool false)
    ]) : IO (ImportBundleV2 × Array ImportSymEntry × ByteArray × AddressV1) := do
  let (_, rtBytes, rtDigest) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let propTy := _root_.Ix.Frontend.Expr.mkProp
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  let pubCi : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.mkStr2 "Dep" "pubZero", levelParams := #[], type := propTy }
    value := _root_.Ix.Frontend.Expr.mkForallE (Name.simple "p") propTy
      (_root_.Ix.Frontend.Expr.mkForallE (Name.simple "h") (_root_.Ix.Frontend.Expr.mkBVar 0)
        (_root_.Ix.Frontend.Expr.mkBVar 1) .default) .default
    hints := .abbrev, safety := .safe, all := #[Name.mkStr2 "Dep" "pubZero"]
  }
  let privCi : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.mkStr2 "Dep" "secretZero", levelParams := #[], type := natTy }
    value := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.mkStr2 "Nat" "zero") #[]
    hints := .regular 1, safety := .safe, all := #[Name.mkStr2 "Dep" "secretZero"]
  }
  let rawSyms : Array ImportSymEntry := #[
    mkImportSymEntryOfConstInfo pubCi,
    mkImportSymEntryOfConstInfo privCi
  ]
  let (sortedSyms, dirRoot) ← assertOk "buildSortedDir" (buildSortedDir rawSyms)
  let pspec : AuthParserSpecV1 := {
    entries := [
      { layer := .globalLayer, symbol := s% "+", kind := .operator .infixl 65, targetFn := some (fn% "Nat.add") }
    ]
  }
  let baseManifest : ImportManifestV1 := {
    version := IxVersion.current
    dirRoot
    entryCount := sortedSyms.size
    parserEnvRoot := authParserEnvDigest pspec
    tcRoot := zeroAddressV1
    tcEntryCount := 0
    roleTableDigest := rtDigest
    autoImplicitAllowed := false
    relaxedAutoImplicitAllowed := false
  }
  let defaultVis : List VisibilityEntry := [
    { constName := "Dep.pubZero", ownerModule := "Dep", visibility := .exported, exportForm := .asIs },
    { constName := "Dep.secretZero", ownerModule := "Dep", visibility := .privateOnly, exportForm := .absent }
  ]
  let manifest : ImportManifestV2 := {
    base := baseManifest
    irRoot := some (a64 "ix/irBundle/v1")
    extRoot := some (a64 "ix/extSnap/v1")
    visibilityMap := defaultVis ++ extraVis
    pinnedOptions := pinnedOpts
  }
  let leaves := sortedSyms.map entryLeafDigest
  let some pubIdx := sortedSyms.findIdx? (·.fullName == "Dep.pubZero")
    | throw <| IO.userError "missing Dep.pubZero"
  let some pubPath := orderedMerkleProofV1 leaves pubIdx
    | throw <| IO.userError "missing pubPath"
  let bundle : ImportBundleV2 := {
    manifest
    parserSpec := pspec
    roleTableBytes := rtBytes
    tcWitnesses := #[]
    symInclusions := #[{ entry := sortedSyms[pubIdx]!, path := pubPath, constInfo? := some pubCi }]
    moduleGraph := [("Dep", [])]
    hiddenTargets := []
    realizations := #[]
  }
  pure (bundle, sortedSyms, rtBytes, rtDigest)

private def testImportManifestV2RoundTripAndValidation : IO Unit := do
  let (bundle, _, _, _) ← mkTestManifestV2 [
    { constName := "Dep.pubZero.eq_1", ownerModule := "Dep", visibility := .exported,
      exportForm := .asAxiom, isRealized := true, realizedFrom? := some "Dep.pubZero" }
  ]
  let m := bundle.manifest
  let encoded := encodeImportManifestV2 m
  let decoded ← assertOk "decodeImportManifestV2 round-trip" (decodeImportManifestV2 encoded)
  assertTrue "ImportManifestV2 round-trip exact equality" (decoded == m)
  assertOk "validateManifestV2 valid" (validateManifestV2 m m.computeImportsAddrV2)
  assertErr "validateManifestV2 wrong importsAddr" (validateManifestV2 m (a64 "wrong/imp2"))
  -- Wire negative controls: trailing byte, bad magic, truncated bytes.
  assertErr "decodeImportManifestV2 rejects trailing byte" (decodeImportManifestV2 (encoded.push 0x00))
  assertErr "decodeImportManifestV2 rejects bad magic" (decodeImportManifestV2 (encoded.set! 0 0xFF))
  assertErr "decodeImportManifestV2 rejects truncated" (decodeImportManifestV2 (encoded.extract 0 10))
  -- Banned pinned options rejected!
  for badKey in #["autoImplicit", "relaxedAutoImplicit", "debug.skipKernelTC",
                  "compiler.IR.borrow", "unsafe_opt", "unlisted.option"] do
    let badM := { m with pinnedOptions := [(badKey, .ofBool true)] }
    assertErr s!"validateManifestV2 rejects banned pinned option {badKey}"
      (validateManifestV2 badM badM.computeImportsAddrV2)
  -- Inconsistent privateOnly visibility entry (`exportForm = .asIs`) rejected!
  let badVisM := { m with visibilityMap := [
    { constName := "Dep.bad", ownerModule := "Dep", visibility := .privateOnly, exportForm := .asIs }
  ] }
  assertErr "validateManifestV2 rejects privateOnly with exportForm=asIs"
    (validateManifestV2 badVisM badVisM.computeImportsAddrV2)
  -- Dev version `0xFF.*` rejected!
  let devM := { m with base := { m.base with version := ⟨0xFF, 0x01⟩ } }
  assertErr "validateManifestV2 rejects 0xFF dev version"
    (validateManifestV2 devM devM.computeImportsAddrV2)

  -- `ElabClaimV2` canonical wire round-trip & retired `FLAG_FULL_COMPILER = 0x10` rejection!
  let ec : ElabClaimV2 := {
    base := {
      kind := .ixonEnv
      seedPrelude := true
      sourceAddr := a64 "src/test"
      outputAddr := a64 "out/test"
      importsAddr := some m.computeImportsAddrV2
      syntaxAddr := some (a64 "stx/test")
      exportsAddr := none
    }
    proofWitness? := some (a64 "wit/test")
    moduleName := "Mathlib.Test.Demo"
  }
  let ecBytes := ec.encode
  let ecDec ← assertOk "ElabClaimV2.decode round-trip" (ElabClaimV2.decode ecBytes)
  assertTrue "ElabClaimV2 round-trip exact equality" (ecDec == ec)
  let badFlagBytes := ecBytes.set! 6 (ecBytes[6]! ||| 0x10)
  assertErr "ElabClaimV2 rejects retired FLAG_FULL_COMPILER (0x10)"
    (ElabClaimV2.decode badFlagBytes)
  assertErr "ElabClaimV2 rejects trailing byte"
    (ElabClaimV2.decode (ecBytes.push 0x42))

/-! ## Test 3: Safe `set_option` Allowlist vs Hard-Banned Options -/

private def testSafeSetOptionAllowlistAndBans : IO Unit := do
  -- Positive: allowlisted Mathlib-compatible options accepted end-to-end!
  let okSrc :=
    "set_option maxSynthPendingDepth 3\n" ++
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "set_option backward.isDefEq.respectTransparency.types true\n" ++
    "set_option pp.raw true\n" ++
    "set_option linter.unusedVariables false\n" ++
    "def safeOptDef (n : Nat) : Nat := n"
  let okOpts ← assertOk "validateSourceOptionsV2 accepts allowlisted options"
    (validateSourceOptionsV2 okSrc)
  assertTrue "5 allowlisted options parsed" (okOpts.length == 5)
  let dirs ← assertOk "extractV2SourceDirectives" (extractV2SourceDirectives okSrc)
  let (stx, _) ← assertOk "parse normalized safeOptDef"
    (parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) defaultParserEnv)
  let (elabEnv, _) ← assertOk "elab safeOptDef" (elabModuleWithTier1Witnesses stx IxElabEnv.empty true none)
  let alphaAddr ← assertOk "alpha safeOptDef" (alphaEnvAddrV1 elabEnv)
  let ecOk : ElabClaimV2 := {
    base := {
      kind := .alphaEnv
      seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure okSrc.toUTF8
      outputAddr := alphaAddr
    }
    moduleName := "SafeOptTest"
  }
  let verified ← assertOk "verifyStandaloneElabV2 accepts allowlisted set_option preamble"
    (verifyStandaloneElabV2 ecOk.encode okSrc.toUTF8)
  assertTrue "appliedOptions recorded" (verified.appliedOptions.length == 5)

  -- Negative controls: EVERY banned option rejected (including comment-interleaved & in-proof)!
  let badSources : Array (String × String) := #[
    ("autoImplicit true", "set_option autoImplicit true\ndef f : Nat := 0"),
    ("autoImplicit false (hard-banned key)", "set_option autoImplicit false\ndef f : Nat := 0"),
    ("comment-interleaved autoImplicit", "set_option /-sneaky-/ autoImplicit true\ndef f : Nat := 0"),
    ("line-comment relaxedAutoImplicit", "set_option -- sneaky\n relaxedAutoImplicit true\ndef f : Nat := 0"),
    ("debug.byAsSorry", "set_option debug.byAsSorry true\ndef f : Nat := 0"),
    ("compiler.extract_closed", "set_option compiler.extract_closed false\ndef f : Nat := 0"),
    ("unsafe option", "set_option my.unsafeFlag true\ndef f : Nat := 0"),
    ("unlisted option", "set_option synthInstance.maxHeartbeats 99999\ndef f : Nat := 0"),
    ("in-proof autoImplicit", "theorem t : True := by\n  set_option autoImplicit true\n  trivial"),
    ("bad type for respectTransparency", "set_option backward.isDefEq.respectTransparency 42\ndef f : Nat := 0"),
    ("excessive maxSynthPendingDepth", "set_option maxSynthPendingDepth 999\ndef f : Nat := 0")
  ]
  for (label, badSrc) in badSources do
    assertErr s!"validateSourceOptionsV2 rejects {label}" (validateSourceOptionsV2 badSrc)
    let badEc : ElabClaimV2 := {
      base := {
        kind := .alphaEnv
        seedPrelude := true
        sourceAddr := AddressV1.b2m16Pure badSrc.toUTF8
        outputAddr := alphaAddr
      }
    }
    assertErr s!"verifyStandaloneElabV2 rejects {label}"
      (verifyStandaloneElabV2 badEc.encode badSrc.toUTF8)

  -- Conflict against manifest pinnedOptions rejected!
  let (bundle, _, _, _) ← mkTestManifestV2
  let conflictSrc := "set_option maxSynthPendingDepth 7\ndef c : Nat := 0"
  let conflictEc : ElabClaimV2 := {
    base := {
      kind := .alphaEnv
      seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure conflictSrc.toUTF8
      outputAddr := a64 "dummy"
      importsAddr := some bundle.manifest.computeImportsAddrV2
    }
    moduleName := "Client"
  }
  assertErr "verifyStandaloneElabV2 rejects source set_option conflicting with pinnedOptions"
    (verifyStandaloneElabV2 conflictEc.encode conflictSrc.toUTF8 (some bundle))

  -- Mathlib 99%+ safe set_option additions (`backward.defeqAttrib.useBackward`, `backward.privateInPublic*`, etc.)
  let mathlibSafeSrc :=
    "set_option backward.defeqAttrib.useBackward true\n" ++
    "set_option backward.privateInPublic true\n" ++
    "set_option backward.privateInPublic.warn false\n" ++
    "set_option backward.isDefEq.respectTransparency.instanceSearchTypes true\n" ++
    "set_option backward.inferInstanceAs.wrap.instances false\n" ++
    "set_option quotPrecheck false\n" ++
    "set_option genSizeOfSpec false\n" ++
    "set_option genInjectivity false\n" ++
    "def mathlibSafeOptDef : Nat := 0"
  let mlOpts ← assertOk "validateSourceOptionsV2 accepts 99%+ Mathlib backward/core safe options"
    (validateSourceOptionsV2 mathlibSafeSrc)
  assertTrue "8 Mathlib safe options parsed" (mlOpts.length == 8)
  -- Wrong value type for newly added Bool options MUST be rejected!
  assertErr "backward.defeqAttrib.useBackward rejects Nat value"
    (validateSourceOptionsV2 "set_option backward.defeqAttrib.useBackward 1\ndef x : Nat := 0")
  assertErr "backward.privateInPublic rejects Nat value"
    (validateSourceOptionsV2 "set_option backward.privateInPublic 1\ndef x : Nat := 0")
  assertErr "backward.privateInPublic.warn rejects Nat value"
    (validateSourceOptionsV2 "set_option backward.privateInPublic.warn 1\ndef x : Nat := 0")

/-! ## Test 4: Tier-1 Proof-Irrelevant Statement Certification + `def` / Defense-5 Negative Controls -/

private def testTier1ProofIrrelevantStatementCertification : IO Unit := do
  let (rt, _, rtDig) ← assertOk "mkCoreRoleTableV6" mkCoreRoleTableV6
  let (bundle, _, _, _) ← mkTestManifestV2
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  -- Explicit kernel witness proof term: `fun (n : Nat) => Eq.refl.{1} Nat n`
  let eqReflNat : Ix.Expr :=
    _root_.Ix.Frontend.Expr.mkLam (Name.simple "n") natTy
      (_root_.Ix.Frontend.Expr.mkAppN
        (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Eq" "refl") #[_root_.Ix.Frontend.Level.mkSucc _root_.Ix.Frontend.Level.mkZero])
        #[natTy, _root_.Ix.Frontend.Expr.mkBVar 0])
      .default

  -- 4a. POSITIVE CONTROL: `theorem nat_self_eq (n : Nat) : n = n := by ring` + `def myId` + safe `set_option`!
  --     Note: `by ring` CANNOT be elaborated in V1 without `_Ix.decideCert`; Tier 1 skips `by ring`,
  --     certifies `P : Prop` + `def myId` deterministically, and pairs with `IxCK`/`IxVM` via `verifyPairedElabV2`!
  let tier1Src :=
    "import Dep\n" ++
    "set_option backward.isDefEq.respectTransparency false\n" ++
    "def myId (n : Nat) : Nat := n\n" ++
    "theorem nat_self_eq (n : Nat) : n = n := by\n" ++
    "  ring"
  let tier1Bytes := tier1Src.toUTF8
  let wit := mkTheoremProofWitnessV2 (Name.simple "nat_self_eq") #[] eqReflNat
  let wb : ProofWitnessBundleV2 := { witnesses := #[wit] }
  let wbDigest := wb.computeDigest

  -- Compute expected IxonLiteV6 root via Tier-1 pipeline.
  let dirs ← assertOk "dirs tier1Src" (extractV2SourceDirectives tier1Src)
  let (stx, _) ← assertOk "parse tier1Src"
    (parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) defaultParserEnv)
  let (elabEnv, certThms) ← assertOk "elab tier1Src"
    (elabModuleWithTier1Witnesses stx IxElabEnv.empty true (some wb))
  assertTrue "Tier 1 certified nat_self_eq" (certThms == #[Name.simple "nat_self_eq"])
  let liteV6 ← assertOk "compile tier1Src" (compileClosedEnvV6 elabEnv (some rt))
  let some rootAddr := canonicalMerkleRootV6 liteV6
    | throw <| IO.userError "missing rootAddr"

  -- Standalone `verifyStandaloneElabV2` (`.ixonEnv` + `proofWitness?` + `ImportBundleV2`)!
  let valImp ← assertOk "validateImportBundleV2"
    (validateImportBundleV2 bundle bundle.manifest.computeImportsAddrV2 "Client" dirs.isModuleFile dirs.importEdges)
  let (stxImp, _) ← assertOk "parse tier1Src with import parserEnv"
    (parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) valImp.parserEnv)
  let (elabEnvImp, _) ← assertOk "elab tier1Src with imports"
    (elabModuleWithTier1Witnesses stxImp valImp.baseEnv true (some wb))
  let liteV6Imp ← assertOk "compile tier1Src with imports"
    (compileClosedEnvV6 elabEnvImp (some valImp.roleTable))
  let some rootAddrImp := canonicalMerkleRootV6 liteV6Imp
    | throw <| IO.userError "missing rootAddrImp"
  let ecTier1 : ElabClaimV2 := {
    base := {
      kind := .ixonEnv
      seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure tier1Bytes
      outputAddr := rootAddrImp
      importsAddr := some bundle.manifest.computeImportsAddrV2
    }
    proofWitness? := some wbDigest
    moduleName := "Client"
  }
  let verified ← assertOk "Tier-1 verifyStandaloneElabV2 accepts theorem with `by ring` witness"
    (verifyStandaloneElabV2 ecTier1.encode tier1Bytes (some bundle) (some wb))
  assertTrue "Tier-1 outputAddr matches" (verified.outputAddr == rootAddrImp)
  assertTrue "Tier-1 certifiedTheorems matches" (verified.certifiedTheorems == #[Name.simple "nat_self_eq"])

  -- Paired `verifyPairedElabV2` linking Tier-1 statement certification to unconditional `ClaimV1.checkEnv`!
  let checkEnvClaim : ClaimV1 := .checkEnv
    { spec := a64 "spec/v7", binding := valImp.roleTableDigest, axioms := none,
      bindingAssumed := false, literalClass := false }
    rootAddrImp none
  let paired ← assertOk "Tier-1 verifyPairedElabV2 (ixonEnv <-> checkEnv)"
    (verifyPairedElabV2 ecTier1.encode (Ix.ClaimV1.ser checkEnvClaim) tier1Bytes (some bundle) (some wb))
  assertTrue "Tier-1 paired linkedAddr matches" (paired.linkedAddr == rootAddrImp)

  -- Single-const paired `verifyPairedElabV2` (`singleConst <-> check`)!
  let some thmAddr64 := liteV6Imp.named.get? (Name.simple "nat_self_eq")
    | throw <| IO.userError "missing nat_self_eq in liteV6Imp"
  let thmAddr := addrV1Of64 thmAddr64
  let ecSingle : ElabClaimV2 := {
    base := {
      kind := .singleConst
      seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure tier1Bytes
      outputAddr := thmAddr
      importsAddr := some bundle.manifest.computeImportsAddrV2
    }
    proofWitness? := some wbDigest
    moduleName := "Client"
  }
  let checkSingleClaim : ClaimV1 := .check
    { spec := a64 "spec/v7", binding := valImp.roleTableDigest, axioms := none }
    thmAddr none
  let pairedSingle ← assertOk "Tier-1 verifyPairedElabV2 (singleConst <-> check)"
    (verifyPairedElabV2 ecSingle.encode (Ix.ClaimV1.ser checkSingleClaim) tier1Bytes
      (some bundle) (some wb) (some (Name.simple "nat_self_eq")))
  assertTrue "Tier-1 singleConst linkedAddr matches" (pairedSingle.linkedAddr == thmAddr)

  -- Positive control: `theorem` with `where` clause passes anti-smuggling + Tier 1!
  let whereSrc :=
    "theorem with_where (n : Nat) : n = n := by\n" ++
    "  ring\n" ++
    "where\n" ++
    "  aux (k : Nat) : Nat := k"
  let witWhere := mkTheoremProofWitnessV2 (Name.simple "with_where") #[] eqReflNat
  let wbWhere : ProofWitnessBundleV2 := { witnesses := #[witWhere] }
  let (whereStx, _) ← assertOk "parse with_where"
    (parseModuleBytesStrict (Sym.ofString whereSrc) defaultParserEnv)
  let (whereEnv, whereThms) ← assertOk "elab with_where Tier 1"
    (elabModuleWithTier1Witnesses whereStx IxElabEnv.empty true (some wbWhere))
  assertTrue "with_where certified" (whereThms == #[Name.simple "with_where"])
  let whereAlpha ← assertOk "alpha with_where" (alphaEnvAddrV1 whereEnv)
  let ecWhere : ElabClaimV2 := {
    base := {
      kind := .alphaEnv
      seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure whereSrc.toUTF8
      outputAddr := whereAlpha
    }
    proofWitness? := some wbWhere.computeDigest
  }
  let _ ← assertOk "verifyStandaloneElabV2 accepts theorem with clean where clause"
    (verifyStandaloneElabV2 ecWhere.encode whereSrc.toUTF8 none (some wbWhere))

  -- 4b. ADVERSARIAL NEGATIVE CONTROL 1: `proofWitness?` smuggled onto a `def` MUST BE REJECTED!
  let defSmuggleSrc := "def evilDef (n : Nat) : Nat := n"
  let defWit := mkTheoremProofWitnessV2 (Name.simple "evilDef") #[]
    (_root_.Ix.Frontend.Expr.mkLam (Name.simple "n") natTy (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "zero") #[]) .default)
  let defWb : ProofWitnessBundleV2 := { witnesses := #[defWit] }
  let ecDefSmuggle : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure defSmuggleSrc.toUTF8
      outputAddr := a64 "forged/def"
    }
    proofWitness? := some defWb.computeDigest
  }
  assertErr "Tier-1 REJECTS proofWitness? smuggled onto `def`"
    (verifyStandaloneElabV2 ecDefSmuggle.encode defSmuggleSrc.toUTF8 none (some defWb))

  -- Even a `Prop`-typed `def` MUST reject `proofWitness?`!
  let defPropSrc := "def evilPropDef : Prop := True"
  let defPropWit := mkTheoremProofWitnessV2 (Name.simple "evilPropDef") #[]
    (_root_.Ix.Frontend.Expr.mkConst (Name.simple "False") #[])
  let defPropWb : ProofWitnessBundleV2 := { witnesses := #[defPropWit] }
  let ecDefProp : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure defPropSrc.toUTF8
      outputAddr := a64 "forged/defProp"
    }
    proofWitness? := some defPropWb.computeDigest
  }
  assertErr "Tier-1 REJECTS proofWitness? on Prop-typed `def`"
    (verifyStandaloneElabV2 ecDefProp.encode defPropSrc.toUTF8 none (some defPropWb))

  -- `abbrev`, `opaque`, `inductive`, `structure`, `class`, non-`Prop` `instance`, and non-`Prop` `theorem`
  -- ALL REJECT `proofWitness?`!
  let nonPropCases : Array (String × String × Ix.Name) := #[
    ("abbrev", "abbrev myAbbrev : Nat := 0", Name.simple "myAbbrev"),
    ("opaque", "opaque myOpaque : Nat := 0", Name.simple "myOpaque"),
    ("inductive", "inductive MyInd : Type where | mk : MyInd", Name.simple "MyInd"),
    ("structure", "structure MyStruct where x : Nat", Name.simple "MyStruct"),
    ("class", "class MyClass where x : Nat", Name.simple "MyClass"),
    ("non-Prop instance", "class MyBox where x : Nat\ninstance instBox : MyBox := MyBox.mk 0", Name.simple "instBox"),
    ("non-Prop theorem : Nat", "theorem badNonProp : Nat := by exact 0", Name.simple "badNonProp")
  ]
  for (label, nSrc, nm) in nonPropCases do
    let nWit := mkTheoremProofWitnessV2 nm #[] (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "zero") #[])
    let nWb : ProofWitnessBundleV2 := { witnesses := #[nWit] }
    let nEc : ElabClaimV2 := {
      base := {
        kind := .alphaEnv, seedPrelude := true
        sourceAddr := AddressV1.b2m16Pure nSrc.toUTF8
        outputAddr := a64 s!"forged/{label}"
      }
      proofWitness? := some nWb.computeDigest
    }
    assertErr s!"Tier-1 REJECTS proofWitness? on {label}"
      (verifyStandaloneElabV2 nEc.encode nSrc.toUTF8 none (some nWb))

  -- 4c. ADVERSARIAL NEGATIVE CONTROL 2: Smuggling `sorry` / `native_decide` inside `by` block REJECTED!
  let sorryBodySrc := "theorem sneakySorry (n : Nat) : n = n := by sorry"
  let witSneaky := mkTheoremProofWitnessV2 (Name.simple "sneakySorry") #[] eqReflNat
  let wbSneaky : ProofWitnessBundleV2 := { witnesses := #[witSneaky] }
  let ecSneaky : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure sorryBodySrc.toUTF8
      outputAddr := a64 "sneaky/sorry"
    }
    proofWitness? := some wbSneaky.computeDigest
  }
  assertErr "Tier-1 REJECTS `by sorry` smuggling in theorem body"
    (verifyStandaloneElabV2 ecSneaky.encode sorryBodySrc.toUTF8 none (some wbSneaky))

  let nativeDecBodySrc := "theorem sneakyNative (n : Nat) : n = n := by native_decide"
  let witNative := mkTheoremProofWitnessV2 (Name.simple "sneakyNative") #[] eqReflNat
  let wbNative : ProofWitnessBundleV2 := { witnesses := #[witNative] }
  let ecNative : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure nativeDecBodySrc.toUTF8
      outputAddr := a64 "sneaky/native"
    }
    proofWitness? := some wbNative.computeDigest
  }
  assertErr "Tier-1 REJECTS `by native_decide` smuggling in theorem body"
    (verifyStandaloneElabV2 ecNative.encode nativeDecBodySrc.toUTF8 none (some wbNative))

  -- 4d. ADVERSARIAL NEGATIVE CONTROL 3: Pollack Defense 5 on `proofWitness?`
  --     (`_Ix.decideCert`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `sorryAx`)!
  for badAx in #[Name.mkStr2 "_Ix" "decideCert",
                 Name.mkStr2 "Lean" "ofReduceBool",
                 Name.mkStr2 "Lean" "ofReduceNat",
                 Name.mkStr2 "Lean" "trustCompiler",
                 Name.simple "sorryAx"] do
    let badTerm := _root_.Ix.Frontend.Expr.mkConst badAx #[]
    let badW := mkTheoremProofWitnessV2 (Name.simple "nat_self_eq") #[] badTerm
    let badWb : ProofWitnessBundleV2 := { witnesses := #[badW] }
    let badEc : ElabClaimV2 := {
      base := {
        kind := .alphaEnv, seedPrelude := true
        sourceAddr := AddressV1.b2m16Pure tier1Bytes
        outputAddr := a64 s!"bad/{badAx}"
      }
      proofWitness? := some badWb.computeDigest
    }
    assertErr s!"Defense 5 REJECTS proof witness referencing {badAx}"
      (verifyStandaloneElabV2 badEc.encode tier1Bytes none (some badWb))

  -- Nested Defense 5 attack: `fun (n : Nat) => _Ix.decideCert` and `fun (n : Nat) => Lean.ofReduceBool`!
  for badAx in #[Name.mkStr2 "_Ix" "decideCert", Name.mkStr2 "Lean" "ofReduceBool"] do
    let nestedBad := _root_.Ix.Frontend.Expr.mkLam (Name.simple "n") natTy
      (_root_.Ix.Frontend.Expr.mkConst badAx #[]) .default
    let badW := mkTheoremProofWitnessV2 (Name.simple "nat_self_eq") #[] nestedBad
    let badWb : ProofWitnessBundleV2 := { witnesses := #[badW] }
    let badEc : ElabClaimV2 := {
      base := {
        kind := .alphaEnv, seedPrelude := true
        sourceAddr := AddressV1.b2m16Pure tier1Bytes
        outputAddr := a64 s!"nestedBad/{badAx}"
      }
      proofWitness? := some badWb.computeDigest
    }
    assertErr s!"Defense 5 REJECTS nested proof witness referencing {badAx}"
      (verifyStandaloneElabV2 badEc.encode tier1Bytes none (some badWb))

  -- Witness bundle mismatch / `.parseOnly` with witness rejected!
  let ecNoWit : ElabClaimV2 := { ecTier1 with proofWitness? := none }
  assertErr "proofWitness? = none with some wb REJECTED"
    (verifyStandaloneElabV2 ecNoWit.encode tier1Bytes (some bundle) (some wb))
  assertErr "proofWitness? = some _ with none wb REJECTED"
    (verifyStandaloneElabV2 ecTier1.encode tier1Bytes (some bundle) none)
  let ecParseWit : ElabClaimV2 := {
    base := {
      kind := .parseOnly, seedPrelude := false
      sourceAddr := AddressV1.b2m16Pure tier1Bytes
      outputAddr := syntaxAddrV1 stx
    }
    proofWitness? := some wbDigest
  }
  assertErr "parseOnly with proofWitness? REJECTED"
    (verifyStandaloneElabV2 ecParseWit.encode tier1Bytes none (some wb))

  -- 4e. Paired E2E negative controls: self-assuming `A ⊢ A`, `bindingAssumed = true`,
  --     unapproved `axioms`, wrong `ctx.binding`.
  let selfAssume : ClaimV1 := .checkEnv
    { spec := a64 "spec/v7", binding := valImp.roleTableDigest, axioms := none }
    rootAddrImp (some rootAddrImp)
  assertErr "Paired V2 REJECTS conditional self-assuming assumptions=some root"
    (verifyPairedElabV2 ecTier1.encode (Ix.ClaimV1.ser selfAssume) tier1Bytes (some bundle) (some wb))
  let bindAssumed : ClaimV1 := .checkEnv
    { spec := a64 "spec/v7", binding := valImp.roleTableDigest, axioms := none, bindingAssumed := true }
    rootAddrImp none
  assertErr "Paired V2 REJECTS bindingAssumed = true"
    (verifyPairedElabV2 ecTier1.encode (Ix.ClaimV1.ser bindAssumed) tier1Bytes (some bundle) (some wb))
  let badAxioms : ClaimV1 := .checkEnv
    { spec := a64 "spec/v7", binding := valImp.roleTableDigest, axioms := some (a64 "evil/ax") }
    rootAddrImp none
  assertErr "Paired V2 REJECTS unapproved axioms = some _"
    (verifyPairedElabV2 ecTier1.encode (Ix.ClaimV1.ser badAxioms) tier1Bytes (some bundle) (some wb))
  let badBind : ClaimV1 := .checkEnv
    { spec := a64 "spec/v7", binding := a64 "wrong/binding", axioms := none }
    rootAddrImp none
  assertErr "Paired V2 REJECTS mismatched ctx.binding"
    (verifyPairedElabV2 ecTier1.encode (Ix.ClaimV1.ser badBind) tier1Bytes (some bundle) (some wb))
  let _ := rootAddr
  let _ := rtDig

/-! ## Test 5: End-to-End `import all` Visibility Enforcement & Private Import Leak Rejection -/

private def testVisibilityImportAllEndToEnd : IO Unit := do
  let (bundle, sortedSyms, _, _) ← mkTestManifestV2
  let leaves := sortedSyms.map entryLeafDigest
  let some privIdx := sortedSyms.findIdx? (·.fullName == "Dep.secretZero")
    | throw <| IO.userError "missing Dep.secretZero"
  let some privPath := orderedMerkleProofV1 leaves privIdx
    | throw <| IO.userError "missing privPath"
  let natTy := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.simple "Nat") #[]
  let privCi : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.mkStr2 "Dep" "secretZero", levelParams := #[], type := natTy }
    value := _root_.Ix.Frontend.Expr.mkConst (_root_.Ix.Frontend.Name.mkStr2 "Nat" "zero") #[]
    hints := .regular 1, safety := .safe, all := #[Name.mkStr2 "Dep" "secretZero"]
  }
  let bundleWithSecret : ImportBundleV2 := {
    bundle with
    symInclusions := bundle.symInclusions.push
      { entry := sortedSyms[privIdx]!, path := privPath, constInfo? := some privCi }
  }
  let impAddr := bundleWithSecret.manifest.computeImportsAddrV2

  -- 5a. NEGATIVE CONTROL: `public import Dep` (NO `import all`!) importing `Dep.secretZero` REJECTED!
  let leakSrc := "module\npublic import Dep\ndef clientOk : Nat := 0"
  let leakEc : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure leakSrc.toUTF8
      outputAddr := a64 "leak/out"
      importsAddr := some impAddr
    }
    moduleName := "Client"
  }
  assertErr "Visibility REJECTS private import Dep.secretZero across plain `public import Dep`"
    (verifyStandaloneElabV2 leakEc.encode leakSrc.toUTF8 (some bundleWithSecret))

  -- 5b. NEGATIVE CONTROL: broken multi-hop chain (`Client --import all--> Mid --import--> Dep`) REJECTED!
  let brokenHopSrc := "module\nimport all Mid\ndef clientOk : Nat := 0"
  let brokenHopBundle : ImportBundleV2 := {
    bundleWithSecret with
    moduleGraph := [
      ("Mid", [{ target := "Dep", isExported := true, importAll := false }]),
      ("Dep", [])
    ]
  }
  let brokenHopEc : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure brokenHopSrc.toUTF8
      outputAddr := a64 "brokenHop/out"
      importsAddr := some impAddr
    }
    moduleName := "Client"
  }
  assertErr "Visibility REJECTS private import across broken multi-hop import-all chain"
    (verifyStandaloneElabV2 brokenHopEc.encode brokenHopSrc.toUTF8 (some brokenHopBundle))

  -- 5c. POSITIVE CONTROL: `import all Dep` ALLOWS importing `Dep.secretZero` in private scope!
  let okAllSrc := "module\nimport all Dep\nprivate def clientUseSecret : Nat := Dep.secretZero"
  let okAllDirs ← assertOk "dirs okAllSrc" (extractV2SourceDirectives okAllSrc)
  let okAllBundle : ImportBundleV2 := {
    bundleWithSecret with
    realizations := #[{
      parentName := "Dep.secretZero"
      realizedName := mkPrivateName "Client" "secretZero.eq_1"
      realizedVis := .privateOnly
      realizedForm := .absent
      inPublicScope := false
    }]
  }
  let valAll ← assertOk "validateImportBundleV2 with import all Dep"
    (validateImportBundleV2 okAllBundle impAddr "Client" okAllDirs.isModuleFile okAllDirs.importEdges)
  let (okAllStx, _) ← assertOk "parse okAllSrc"
    (parseModuleBytesStrict (Sym.ofString okAllDirs.normalizedSrc) valAll.parserEnv)
  let (okAllEnv, _) ← assertOk "elab okAllSrc"
    (elabModuleWithTier1Witnesses okAllStx valAll.baseEnv true none)
  let okAllAlpha ← assertOk "alpha okAllSrc" (alphaEnvAddrV1 okAllEnv)
  let okAllEc : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure okAllSrc.toUTF8
      outputAddr := okAllAlpha
      importsAddr := some impAddr
    }
    moduleName := "Client"
  }
  let _ ← assertOk "Visibility ACCEPTS `import all Dep` using Dep.secretZero in private def"
    (verifyStandaloneElabV2 okAllEc.encode okAllSrc.toUTF8 (some okAllBundle))

  -- 5d. NEGATIVE CONTROL: even WITH `import all Dep`, leaking `Dep.secretZero` into a PUBLIC
  --     declaration's type signature MUST BE REJECTED by `checkElaboratedEnvVisibility`!
  let pubSigLeakSrc := "module\nimport all Dep\ndef leakedPubSig : Dep.secretZero = Dep.secretZero := Eq.refl Dep.secretZero"
  let pubSigDirs ← assertOk "dirs pubSigLeakSrc" (extractV2SourceDirectives pubSigLeakSrc)
  let (pubSigStx, _) ← assertOk "parse pubSigLeakSrc"
    (parseModuleBytesStrict (Sym.ofString pubSigDirs.normalizedSrc) valAll.parserEnv)
  let (pubSigEnv, _) ← assertOk "elab pubSigLeakSrc"
    (elabModuleWithTier1Witnesses pubSigStx valAll.baseEnv true none)
  let pubSigAlpha ← assertOk "alpha pubSigLeakSrc" (alphaEnvAddrV1 pubSigEnv)
  let pubSigEc : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure pubSigLeakSrc.toUTF8
      outputAddr := pubSigAlpha
      importsAddr := some impAddr
    }
    moduleName := "Client"
  }
  assertErr "Visibility REJECTS private constant leaked into public declaration signature even under import all"
    (verifyStandaloneElabV2 pubSigEc.encode pubSigLeakSrc.toUTF8 (some okAllBundle))

  -- 5e. NEGATIVE CONTROL: Tier-1 proof witness referencing foreign `privateOnly` constant `Dep.secretZero`
  --     WITHOUT `import all Dep` (even when `symInclusions` only included public `Dep.pubZero`!) REJECTED!
  let witLeakSrc := "module\npublic import Dep\ntheorem wit_priv_leak : True := by ring"
  let witLeakTerm := _root_.Ix.Frontend.Expr.mkApp
    (_root_.Ix.Frontend.Expr.mkLam (Name.simple "_") natTy
      (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "True" "intro") #[]) .default)
    (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Dep" "secretZero") #[])
  let witLeak := mkTheoremProofWitnessV2 (Name.simple "wit_priv_leak") #[] witLeakTerm
  let wbLeak : ProofWitnessBundleV2 := { witnesses := #[witLeak] }
  let witLeakEc : ElabClaimV2 := {
    base := {
      kind := .alphaEnv, seedPrelude := true
      sourceAddr := AddressV1.b2m16Pure witLeakSrc.toUTF8
      outputAddr := a64 "witLeak/out"
      importsAddr := some bundle.manifest.computeImportsAddrV2
    }
    proofWitness? := some wbLeak.computeDigest
    moduleName := "Client"
  }
  assertErr "Visibility REJECTS Tier-1 proof witness referencing foreign privateOnly Dep.secretZero without import all"
    (verifyStandaloneElabV2 witLeakEc.encode witLeakSrc.toUTF8 (some bundle) (some wbLeak))

  -- 5f. NEGATIVE CONTROL: hidden target excluded even under `import all Dep`!
  let hiddenBundle : ImportBundleV2 := {
    okAllBundle with
    hiddenTargets := ["Dep.secretZero"]
  }
  assertErr "Visibility REJECTS hidden target in symInclusions"
    (verifyStandaloneElabV2 okAllEc.encode okAllSrc.toUTF8 (some hiddenBundle))

/-! ## Test 6: P2-C Live Elaborator Bug Regressions (P0 `ite_and` Cycle-Free `simp`, Bug #7 `LE`/`LT`, Bug #8 `<|`/`|>`, Section `variable` Filtering) -/

private def testP2CElaboratorBugFixes : IO Unit := do
  -- 6a. P0 Bug #1: `ite_and` with accumulated `@[simp]` lemmas MUST terminate cleanly (zero hang!)
  let simpSpam :=
    "@[simp] theorem s1 (P : Prop) : (P ∧ True) ↔ P := Iff.intro And.left (fun h => And.intro h True.intro)\n" ++
    "@[simp] theorem s2 (P : Prop) : (True ∧ P) ↔ P := Iff.intro And.right (fun h => And.intro True.intro h)\n" ++
    "@[simp] theorem s3 (P : Prop) : (P ∨ False) ↔ P := Iff.intro (fun h => Or.elim h (fun x => x) False.elim) Or.inl\n" ++
    "@[simp] theorem s4 (P : Prop) : (P ∧ P) ↔ P := Iff.intro And.left (fun h => And.intro h h)\n" ++
    "theorem ite_and_no_hang {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] (a b : α) :\n" ++
    "    ite (P ∧ Q) a b = ite P (ite Q a b) b := by\n" ++
    "  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]\n"
  let (stxIte, _) ← assertOk "parse ite_and_no_hang" (parseModuleWithEnv simpSpam "<ite_and>" defaultParserEnv)
  -- Must terminate deterministically (either .ok or clean .error without hanging!)
  match elabModuleSyntax stxIte IxElabEnv.empty true with
  | .ok _ | .error _ => pure ()

  -- 6b. Bug #7 (`LE`/`LT` seeded as proper `class` structures with `.le`/`.lt` projections) & Bug #8 (`<|` / `|>`)
  let bugs78Src :=
    "structure MyBox where\n" ++
    "  val : Nat\n" ++
    "instance instLEMyBox : LE MyBox := ⟨fun a b => LE.le a.val b.val⟩\n" ++
    "instance instLTMyBox : LT MyBox := ⟨fun a b => LT.lt a.val b.val⟩\n" ++
    "def pipeLeft : Nat := Nat.succ <| 41\n" ++
    "def pipeRight : Nat := 41 |> Nat.succ\n" ++
    "def pipeChain : Nat := 1 |> Nat.succ |> Nat.succ\n" ++
    "theorem pipe_eq : pipeLeft = pipeRight := Eq.refl 42\n" ++
    "theorem pipe_chain_eq : pipeChain = 3 := Eq.refl 3\n"
  let (stx78, _) ← assertOk "parse bugs78Src" (parseModuleWithEnv bugs78Src "<bugs78>" defaultParserEnv)
  let env78 ← assertOk "elab bugs78Src (LE/LT structure + <| / |>)" (elabModuleSyntax stx78 IxElabEnv.empty true)
  assertTrue "LE registered in structTable" (env78.structTable.contains (Name.simple "LE"))
  assertTrue "LT registered in structTable" (env78.structTable.contains (Name.simple "LT"))
  assertTrue "LE.le projection exists" (env78.contains (Name.mkStr2 "LE" "le"))
  assertTrue "LT.lt projection exists" (env78.contains (Name.mkStr2 "LT" "lt"))
  assertTrue "LE isClass = true" ((env78.structTable.get? (Name.simple "LE")).map (·.isClass) == some true)
  assertTrue "pipeLeft elaborated" (env78.contains (Name.simple "pipeLeft"))
  assertTrue "pipeRight elaborated" (env78.contains (Name.simple "pipeRight"))

  -- 6c. Section `variable` filtering (shadowed vars + unused `Sort*` + bare re-binders) & `¬a ≠ b` precedence
  let secVarSrc :=
    "section Miscellany\n" ++
    "variable {α : Sort*}\n" ++
    "class MyFact (p : Prop) : Prop where\n" ++
    "  out : p\n" ++
    "end Miscellany\n" ++
    "section Propositional\n" ++
    "variable {a b : Prop}\n" ++
    "def MyXor (a b : Prop) := (a ∧ ¬b) ∨ (b ∧ ¬a)\n" ++
    "theorem myXor_def {a b : Prop} : MyXor a b ↔ (a ∧ ¬b) ∨ (b ∧ ¬a) := Iff.intro (fun h => h) (fun h => h)\n" ++
    "axiom not_ne_test {α : Sort*} {x y : α} : ¬x ≠ y ↔ x = y\n" ++
    "end Propositional\n"
  let (stxSec, _) ← assertOk "parse secVarSrc" (parseModuleWithEnv secVarSrc "<secvar>" defaultParserEnv)
  let envSec ← assertOk "elab secVarSrc (filtered section vars + Sort* + ¬x ≠ y)"
    (elabModuleSyntax stxSec IxElabEnv.empty true)
  assertTrue "MyFact elaborated cleanly under variable {α : Sort*}" (envSec.contains (Name.simple "MyFact"))
  assertTrue "myXor_def elaborated without shadowed var mvars" (envSec.contains (Name.simple "myXor_def"))
  assertTrue "not_ne_test elaborated cleanly" (envSec.contains (Name.simple "not_ne_test"))

/-! ## Test 7: Live `MetaIrBridge` (`MetaHost` Implementation over `IxElabEnv` / `MetaCore` v2) -/

private def testMetaIrBridgeLiveHost : IO Unit := do
  let baseSrc :=
    "class TagBox (α : Type) where\n" ++
    "  tag : Nat\n" ++
    "instance instTagBoxNat : TagBox Nat where\n" ++
    "  tag := 7\n" ++
    "def doubleOne : Nat := Nat.add 1 1\n"
  let (stx, _) ← assertOk "parse baseSrc for MetaIrBridge" (parseModuleWithEnv baseSrc "<metair>" defaultParserEnv)
  let env ← assertOk "elab baseSrc for MetaIrBridge" (elabModuleSyntax stx IxElabEnv.empty true)
  let host0 := IxElabMetaHost.ofElabState {} { env }
  let natExpr := _root_.Ix.Frontend.Expr.mkConst (Name.simple "Nat") #[]
  let dblExpr := _root_.Ix.Frontend.Expr.mkConst (Name.simple "doubleOne") #[]
  let twoExpr := _root_.Ix.Frontend.Expr.mkNatLit 2
  let goalTag := _root_.Ix.Frontend.Expr.mkApp (_root_.Ix.Frontend.Expr.mkConst (Name.simple "TagBox") #[]) natExpr
  let (vDbl, host1) := host0.internExpr dblExpr
  let (vTwo, host2) := host1.internExpr twoExpr
  let (vGoal, host3) := host2.internExpr goalTag
  -- Build a real Lean 4.37 `IrProg` calling `lean_infer_type`, `lean_is_expr_def_eq`, and `Lean.Meta.synthInstance?`!
  let entryNm : IrName := IrName.str .anonymous "test_bridge"
  let fnInfer : IrDecl := .fdecl entryNm
    #[{ x := 0 }, { x := 1 }, { x := 2 }] .object
    (.vdecl 3 .object (.fap (IrName.str .anonymous "lean_infer_type") #[.var 0])
    (.vdecl 4 .object (.fap (IrName.str .anonymous "lean_is_expr_def_eq") #[.var 0, .var 1])
    (.vdecl 5 .object (.fap (IrName.str (IrName.str (IrName.str .anonymous "Lean") "Meta") "synthInstance?") #[.var 2])
    (.vdecl 6 .object (.ctor { cidx := 0, size := 3 } #[.var 3, .var 4, .var 5])
    (.ret (.var 6))))))
  let prog : IrProg := compileDecls #[fnInfer]
  let (resVal, _stAfter, hostAfter) ←
    match runMetaIrWithElabHost prog entryNm #[vDbl, vTwo, vGoal] IrState.init host3 with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"FAIL (MetaIrBridge run): {repr e}"
  assertTrue "MetaIrBridge executed 3 host callbacks" (hostAfter.callbacksRun == 3)
  match resVal with
  | .ctor 0 #[tyOpt, eqVal, instOpt] _ =>
    -- 1. `inferType(doubleOne) = some Nat`
    match tyOpt with
    | .ctor 1 #[.exprHandle hid] _ =>
      assertTrue "MetaIrBridge inferType(doubleOne) = Nat" (hostAfter.exprHandles[hid]? == some natExpr)
    | _ => throw <| IO.userError "FAIL: MetaIrBridge inferType did not return some exprHandle"
    -- 2. `isDefEq(doubleOne, 2) = true`
    assertTrue "MetaIrBridge isExprDefEq(doubleOne, 2) = true" (eqVal == Val.ofBool true)
    -- 3. `synthInstance(TagBox Nat) = some instTagBoxNat`
    match instOpt with
    | .ctor 1 #[.exprHandle iid] _ =>
      assertTrue "MetaIrBridge synthInstance(TagBox Nat) = instTagBoxNat"
        (hostAfter.exprHandles[iid]? == some (_root_.Ix.Frontend.Expr.mkConst (Name.simple "instTagBoxNat") #[]))
    | _ => throw <| IO.userError "FAIL: MetaIrBridge synthInstance did not return some inst"
  | _ => throw <| IO.userError "FAIL: unexpected MetaIrBridge tuple result"

  -- Negative control: `elabAddDecl` MUST reject type-mismatched definition value!
  let (vNatTy, host4) := hostAfter.internExpr natExpr
  let (vPropVal, host5) := host4.internExpr _root_.Ix.Frontend.Expr.mkProp
  let badDeclVal : Val :=
    .ctor 1 #[.str "badMetaIrDef", .array #[], vNatTy, vPropVal, .nat 0] ByteArray.empty
  let badEntry : IrName := IrName.str .anonymous "bad_add"
  let badFn : IrDecl := .fdecl badEntry #[{ x := 0 }] .object
    (.vdecl 1 .object (.fap (IrName.str .anonymous "lean_elab_add_decl") #[.var 0])
    (.ret (.var 1)))
  match runMetaIrWithElabHost (compileDecls #[badFn]) badEntry #[badDeclVal] IrState.init host5 with
  | .ok _ => throw <| IO.userError "FAIL: MetaIrBridge elabAddDecl accepted type-mismatched defn!"
  | .error _ => pure ()

/-! ## Test 8: Authenticated Transitive Import Loader (`ImportBridge`) -/

private def testImportBridgeEndToEnd : IO Unit := do
  -- 8a. Lean 4.37 header edge extraction (`module`, `public import`, `private import`, `import all`, `meta import`)
  let hdrSrc :=
    "/- comment -/\n" ++
    "module\n" ++
    "public import Dep.A\n" ++
    "private import Dep.B\n" ++
    "import all Dep.C\n" ++
    "meta import Dep.D\n" ++
    "def client : Nat := 0\n"
  let (isMod, edges) := extractFileImportEdges hdrSrc
  assertTrue "extractFileImportEdges detects module" isMod
  assertTrue "extractFileImportEdges extracts 4 edges" (edges.length == 4)
  assertTrue "edge 0 public import Dep.A" (edges[0]? == some { target := "Dep.A", isExported := true, importAll := false, isMeta := false })
  assertTrue "edge 1 private import Dep.B" (edges[1]? == some { target := "Dep.B", isExported := false, importAll := false, isMeta := false })
  assertTrue "edge 2 import all Dep.C" (edges[2]? == some { target := "Dep.C", isExported := false, importAll := true, isMeta := false })
  assertTrue "edge 3 meta import Dep.D" (edges[3]? == some { target := "Dep.D", isExported := false, importAll := false, isMeta := true })
  assertTrue "moduleNameOfRelPath converts path" (moduleNameOfRelPath "Mathlib/Algebra/Group/Basic.lean" == "Mathlib.Algebra.Group.Basic")

  -- 8b. `buildAuthenticatedImportBundleV2` → `loadFromImportBundleV2` round-trip + visibility masking!
  let (_, rtBytes, _) ← assertOk "mkCoreRoleTableV6 for ImportBridge" mkCoreRoleTableV6
  let natTy := _root_.Ix.Frontend.Expr.mkConst (Name.simple "Nat") #[]
  let zeroExpr := _root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "zero") #[]
  let exposedDef : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.mkStr2 "Lib" "exposedVal", levelParams := #[], type := natTy }
    value := zeroExpr, hints := .abbrev, safety := .safe, all := #[Name.mkStr2 "Lib" "exposedVal"]
  }
  let unexposedDef : Ix.ConstantInfo := .defnInfo {
    cnst := { name := Name.mkStr2 "Lib" "opaqueVal", levelParams := #[], type := natTy }
    value := zeroExpr, hints := .regular 1, safety := .safe, all := #[Name.mkStr2 "Lib" "opaqueVal"]
  }
  let entries : Array (Ix.ConstantInfo × VisibilityEntry) := #[
    (exposedDef, { constName := "Lib.exposedVal", ownerModule := "Lib", visibility := .exported, exportForm := .asIs }),
    (unexposedDef, { constName := "Lib.opaqueVal", ownerModule := "Lib", visibility := .exported, exportForm := .asAxiom })
  ]
  let pspec : AuthParserSpecV1 := { entries := [] }
  let modGraph : List (String × List ImportEdge) := [
    ("Client", [{ target := "Lib", isExported := true, importAll := false }]),
    ("Lib", [])
  ]
  let (bundle, impAddr) ← assertOk "buildAuthenticatedImportBundleV2"
    (buildAuthenticatedImportBundleV2 entries pspec rtBytes modGraph [])
  let loaded ← assertOk "loadFromImportBundleV2 (public scope masks unexposed body!)"
    (loadFromImportBundleV2 bundle impAddr "Client" true [{ target := "Lib", isExported := true, importAll := false }] {} true)
  assertTrue "ImportBridge loaded 2 constants" (loaded.importedCount == 2)
  assertTrue "ImportBridge masked 1 unexposed (.asAxiom) def to opaque in public scope" (loaded.opaqueMasked == 1)
  match loaded.elabEnv.find? (Name.mkStr2 "Lib" "opaqueVal") with
  | some (.defnInfo dv) => assertTrue "unexposed def masked to hints=.opaque" (dv.hints == .opaque)
  | _ => throw <| IO.userError "FAIL: Lib.opaqueVal missing from LoadedImportEnv"
  -- Tampered importsAddr MUST fail closed!
  assertErr "loadFromImportBundleV2 rejects tampered importsAddr"
    (loadFromImportBundleV2 bundle (a64 "tampered/import/bridge") "Client" true [{ target := "Lib", isExported := true, importAll := false }])
  -- Elaborate client source referencing imported `Lib.exposedVal` via `elabStxWithLoadedImports`!
  let clientSrc := "def useLib : Nat := Lib.exposedVal"
  let (cStx, _) ← assertOk "parse useLib" (parseModuleWithEnv clientSrc "<client>" loaded.parserEnv)
  match elabStxWithLoadedImports cStx loaded true false with
  | .ok cEnv => assertTrue "useLib elaborated against LoadedImportEnv" (cEnv.contains (Name.simple "useLib"))
  | .error e => throw <| IO.userError s!"FAIL (elabStxWithLoadedImports): {e.msg}"

/-! ## Test 9: Phase 3 Track P3-A Hill-Climb Features & Regressions -/

private def testPhase3HillClimbFeatures : IO Unit := do
  -- 9a. `AttrGen`: `@[to_additive]`, `@[to_dual]`, `@[simps]`, `alias`, `alias ⟨a, b⟩`, `export`,
  --     and soundness check `checkExprAppsWellTyped` rejecting ill-typed applications!
  let attrSrc :=
    "class MyMul (α : Type) where\n" ++
    "  mul : α → α → α\n" ++
    "class MyAdd (α : Type) where\n" ++
    "  add : α → α → α\n" ++
    "@[to_additive]\n" ++
    "theorem my_mul_self {α : Type} [MyMul α] (a : α) : MyMul.mul a a = MyMul.mul a a := Eq.refl _\n" ++
    "structure PairBox (α : Type) where\n" ++
    "  fstVal : α\n" ++
    "  sndVal : α\n" ++
    "@[simps]\n" ++
    "def mkPairBox {α : Type} (x : α) : PairBox α := PairBox.mk x x\n" ++
    "theorem pair_iff (P : Prop) : P ↔ P := Iff.intro (fun h => h) (fun h => h)\n" ++
    "alias pair_iff_alias := pair_iff\n" ++
    "alias ⟨pair_iff_fwd, pair_iff_bwd⟩ := pair_iff\n" ++
    "namespace ExportedNs\n" ++
    "def hiddenVal : Nat := 7\n" ++
    "end ExportedNs\n" ++
    "export ExportedNs (hiddenVal)\n"
  let (stxAttr, _) ← assertOk "parse attrSrc" (parseModuleWithEnv attrSrc "<attrgen>" defaultParserEnv)
  let envAttr ← assertOk "elab attrSrc (AttrGen)" (elabModuleSyntax stxAttr IxElabEnv.empty true)
  assertTrue "AttrGen @[to_additive] generated my_add_self" (envAttr.contains (Name.simple "my_add_self"))
  assertTrue "AttrGen @[simps] generated mkPairBox_fstVal" (envAttr.contains (Name.simple "mkPairBox_fstVal"))
  assertTrue "AttrGen @[simps] generated mkPairBox_sndVal" (envAttr.contains (Name.simple "mkPairBox_sndVal"))
  assertTrue "AttrGen `alias` generated pair_iff_alias" (envAttr.contains (Name.simple "pair_iff_alias"))
  assertTrue "AttrGen `alias ⟨fwd, bwd⟩` generated pair_iff_fwd" (envAttr.contains (Name.simple "pair_iff_fwd"))
  assertTrue "AttrGen `alias ⟨fwd, bwd⟩` generated pair_iff_bwd" (envAttr.contains (Name.simple "pair_iff_bwd"))
  assertTrue "AttrGen `export` exposed hiddenVal" (envAttr.contains (Name.simple "hiddenVal"))
  let (stxUseExp, _) ← assertOk "parse useExported"
    (parseModuleWithEnv "def useExported : Nat := hiddenVal\n" "<useexp>" defaultParserEnv)
  let envUseExp ← assertOk "elab useExported against exported hiddenVal"
    (elabModuleSyntax stxUseExp envAttr true)
  assertTrue "useExported elaborated cleanly" (envUseExp.contains (Name.simple "useExported"))
  -- Soundness negative control: `checkExprAppsWellTyped` rejects applying `Nat.succ : Nat → Nat` to `Prop`!
  let badApp := _root_.Ix.Frontend.Expr.mkApp
    (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "succ") #[])
    _root_.Ix.Frontend.Expr.mkProp
  assertTrue "AttrGen checkExprAppsWellTyped rejects ill-typed `Nat.succ Prop`"
    (!Ix.Frontend.Elab.AttrGen.checkExprAppsWellTyped 32 {} { env := envAttr } badApp)
  let goodApp := _root_.Ix.Frontend.Expr.mkApp
    (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "succ") #[])
    (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "zero") #[])
  assertTrue "AttrGen checkExprAppsWellTyped accepts well-typed `Nat.succ Nat.zero`"
    (Ix.Frontend.Elab.AttrGen.checkExprAppsWellTyped 32 {} { env := envAttr } goodApp)

  -- 9b. Bound-aware `collectFreeStxIdentNames` + incremental anonymous `instance` disambiguation!
  --     Simulates per-chunk incremental elaboration where `Scope` resets `_inst_0` across chunks AND
  --     `fun s t => ...` reuses section variable names `{s t : MySet α}`!
  let chunk1Src :=
    "structure MySet (α : Type) where\n" ++
    "  pred : α → Prop\n" ++
    "class MyUnion (γ : Type) where\n" ++
    "  uop : γ → γ → γ\n" ++
    "class MyInter (γ : Type) where\n" ++
    "  iop : γ → γ → γ\n"
  let (stxC1, _) ← assertOk "parse chunk1Src" (parseModuleWithEnv chunk1Src "<c1>" defaultParserEnv)
  let envC1 ← assertOk "elab chunk1Src" (elabModuleSyntax stxC1 IxElabEnv.empty true)
  let chunk2Src :=
    "variable {α : Type} {s t : MySet α}\n" ++
    "instance : MyUnion (MySet α) := ⟨fun s t => ⟨fun x => s.pred x ∨ t.pred x⟩⟩\n"
  let (stxC2, _) ← assertOk "parse chunk2Src" (parseModuleWithEnv chunk2Src "<c2>" defaultParserEnv)
  let envC2 ← assertOk "elab chunk2Src (anon inst 1)" (elabModuleSyntax stxC2 envC1 true)
  let chunk3Src :=
    "variable {α : Type} {s t : MySet α}\n" ++
    "instance : MyInter (MySet α) := ⟨fun s t => ⟨fun x => s.pred x ∧ t.pred x⟩⟩\n"
  let (stxC3, _) ← assertOk "parse chunk3Src" (parseModuleWithEnv chunk3Src "<c3>" defaultParserEnv)
  let envC3 ← assertOk "elab chunk3Src (anon inst 2)" (elabModuleSyntax stxC3 envC2 true)
  let chunk4Src :=
    "variable {α : Type} {s t : MySet α}\n" ++
    "def useBothAnon (a b : MySet α) : MySet α := MyUnion.uop a (MyInter.iop a b)\n"
  let (stxC4, _) ← assertOk "parse chunk4Src" (parseModuleWithEnv chunk4Src "<c4>" defaultParserEnv)
  let envC4 ← assertOk "elab chunk4Src (BOTH anon insts survive & have ZERO phantom {s t} params!)"
    (elabModuleSyntax stxC4 envC3 true)
  assertTrue "useBothAnon elaborated cleanly" (envC4.contains (Name.simple "useBothAnon"))
  assertTrue "anon inst 1 (_inst_0) preserved" (envC4.contains (Name.simple "_inst_0"))
  assertTrue "anon inst 2 disambiguated (_inst_1)" (envC4.contains (Name.simple "_inst_1"))

  -- 9c. `Type*` universe generalization, `class ... extends` local parent BFS, `abbrev` carrier
  --     unfolding (`unfoldAbbrevHeadName?`), multi-base `{ b1, b2 with }`, numeric `.1`/`.2` on
  --     implicit `Iff`, and `dottedSelfRec`!
  let p3CoreSrc :=
    "class SemiA (α : Type*) where\n" ++
    "  opA : α → α\n" ++
    "class MonA (α : Type*) extends SemiA α where\n" ++
    "  unitA : α\n" ++
    "def useParentBfs {α : Type*} [MonA α] (x : α) : α := SemiA.opA x\n" ++
    "structure CarrierBox (α : Type) where\n" ++
    "  item : α\n" ++
    "class BoxTag (γ : Type) where\n" ++
    "  tagVal : γ → Nat\n" ++
    "instance instBoxTagCarrier {α : Type} : BoxTag (CarrierBox α) := ⟨fun _ => 42⟩\n" ++
    "abbrev CarrierAlias (α : Type) := CarrierBox α\n" ++
    "def useAbbrevInst {α : Type} (x : CarrierAlias α) : Nat := BoxTag.tagVal x\n" ++
    "structure Base1 where\n" ++
    "  f1 : Nat\n" ++
    "structure Base2 where\n" ++
    "  f2 : Nat\n" ++
    "structure Combined extends Base1, Base2 where\n" ++
    "  f3 : Nat\n" ++
    "def mkCombined (b1 : Base1) (b2 : Base2) : Combined := { b1, b2 with f3 := 3 }\n" ++
    "theorem iffImp {P Q : Prop} (h : P ↔ Q) : P → Q := h.1\n" ++
    "def MyRec.countdown (n : Nat) : Nat :=\n" ++
    "  match n with\n" ++
    "  | 0 => 0\n" ++
    "  | k + 1 => countdown k\n"
  let (stxP3, _) ← assertOk "parse p3CoreSrc" (parseModuleWithEnv p3CoreSrc "<p3core>" defaultParserEnv)
  let envP3 ← assertOk "elab p3CoreSrc (Type*, parent BFS, abbrev inst, multi-base, .1, dottedSelfRec)"
    (elabModuleSyntax stxP3 IxElabEnv.empty true)
  assertTrue "useParentBfs elaborated" (envP3.contains (Name.simple "useParentBfs"))
  assertTrue "useAbbrevInst elaborated" (envP3.contains (Name.simple "useAbbrevInst"))
  assertTrue "mkCombined elaborated" (envP3.contains (Name.simple "mkCombined"))
  assertTrue "iffImp elaborated" (envP3.contains (Name.simple "iffImp"))
  assertTrue "MyRec.countdown elaborated via dottedSelfRec" (envP3.contains (Name.mkStr2 "MyRec" "countdown"))

  -- 9d. `isDefEqPureBudget` Nat.succ ↔ .lit + structure-η + `unfoldAbbrevHeadName?` unit check
  let twoLit := _root_.Ix.Frontend.Expr.mkNatLit 2
  let twoSucc := _root_.Ix.Frontend.Expr.mkApp
    (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "succ") #[])
    (_root_.Ix.Frontend.Expr.mkApp
      (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "succ") #[])
      (_root_.Ix.Frontend.Expr.mkConst (Name.mkStr2 "Nat" "zero") #[]))
  let (litEq, _) := Ix.Frontend.Elab.isDefEqPure {} { env := envP3 } 32 twoLit twoSucc
  assertTrue "isDefEqPure equates Nat literal 2 with Nat.succ (Nat.succ Nat.zero)" litEq
  assertTrue "unfoldAbbrevHeadName? unfolds CarrierAlias -> CarrierBox"
    (Ix.Frontend.Elab.unfoldAbbrevHeadName? envP3 4 (Name.simple "CarrierAlias") == some (Name.simple "CarrierBox"))

  -- 9e. Dependent untyped binder MVar instantiation before De Bruijn abstraction (`mkForallFVars`):
  --     `∀ a b, p a b` where `b : ?Tb := β a` MUST contain ZERO dangling `.fvar`s!
  let depSrc :=
    "variable {α : Sort*} {β : α → Sort*}\n" ++
    "theorem dep_forall2_imp {p q : ∀ a, β a → Prop} (h : ∀ a b, p a b → q a b) :\n" ++
    "    (∀ a b, p a b) → ∀ a b, q a b := fun hp a b => h a b (hp a b)\n"
  let (stxDep, _) ← assertOk "parse depSrc" (parseModuleWithEnv depSrc "<dep>" defaultParserEnv)
  let envDep ← assertOk "elab depSrc (dependent untyped ∀ a b)" (elabModuleSyntax stxDep IxElabEnv.empty true)
  match envDep.find? (Name.simple "dep_forall2_imp") with
  | some (.thmInfo tv) =>
    let rec hasAnyFVar : Nat → Ix.Expr → Bool
      | 0, _ => false
      | k + 1, e => match e with
        | .fvar _ _ => true
        | .app f a _ => hasAnyFVar k f || hasAnyFVar k a
        | .lam _ t b _ _ => hasAnyFVar k t || hasAnyFVar k b
        | .forallE _ t b _ _ => hasAnyFVar k t || hasAnyFVar k b
        | .letE _ t v b _ _ => hasAnyFVar k t || hasAnyFVar k v || hasAnyFVar k b
        | .proj _ _ s _ => hasAnyFVar k s
        | .mdata _ x _ => hasAnyFVar k x
        | _ => false
    assertTrue "dep_forall2_imp type has ZERO dangling fvars" (!hasAnyFVar 256 tv.cnst.type)
    assertTrue "dep_forall2_imp value has ZERO dangling fvars" (!hasAnyFVar 256 tv.value)
  | _ => throw <| IO.userError "FAIL: dep_forall2_imp missing"

  -- 9f. Generalized dot-notation on dotted local-variable identifiers with non-first receiver slot
  --     AND pre-unify lookahead typing untyped lambda arguments (`s.myFilter (fun x => ...)`!)
  let dotGenSrc :=
    "structure MyBag (α : Type) where\n" ++
    "  head : α\n" ++
    "def MyBag.myFilter {α : Type} (p : α → Prop) (b : MyBag α) : MyBag α := b\n" ++
    "theorem bag_filter_id {α : Type} (b : MyBag α) (p : α → Prop) :\n" ++
    "    b.myFilter p = b := Eq.refl b\n" ++
    "theorem bag_filter_lam {α : Type} (b : MyBag α) :\n" ++
    "    (b.myFilter fun x => x = x) = b := Eq.refl b\n"
  let (stxDotGen, _) ← assertOk "parse dotGenSrc" (parseModuleWithEnv dotGenSrc "<dotgen>" defaultParserEnv)
  let envDotGen ← assertOk "elab dotGenSrc (non-first receiver dotted local ident + pre-unify lambda)"
    (elabModuleSyntax stxDotGen IxElabEnv.empty true)
  assertTrue "bag_filter_id elaborated" (envDotGen.contains (Name.simple "bag_filter_id"))
  assertTrue "bag_filter_lam elaborated" (envDotGen.contains (Name.simple "bag_filter_lam"))

def runAll : IO Unit := do
  testVisibilityModelAndRealizeConst
  testImportManifestV2RoundTripAndValidation
  testSafeSetOptionAllowlistAndBans
  testTier1ProofIrrelevantStatementCertification
  testVisibilityImportAllEndToEnd
  testP2CElaboratorBugFixes
  testMetaIrBridgeLiveHost
  testImportBridgeEndToEnd
  testPhase3HillClimbFeatures
  IO.println "OK Tests.Ix.ElabV2Tests: all positive & adversarial Tier-1, Visibility, ImportManifestV2, safe set_option, P2-C fixes, MetaIrBridge, ImportBridge, Phase 3 P3-A, and Defense 1-5 tests passed"

end Tests.Ix.ElabV2Tests

def main : IO Unit := Tests.Ix.ElabV2Tests.runAll
