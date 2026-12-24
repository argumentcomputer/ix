import Lake
open System Lake DSL

package aiur where
  version := v!"0.5.0"
  -- Preserve the elaboration of the verified 4.29 monadic definitions.
  leanOptions := #[
    ⟨`backward.do.legacy, true⟩,
    ⟨`weak.linter.constructorNameAsVariable, false⟩,
    ⟨`weak.linter.defProp, false⟩,
    ⟨`weak.linter.deprecated, false⟩,
    ⟨`weak.linter.style.haveILetI, false⟩,
    ⟨`weak.linter.unnecessarySeqFocus, false⟩,
    ⟨`weak.linter.unnecessarySimpa, false⟩,
    ⟨`weak.linter.unreachableTactic, false⟩,
    ⟨`weak.linter.unusedSectionVars, false⟩,
    ⟨`weak.linter.unusedSimpArgs, false⟩,
    ⟨`weak.linter.unusedTactic, false⟩,
    ⟨`weak.linter.unusedVariables, false⟩
  ]

require "leanprover-community" / "mathlib" @ git "v4.34.1"

/- The BLAKE3 specification the library is proved against (`Blake3.Pure`), the same pinned
revision as the root, IxVM and MultiStark packages. -/
require Blake3 from git
  "https://github.com/argumentcomputer/Blake3.lean" @ "3f8b805614a0bae1c033469ff893a8f0ee85f601"

/-- Keep ordinary Cargo builds independent of Lean. Only the Lean executable
link step needs this archive and the small C object-ABI adapter. -/
target aiur_rs pkg : FilePath := do
  let aiurSources ← inputDir (pkg.dir / ".." / "crates" / "aiur" / "src") true (fun path => path.extension == some "rs")
  let ffiSources ← inputDir (pkg.dir / ".." / "crates" / "aiur-ffi" / "src") true (fun path => path.extension == some "rs")
  let sources := aiurSources.zipWith (fun a b => (a, b)) ffiSources
  let manifests := Job.collectArray #[
    ← inputTextFile (pkg.dir / ".." / "crates" / "aiur" / "Cargo.toml"),
    ← inputTextFile (pkg.dir / ".." / "crates" / "aiur-ffi" / "Cargo.toml"),
    ← inputTextFile (pkg.dir / ".." / "Cargo.toml"),
    ← inputTextFile (pkg.dir / ".." / "Cargo.lock"),
    ← inputTextFile (pkg.dir / ".." / "rust-toolchain.toml")]
  let deps := sources.zipWith (fun a b => (a,b)) manifests
  let output := pkg.staticLibDir / nameToStaticLib "aiur_rs"
  buildFileAfterDep output deps fun _ => do
    proc { cmd := "cargo", args := #["build", "--release", "-p", "aiur-ffi", "--lib", "--locked"], cwd := pkg.dir / ".." } (quiet := true)
    copyFile (pkg.dir / ".." / "target" / "release" / nameToStaticLib "aiur_ffi") output

target execution_o pkg : FilePath := do
  let source ← inputTextFile (pkg.dir / "c" / "execution.c")
  buildO (pkg.buildDir / "c" / "execution.o") source
    #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc" getLeanTrace

@[default_target]
lean_lib Aiur where
  globs := #[.andSubmodules `Aiur]

lean_lib AiurTests

@[test_driver]
lean_exe aiur_tests where
  root := `AiurTests
  moreLinkObjs := #[execution_o, aiur_rs]

lean_exe blake3_stats where
  root := `Examples.Blake3

lean_exe aiur_execution where
  root := `Examples.Execution
  moreLinkObjs := #[execution_o, aiur_rs]

lean_exe execution_tests where
  root := `Examples.ExecutionChecks
  moreLinkObjs := #[execution_o, aiur_rs]

lean_exe trace_tests where
  root := `Examples.TraceChecks
  moreLinkObjs := #[execution_o, aiur_rs]

lean_exe aiur_hints where
  root := `Examples.ExecutionHints
  moreLinkObjs := #[execution_o, aiur_rs]

lean_exe trie_export where
  root := `Examples.Trie

lean_exe u32_tests where
  root := `Examples.U32

lean_exe library_tests where
  root := `Examples.LibraryChecks

lean_exe grouping_example where
  root := `Examples.Grouping

/-- Writes or checks the depth-pass fixture `crates/aiur/tests/fixtures/depth.ixa`. -/
lean_exe depth_example where
  root := `Examples.Depth

lean_exe grouping_tune where
  root := `Examples.GroupingTune

/-- Searches for a function-grouping policy from `grouping_tune --metrics`
output and measured row counts (see `Examples/GroupingSearch.lean`). -/
lean_exe grouping_search where
  root := `Examples.GroupingSearch

lean_exe bn254_execution_fixture where
  root := `Examples.BN254Execution
lean_exe bn254_trace_fixture where
  root := `Examples.BN254Trace
lean_exe bn254_grouped_fixture where
  root := `Examples.BN254Grouped
lean_exe bn254_gap_fixture where
  root := `Examples.BN254Gap
lean_exe bn254_inactive_fixture where
  root := `Examples.BN254Inactive
lean_exe bn254_fq_fixture where
  root := `Examples.BN254Fq
lean_exe bn254_fq_relation_fixture where
  root := `Examples.BN254FqRelation
lean_exe bn254_g1_fixture where
  root := `Examples.BN254G1
lean_exe bn254_g1_encoding_fixture where
  root := `Examples.BN254G1Encoding
lean_exe bn254_fq_products_fixture where
  root := `Examples.BN254FqProducts
lean_exe bn254_pairing_fixture where
  root := `Examples.BN254Pairing
lean_exe bls12_381_fq_products_fixture where
  root := `Examples.BLS12381FqProducts
lean_exe bls12_381_pairing_fixture where
  root := `Examples.BLS12381Pairing
lean_exe bn254_preparation_check where
  root := `Examples.BN254Preparation
lean_exe emulated_goldilocks_fixture where
  root := `Examples.EmulatedGoldilocks
lean_exe wide_artifact_fixture where
  root := `Examples.WideArtifact
lean_exe table_uniqueness_checks where
  root := `Examples.TableUniqueness

/-- Fails if any declaration of the package uses an axiom beyond propext,
Classical.choice and Quot.sound. Run after `lake build aiur/Aiur`:
`lake env Aiur/.lake/build/bin/axiom_sweep Aiur`. -/
lean_exe axiom_sweep where
  root := `Examples.AxiomSweep

/-- Converts `.aiur` module source text to embedded `aiur⟦ … ⟧` Lean syntax,
checking that both lower to the same program (`Tools/AiurEmbed.lean`). -/
lean_exe aiur_embed where
  root := `Tools.AiurEmbed
  supportInterpreter := true
