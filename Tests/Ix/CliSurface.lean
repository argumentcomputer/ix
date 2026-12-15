/-
  Golden `--help` and claim-string regression checks (`cli-surface`):
  pins the public CLI help output of `ix`, `ixck`, `ix legacy`, `ix dev`,
  `ix margin`, `ix claim`, `ix compress`, `ix compress setup`, `ix verify`,
  `ix bench run`, and the honest `ClaimPolicy.statement` claim strings across
  direct, aggregate, and compressed routes.
-/
module
public import Ix.Cli.ClaimPolicy
public import Ix.Cli.AiurCompression
public import IxCK.Kernel.Ixon.Prelude

public section

namespace Tests.Ix.CliSurface

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"cli-surface: {msg}")

private def has (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def normalizeWs (s : String) : String :=
  let flat := (((s.replace "\r" " ").replace "\n" " ").replace "\t" " ")
  " ".intercalate ((flat.splitOn " ").filter (!·.isEmpty))

private def checkHelp (exe : System.FilePath) (args : Array String)
    (mustHave : List String) (mustLack : List String := []) : IO Unit := do
  let out ← IO.Process.output { cmd := exe.toString, args }
  ensure (out.exitCode == 0)
    s!"`{exe} {" ".intercalate args.toList}` exited {out.exitCode}:\n{out.stdout}\n{out.stderr}"
  let norm := normalizeWs out.stdout
  for needle in mustHave do
    ensure (has norm needle)
      s!"`{exe} {" ".intercalate args.toList}` missing expected text '{needle}':\n{out.stdout}"
  for forbidden in mustLack do
    ensure (!has norm forbidden)
      s!"`{exe} {" ".intercalate args.toList}` unexpectedly contained '{forbidden}':\n{out.stdout}"

public def run : IO UInt32 := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let ixck ← IO.FS.realPath ".lake/build/bin/ixck"

  -- 1. Top-level `ix --help`
  checkHelp ix #["--help"]
    ["elab", "margin", "legacy", "dev", "compress", "verify", "claim", "tree", "prove", "aggregate",
     "DEPRECATED"]

  -- 1b. `ix elab --help`
  checkHelp ix #["elab", "--help"]
    ["ElabClaim", "--kind", "--lite", "--verify-claim"]

  -- 2. Standalone `ixck --help`
  checkHelp ixck #["--help"]
    ["ixck", "check", "verify-host"]

  -- 3. `ix legacy --help` & `ix legacy setup --help`
  checkHelp ix #["legacy", "--help"]
    ["not supported in production", "docs/legacy-pairing.md",
     "setup", "aiur-key", "aiur-check", "aiur-chain-key", "run-stages", "compress", "verify"]
  checkHelp ix #["legacy", "setup", "--help"]
    ["not supported in production", "~113b classical (limited by Cheon on Filecoin setup)"]
    ["~126"]

  -- 4. `ix dev --help`
  checkHelp ix #["dev", "--help"]
    ["bench", "codegen", "validate-lean", "diff", "decompile", "compile-lean", "compile-export"]

  -- 5. `ix margin --help`
  checkHelp ix #["margin", "--help"]
    ["export", "prove", "verify", "257 B", "262-byte"]

  -- 6. `ix claim --help` & `ix claim reveal --help`
  checkHelp ix #["claim", "--help"]
    ["check", "check-env", "contains", "reveal", "eval", "catalog", "binding"]
  checkHelp ix #["claim", "reveal", "--help"]
    ["RevealConstantInfo", "--info", "--binders"]

  -- 7. `ix compress --help` & `ix compress setup --help`
  checkHelp ix #["compress", "--help"]
    ["--stark", "--stark-zk", "--ixvm-a", "legacy demonstrations, not supported in production"]
    ["~361-405 KiB"]
  checkHelp ix #["compress", "setup", "--help"]
    ["not supported in production", "~113b classical (limited by Cheon on Filecoin setup)"]
    ["~126"]

  -- 8. `ix verify --help`, `ix prove --help`, `ix check --help`, `ix aggregate --help`
  checkHelp ix #["verify", "--help"]
    ["--allow-legacy", "--allow-custom-binding", "--binding-proof", "IX_TABLE_ADMISSION_CACHE=1",
     "--ixvm-a"]
    ["table the kernel's executable admission admits"]
  checkHelp ix #["prove", "--help"] ["--ixvm-a", "--ixvm-compiled"]
  checkHelp ix #["check", "--help"] ["--ixvm-a", "--ixvm-compiled"]
  checkHelp ix #["aggregate", "--help"] ["--ixvm-a", "--ixvm-compiled"]

  -- 9. `ix bench run --help`
  checkHelp ix #["bench", "run", "--help"]
    ["stark (default", "stark-zk", "kzg and plonk are refused", "--ixvm-a"]

  -- 10. Golden `ClaimPolicy.statement` claim strings across direct, aggregate, and compressed
  --     routes for both IxVM-A and default compiled IxVM-C
  let ctx ← IO.ofExcept Ix.ClaimContext.ofDefaultTable
  let root := Address.blake3 "cli-surface-root".toUTF8
  let claim := Ix.Claim.checkEnv ctx root none

  let directStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim (route := .direct))
  for needle in ["kind: check-env", "IxVM.Refinement.Endpoint.circuitComposed",
      "not Lean's kernel", "equality reflection"] do
    ensure (has directStmt needle)
      s!"direct claim statement missing '{needle}':\n{directStmt}"

  let compDirectStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim (route := .compiledDirect true))
  -- Standalone `ix verify` does not replay the offline linked-program and translation
  -- checks, so the compiled direct line names no theorem and cites the related
  -- single-run result instead (`ClaimPolicy.theoremLine`, `compiledTypingScope`).
  for needle in ["kind: check-env",
      "theorem: none; standalone ix verify does not replay the offline linked program",
      "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked",
      "~124b classical byte-ROM"] do
    ensure (has compDirectStmt needle)
      s!"compiled direct claim statement missing '{needle}':\n{compDirectStmt}"

  let aggrStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim (route := .aggregate))
  for needle in ["Ix.Cert.Aggr.aggregated_root_checkEnv_sound",
      "WellFounded Dep", "ChildKnowledgeAfter", "distinct validators 14/15"] do
    ensure (has aggrStmt needle)
      s!"aggregate claim statement missing '{needle}':\n{aggrStmt}"
  ensure (!has aggrStmt "none states an aggregation root")
    s!"aggregate claim statement still carries stale wording:\n{aggrStmt}"

  let compAggrStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim (route := .compiledAggregated))
  for needle in ["Refine.EndToEnd.CompiledIxVMAggrE2E", "Ix.Cert.Aggr.MultiStarkAggrPcd",
      "WellFounded Dep", "ChildKnowledgeAfter"] do
    ensure (has compAggrStmt needle)
      s!"compiled aggregate claim statement missing '{needle}':\n{compAggrStmt}"

  let compStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim (route := .compressed))
  for needle in ["Ix.Cert.Aggr.aggregated_root_checkEnv_sound",
      "WellFounded Dep", "ChildKnowledgeAfter", "outer STARK or legacy pairing layer"] do
    ensure (has compStmt needle)
      s!"compressed claim statement missing '{needle}':\n{compStmt}"
  ensure (!has compStmt "none states an aggregation root")
    s!"compressed claim statement still carries stale wording:\n{compStmt}"

  let compOuterStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim
    (route := .compiledCompressed (uncertified := false) (zk := false)))
  for needle in ["compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip", "outerVerify_sound",
      "Ix.Cert.Aggr.MultiStarkAggrPcd"] do
    ensure (has compOuterStmt needle)
      s!"compiled compact compressed claim statement missing '{needle}':\n{compOuterStmt}"

  let compOuterZkStmt ← IO.ofExcept (Ix.Cli.ClaimPolicy.statement claim
    (route := .compiledCompressed (uncertified := false) (zk := true)))
  for needle in ["compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip",
      "outerVerify_zk_sound_bits_123_7", "Ix.Cert.Aggr.MultiStarkAggrPcd"] do
    ensure (has compOuterZkStmt needle)
      s!"compiled zk compressed claim statement missing '{needle}':\n{compOuterZkStmt}"

  IO.println "cli-surface: golden --help and claim-string checks passed"
  return 0

end Tests.Ix.CliSurface

end
