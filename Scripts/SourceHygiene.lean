import Lean

/-! Check current compiler terminology without a grandfather baseline.
The rules cover retired compiler names and private planning references;
they deliberately leave mathematical names, dependency pins and dates alone.
-/

namespace SourceHygiene

def has (text pattern : String) : Bool := (text.splitOn pattern).length > 1

def retiredNames : List String :=
  ["sourceClasses", "source_classes", "compileExprNoSurgery", "compileEquivalentMutConsts",
   "compileMutConstClass", "Ix.Tc.PrimAddrs", "Ix.Tc.primAddrSet", "Ix.Tc.reservedMarkerName",
   "compileEnvStreamed", "compileEnvWithRust", "compileLeanWithRust", "checkRsCmd", "validateRsCmd",
   "crates/kernel/", "crates/compile/", "check-rs", "ix_compile::", "rs_compile_env",
   "resourcePostStep",
   "Ix.Sharing.Exact.Phase3", "Exact/Phase3.lean", "S4Bench", "ixvm-s4-",
   "Ix.IxVM.Consistency.L0", "Consistency/L0.lean",
   "IxVMRefinement.L1", "IxVMRefinement/L1", "IxVM.Refinement.L1",
   "ClaimsL1L6", "Assembly.L7", "Assembly/L7.lean", "Claim.Phase", "Claim/Phase.lean",
   "LoadedL1", "WalkedL6", "consistent_of_decls_l7", "l7_of_declsStrong",
   "Core.S0.", "Core.S₀",
   "IxVM.Consistency.L0", "IxVM.Consistency.L1", "IxVM.Consistency.L2", "IxVM.Consistency.L3",
   "IxVM.Consistency.L4", "IxVM.Consistency.L5", "IxVM.Consistency.L6", "IxVM.Consistency.L7",
   "c08a-", "c08b-", "c08c-", "c08d-", "c08e-", "g06a-", "g06b-", "g06c-", "g06d-",
   "g08-imax", "d10-forged", "i11b-", "h08-retired", "i05a-", "i05b-"]

def privatePlans : List String := ["IXC-PLAN", "PRIMITIVES-DESIGN"]

def bannedSubstrings : List String :=
  ["ALPHA-COLLAPSE", "LOCALITY", "TRUST-CLOSURE", "AUX-CERT", "AuxGen",
   "SurgAlias", "HANDOFF-", "ix-certified-v3", "coordinator decision",
   "owner decision",
   "task #175", "Task #175", "task #217", "Task #217", "#206-S1",
   "audit follow-up", "divergence audit",
   "audit's S1", "audit's S2", "audit's D3", "audit's D4", "audit's D13", "audit's E2",
   "Stage 5:", "W4c", "Wave B"]

def hasQueueLabel (text : String) : Bool :=
  (text.splitOn "CQ").tail.any fun suffix =>
    match suffix.toList with
    | c :: d :: _ => c.isDigit || (c.isUpper && (d == '.' || d.isDigit))
    | c :: [] => c.isDigit
    | [] => false

def hasRetiredOpen (text : String) : Bool :=
  (text.splitOn "\n").any fun line =>
    let words := line.trimAscii.toString.splitOn " "
    words.head? == some "open" && words.any fun word =>
      let opened := ((word.dropPrefix? "_root_.").map (·.toString)).getD word
      opened == "Ix.Tc" || opened.startsWith "Ix.Tc."

def violationsWith (retired : Bool) (text : String) : List String :=
  (if hasQueueLabel text then ["numbered private work queue"] else []) ++
    (if hasRetiredOpen text then ["open of retired typechecker namespace"] else []) ++
    (privatePlans ++ bannedSubstrings ++ (if retired then retiredNames else [])).filter (has text)

def violations (text : String) : List String := violationsWith true text

/-- Files exempt from `retiredNames` alone, as path components from the repository root:
the history of the retired Rust implementations, which must name their paths. Every
other rule still applies to them. -/
def retiredNamesExempt : List (List String) := [["docs", "retired-rust.md"]]

def exemptFromRetiredNames (path : System.FilePath) : Bool :=
  retiredNamesExempt.contains (path.components.filter (· != "."))

def violationsAt (path : System.FilePath) (text : String) : List String :=
  violationsWith (!exemptFromRetiredNames path) text

/-- The `retiredNames` exemption covers exactly its listed files and only that rule. -/
def exemptionCheck : IO Unit := do
  let retired := "crates/kernel/src/lib.rs, crates/compile/src/compile.rs, ix check-rs"
  for path in ["docs/retired-rust.md", "./docs/retired-rust.md"] do
    unless (violationsAt path retired).isEmpty do
      throw <| IO.userError s!"retired-name exemption missing for {path}"
    for bad in ["-- CQ2.8 exact cache", "IXC-PLAN §12", "owner decision", "open LSpec Ix.Tc"] do
      if (violationsAt path bad).isEmpty then
        throw <| IO.userError s!"retired-name exemption also waived another rule at {path}: {bad}"
  for path in ["docs/kernel.md", "docs/retired-rust.lean", "docs/retired-rust.md.orig",
      "docs/retired-rust2.md", "docs/old/retired-rust.md", "Tests/docs/retired-rust.md",
      "Docs/retired-rust.md", "retired-rust.md", "Ix/retired-rust.md"] do
    if (violationsAt path retired).isEmpty then
      throw <| IO.userError s!"retired-name exemption leaked to {path}"

def selfCheck : IO Unit := do
  exemptionCheck
  for bad in ["-- CQ2.8 exact cache", "-- CQP.3 wrapper", "-- CQX.8 field test",
      "IXC-PLAN §12", "PRIMITIVES-DESIGN", "ALPHA-COLLAPSE.md §8.4",
      "LOCALITY.md", "TRUST-CLOSURE", "AUX-CERT", "AuxGen helper",
      "SurgAlias", "HANDOFF-2026", "ix-certified-v3",
      "coordinator decision, 2026-10-20", "owner decision",
      "Ix.Tc.PrimAddrs.canonical",
      "compileEnvStreamed", "compileEnvWithRust", "checkRsCmd",
      "Mirror crates/kernel/src/inductive.rs", "crates/compile/src/compile.rs", "ix check-rs --anon",
      "ix_compile::decompile", "[rs_compile_env]", "Ix.CompileM.resourcePostStep",
      "sourceClasses members", "compileEquivalentMutConsts sources", "open LSpec Ix.Tc",
      "open LSpec _root_.Ix.Tc", "open _root_.Ix.Tc.PrimAddrs",
      "import Ix.Sharing.Exact.Phase3", "Tests.Ix.IxVM.S4Bench", "ixvm-s4-bench",
      "import Ix.IxVM.Consistency.L0", "import IxVMRefinement.L1.Records",
      "namespace IxVM.Refinement.L1", "IxVMRefinement.Assembly.ClaimsL1L6",
      "IxVMRefinement.Assembly.L7", "IxVMRefinement.Claim.Phase",
      "LoadedL1", "WalkedL6", "consistent_of_decls_l7", "Core.S0.addr", "Core.S₀",
      "IxVM.Consistency.L5", "c08a-dead-let", "g08-imax-distL",
      "task #175 S1", "Task #217", "audit follow-up #206-S1",
      "the divergence audit's S2", "the audit's S1", "Stage 5: cache", "W4c", "Wave B"] do
    if (violations bad).isEmpty then throw <| IO.userError s!"scanner missed control: {bad}"
  for good in ["S3 object storage", "R1 and R2 are relations", "2026-10-28", "CQRS architecture",
      "sourceMembers members", "compileMutConstMembers sources", "fae62ca5", "#guard !allowedData `Ix.Tc",
      "open LSpec _root_.Ix", "open _root_.Ix.CompileM", "crates/ixon/src/shard.rs",
      "ix check-lean --anon", "crates/common/src/prim_addrs.rs",
      "import Ix.Sharing.Exact.EvalUpFast", "Tests.Ix.IxVM.InductiveDeclBench", "ixvm-ind-decl-bench",
      "import Ix.IxVM_A.Consistency.CircuitToSource", "import IxVM_A_Refinement.Ingress.Records",
      "IxVM_A_Refinement.Assembly.LayerSeams", "IxVM_A_Refinement.Assembly.ClaimedModelAssembly",
      "IxVM_A_Refinement.Claim.ClaimSeam", "Core.BaseSeams.addr", "Core.baseSeams",
      "Stage1", "Stage2", "Stage3"] do
    unless (violations good).isEmpty do throw <| IO.userError s!"scanner rejected ordinary text: {good}"

def sourceFile (path : System.FilePath) : Bool :=
  ["lean", "rs", "md"].contains (path.extension.getD "")

def files : IO (Array System.FilePath) := do
  let mut result : Array System.FilePath :=
    #["Ix.lean", "Main.lean", "Tests.lean", "Apps.lean", "README.md", "lakefile.lean",
      "FormalCodegen.lean", "FormalAiurKeys.lean",
      "IxCC/IxCC.lean", "IxCC/IxCCCorrect.lean", "IxCC/IxCCGrounding.lean",
      "IxCC/README.md", "IxCC/lakefile.lean"]
  for root in ["Ix", "IxCK", "IxCC/IxCC", "IxCC/IxCCCorrect", "IxCC/IxCCGrounding",
      "IxCC/docs", "IxCCAiur", "IxSharingVerify", "IxVM_A_Refinement", "Tests",
      "Scripts", "crates", "docs", "Benchmarks", "Apps", "Aiur", "IxVM_A", "MultiStark"] do
    for path in ← System.FilePath.walkDir root (fun p =>
        pure (!([".lake", "target", ".git"].contains (p.fileName.getD "")))) do
      if sourceFile path &&
          path.components.filter (· != ".") != ["Scripts", "SourceHygiene.lean"] then
        result := result.push path
  pure result

def check (paths : Array System.FilePath) : IO UInt32 := do
  let mut failures := 0
  for path in paths do
    let source ← IO.FS.readFile path
    if (violationsAt path source).isEmpty then continue
    for (line, index) in (source.splitOn "\n").zipIdx do
      for problem in violationsAt path line do
        IO.eprintln s!"{path}:{index + 1}: {problem}"
        failures := failures + 1
  if failures == 0 then
    IO.println s!"Source terminology: {paths.size} files checked."
    pure 0
  else
    IO.eprintln s!"Source terminology: {failures} violations."
    pure 1

end SourceHygiene

def main (args : List String) : IO UInt32 := do
  SourceHygiene.selfCheck
  if args == ["--self-test"] then
    IO.println "Source terminology scanner controls passed."
    return 0
  let paths ← if args.isEmpty then SourceHygiene.files else pure (args.toArray.map System.FilePath.mk)
  SourceHygiene.check paths
