import IxCC.Recheck.Produce
import IxCC.Src.Load
import IxCC.Tools.Check
import IxCCTests.Corpus.Manifest
import IxCCTests.Support.Bound

/-! Independent producer refusals and a synthetic consumer rejection.

No Lean declaration with an unsupported axiom enters the positive base.
The negative is one additional serialized Ixon record. Its validation checks
the old records and the binding before testing the consumer refusal.
-/

set_option autoImplicit false
namespace IxCCTests.SyntheticDiagnostic

open IxCC IxCC.Src
open IxCC.Ixon.V3 (Constant Expr decodeAnonymousEnv decodeConstant constantBytes)
open IxCCTests.IxonV3.Builder (store)
open IxCCTests.Support.Bound (bytes)

private abbrev Addr := IxCC.Ixon.Address

private def failTest {α : Type} (s : String) : IO α := throw (IO.userError s)

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do failTest msg

private def named (t : Ix.Kernel.RoleTable) (env : IxCC.Ixon.V3.Env) (r : Ix.Kernel.Role)
    (names : Std.HashMap String Addr) (name : String) : IO Addr := do
  let some addr := names[name]? | failTest s!"missing named reference {name}"
  let pairs := t.bound.filter (fun p => p.1 == r)
  check (pairs.size == 1 && pairs[0]?.map (·.2.hash) == some addr.hash &&
    env.consts.contains addr) s!"{name} is absent or disagrees with the role binding"
  return addr

private def readConstant (env : IxCC.Ixon.V3.Env) (addr : Addr) : IO Constant := do
  let some data := env.consts[addr]? | failTest "missing record"
  check (IxCC.Ixon.Address.b2m16Pure data == addr) "record address mismatch"
  return (← IO.ofExcept (decodeConstant data)).value

private def rootSpec (env : IxCC.Ixon.V3.Env) (name : String) (addr : Addr) : IO String := do
  let spec := name ++ "=" ++ addr.toHex
  let roots ← IO.ofExcept (AutoHints.resolveRoots env [spec])
  check (addr.toHex.length == 128 && roots == #[(addr, some name)]) s!"root resolution error {name}"
  return spec

private def positive (data : ByteArray) (env : IxCC.Ixon.V3.Env) (addr : Addr) : IO String := do
  let spec ← rootSpec env "SrcDiag.rootNear" addr
  match KernelFront.accept env with
  | .error r => failTest s!"positive control declined {r.report}"
  | .ok k => check (k.records.length == env.consts.size) "kernel missed a record"
  match Recheck.ingressAuto data [spec] with
  | .error e => failTest s!"positive ingress failed {e.message}"
  | .ok k => check (k.env.root == env.root) "positive ingress changed root"
  let loaded ← match loadAuto data [spec] {} with
    | .error e => failTest s!"positive source load failed {e.message}"
    | .ok l => pure l
  let some root := loaded.root? | failTest "positive source missing root"
  for input in [0,1,21,41] do
    let .ok (.lit out) := Src.run loaded.program 10000 root [.lit input]
      | failTest s!"non-Nat result for {input}"
    check (out == input + input) s!"wrong value on {input}"
  IO.println s!"PASS clean kernel, ingress, source, values 0, 2, 42, 82 {spec}"
  return spec

/-- Reindex only the positive control's application tree when two references are
added to its sorted address table. Fail on every other expression form. -/
private def reindex (before after : Array Addr) : Expr → Except String Expr
  | .ref i ls => do
    let some a := before[i.toNat]? | throw "source index"
    let some j := after.findIdx? (· == a) | throw "reference lost"
    return .ref j.toUInt64 ls
  | .app f x => do return .app (← reindex before after f) (← reindex before after x)
  | .var 0 => pure (.var 0)
  | _ => throw "unexpected operation"

private def negativeRecord (source : Constant) (nat hAdd inert falseCtor : Addr) : IO Constant := do
  let .defn fn := source.info | failTest "expected positive def"
  let .lam (.ref n #[]) (.app (.app add (.var 0)) (.var 0)) := fn.value
    | failTest "expected positive lambda and addition"
  let ty := Expr.ref n #[]
  let .app (.app (.app (.app (.ref op #[0,0,0]) t) u) v) _ := add
    | failTest "expected applied HAdd instance"
  check (source.sharing.isEmpty && source.univs == #[.zero] && fn.lvls == 0 &&
    fn.kind == .defn && fn.safety == .safe && fn.typ == .all ty ty &&
    source.refs[n.toNat]? == some nat && source.refs[op.toNat]? == some hAdd &&
    ty == t && ty == u && ty == v && !source.refs.contains inert &&
    !source.refs.contains falseCtor) "positive type or operation changed"
  let refs := ((source.refs.push inert).push falseCtor).qsort (fun a b => a.cmpBytes b == .lt)
  let some i := refs.findIdx? (· == inert) | failTest "unbound inert role"
  let some j := refs.findIdx? (· == falseCtor) | failTest "unbound false"
  let ty' ← IO.ofExcept (reindex source.refs refs ty)
  let add' ← IO.ofExcept (reindex source.refs refs add)
  -- The inert declaration takes a type in Sort u and then a Bool. Nat lives
  -- in Sort 1, the second entry of the new universe table.
  let rhs := Expr.app (.app (.ref i.toUInt64 #[1]) ty') (.ref j.toUInt64 #[])
  let value := Expr.lam ty' (.app (.app add' (.var 0)) rhs)
  let updated := {fn with typ := .all ty' ty', value := value}
  let out := {source with info := .defn updated, refs := refs, univs := #[.zero, .succ .zero]}
  check (out.binders == source.binders && out.bindersComplete) "binder data changed"
  return out

private def declined (data : ByteArray) (env : IxCC.Ixon.V3.Env) (negSpec posSpec : String) (entry : Addr) : IO String := do
  let .error r := KernelFront.accept env | failTest "kernel accepted the synthetic use"
  let line := "kernel front end, kernel (declined): kernel at 73: not implemented yet: " ++
    s!"use of the sorryAx axiom in value of #{entry.toHex.take 12}"
  check (r.stage == .kernel && r.outcome == some .declined && r.policy == some .sorryAx &&
    r.limit.isNone && r.render == line) r.render
  let expected := r.render ++ "\n" ++ KernelFront.PolicyDecline.sorryAx.explain
  for spec in [negSpec, posSpec] do
    let .error e := Recheck.ingressAuto data [spec] | failTest s!"ingress accepted {spec}"
    check (e.stage == .ingress && e.code == "kernel" && e.message == expected) e.message
    let .error d := loadAuto data [spec] {} | failTest s!"source loader accepted {spec}"
    check (d.code == "kernel" && d.message == expected) d.message
    IO.println s!"PASS kernel policy, ingress and source {spec}"
  IO.println expected
  return expected

private def malformed (data : ByteArray) (spec label marker : String) : IO Unit := do
  let .error m := decodeAnonymousEnv data | failTest s!"decoded {label}"
  check (m.contains marker) s!"{label} wrong decoder error {m}"
  let .error e := Recheck.ingressAuto data [spec] | failTest s!"ingress accepted {label}"
  check (e.stage == .ingress && e.code == "decode" && e.message == m) e.message
  let .error d := loadAuto data [spec] {} | failTest s!"source loader accepted {label}"
  check (d.code == "decode" && d.message == m) d.message
  IO.println s!"PASS {label} refused before kernel {m}"

private def refusalLine : String :=
  "uncaught exception: live cert check: checkSourceCollapsedBundledAt failed: kernel at 131: " ++
  "not implemented yet: use of the sorryAx axiom in value of SrcDiag.rootSorry"

/-- Neither strict producer invocation may return bytes for the invalid source. -/
def checkProducer (ix : String) (directory : System.FilePath) : IO Unit := do
  IO.FS.withTempDir fun tmp => do
    for (mode, flags) in [("anonymous", #["--anon"]), ("named", #[])] do
      let target := tmp / s!"{mode}.ixe"
      check (!(← target.pathExists)) "producer output path already exists"
      let result ← IO.Process.output {
        cmd := ix
        args := #["compile", "--no-build", "--consts", "SrcDiag.rootSorry"] ++ flags ++
          #["--out", target.toString, "--no-equations", (directory / "Diag.lean").toString] }
      check (result.exitCode == 1 && result.stderr.trimAscii.toString == refusalLine &&
          !(← target.pathExists)) s!"{mode} producer exit {result.exitCode} or diagnostic changed\n{result.stderr}"
      IO.println s!"PASS {mode} producer exit 1, no file\n{refusalLine}"

/-- The rejection fixture is data for the consumer tests only. -/
structure Control where
  content : ByteArray
  root : String
  evidence : Lean.Json

private def fromCleanTwin (directory anonPath namedPath : System.FilePath)
    (addrHex : String) : IO Control := do
  let data ← IO.FS.readBinFile anonPath
  let env ← IO.ofExcept (decodeAnonymousEnv data)
  let namedEnv ← IO.ofExcept (decodeAnonymousEnv (← IO.FS.readBinFile namedPath))
  let some binding := env.binding | failTest "strict base lacks binding"
  let some table := Ix.Kernel.RoleTable.ofBytes binding.bytes | failTest "invalid binding"
  check (data[0]? == some 0xe5 && env.bindingAddress == namedEnv.bindingAddress &&
    env.root == namedEnv.root && env.main == namedEnv.main &&
    env.assumptions == namedEnv.assumptions && env.hints == namedEnv.hints &&
    env.consts.toArray == namedEnv.consts.toArray && env.blobs.toArray == namedEnv.blobs.toArray &&
    (← IO.ofExcept (AutoHints.extractNamedMap env)).isEmpty) "positive twin mismatch"
  let some rewritten := bytes env | failTest "could not rewrite base"
  check (rewritten == data) "test writer did not reproduce strict base bytes"
  let names ← IO.ofExcept (AutoHints.extractNamedMap namedEnv)
  let some near := names["SrcDiag.rootNear"]? | failTest "missing positive root"
  check (near.toHex == addrHex) "ix env addr mismatch"
  let posSpec ← positive data env near
  let nat ← named table env .nat names "Nat"
  let falseCtor ← named table env .boolFalse names "Bool.false"
  let inert ← named table env .sorryAx names "sorryAx"
  let some hAdd := names["HAdd.hAdd"]? | failTest "missing positive HAdd"
  let source ← readConstant env near
  let candidate ← negativeRecord source nat hAdd inert falseCtor
  let (withRecord, entry) := store env candidate
  check (!env.consts.contains entry && entry != near) "added record already present"
  let some testData := bytes withRecord | failTest "test writer lost binding"
  let testEnv ← IO.ofExcept (decodeAnonymousEnv testData)
  check (testEnv.root != env.root && testEnv.bindingAddress == env.bindingAddress &&
    testEnv.binding.map (·.bytes) == some binding.bytes &&
    testEnv.main == env.main && testEnv.assumptions == env.assumptions &&
    testEnv.hints == env.hints && testEnv.metadata == env.metadata &&
    testEnv.blobs.toArray == env.blobs.toArray && testEnv.consts.size == env.consts.size + 1 &&
    env.consts.toList.all (fun (a,raw) => testEnv.consts[a]? == some raw) &&
    testEnv.consts[entry]? == some (constantBytes candidate) &&
    (← readConstant testEnv entry) == candidate) "unexpected changes to strict base"
  let spec ← rootSpec testEnv "SrcDiag.rootSorry" entry
  check ((← rootSpec testEnv "SrcDiag.rootNear" near) == posSpec) "neighbor disappeared"
  let .error missing := Recheck.ingressAuto data [spec] | failTest "missing root resolved"
  check (missing.stage == .cli && missing.code == "cli.root") missing.message
  IO.println s!"BASE {env.root.toHex} {env.consts.size} {data.size}"
  IO.println s!"BINDING {binding.address.toHex}"
  IO.println s!"TEST {testEnv.root.toHex} {testEnv.consts.size} {testData.size}"
  IO.println s!"ROOT {spec}"
  let report ← declined testData testEnv spec posSpec entry
  malformed (testData.extract 0 64) spec "truncated root" "EOF"
  malformed (testData.set! 65 2) spec "invalid optional address" "invalid optional address"
  malformed (testData.set! 1 (testData[1]! ^^^ 1)) spec "changed environment root" "constant root mismatch"
  let staged := anonPath.parent.getD "." / "synthetic-refusal-only.ixe"
  IO.FS.writeBinFile staged testData
  let evidence := Lean.Json.mkObj [
    ("format", .str "ixcc/test-only-synthetic-refusal/1"),
    ("purpose", .str "synthetic negative only"),
    ("test_only", .bool true), ("producer_output", .bool false),
    ("strict_source", .str "Diag.lean"),
    ("strict_source_sha256", .str (← IxCC.Tools.Check.sha256 (directory / "Diag.lean"))),
    ("strict_root", .str "SrcDiag.rootSorry"),
    ("strict_exit", Lean.toJson 1), ("strict_diagnostic", .str refusalLine),
    ("strict_modes", Lean.toJson ["anonymous", "named"]),
    ("strict_outputs", .arr #[]),
    ("positive_source", .str "Near.lean"),
    ("positive_source_sha256", .str (← IxCC.Tools.Check.sha256 (directory / "Near.lean"))),
    ("positive_root", .str posSpec), ("positive_environment", .str env.root.toHex),
    ("positive_sha256", .str (← IxCC.Tools.Check.sha256 anonPath)),
    ("positive_records", Lean.toJson env.consts.size),
    ("binding", .str binding.address.toHex),
    ("file", .str "sorry.ixe"), ("sha256", .str (← IxCC.Tools.Check.sha256 staged)),
    ("entry", .str spec), ("environment", .str testEnv.root.toHex),
    ("records", Lean.toJson testEnv.consts.size), ("bytes", Lean.toJson testData.size),
    ("expected_stage", .str "ingress"), ("expected_code", .str "kernel"),
    ("expected_diagnostic", .str report)]
  return ⟨testData, entry.toHex, evidence⟩

/-- Compile an independent clean input. Only the existing Ixon test writer
adds the single use of the inert role. The producer never accepts that use. -/
def makeControl (ix : String) (directory : System.FilePath) : IO Control := do
  IO.FS.withTempDir fun tmp => do
    let anon := tmp / "near.anon.ixe"
    let namedPath := tmp / "near.named.ixe"
    for (path, flags) in [(anon, #["--anon"]), (namedPath, #[])] do
      let _ ← IxCC.Tools.Check.run ix (#["compile", "--no-build", "--consts", "SrcDiag.rootNear"] ++
        flags ++ #["--out", path.toString, "--no-equations", (directory / "Near.lean").toString])
    let output ← IxCC.Tools.Check.run ix
      (IxCCTests.Corpus.addrArgs "SrcDiag.rootNear" namedPath.toString)
    let some hex := IxCCTests.Corpus.parseAddrOutput output
      | failTest "cannot resolve the strict positive root"
    fromCleanTwin directory anon namedPath hex

def writeControl (directory : System.FilePath) (control : Control) : IO Unit := do
  IO.FS.writeBinFile (directory / "sorry.ixe") control.content
  IO.FS.writeFile (directory / "sorry.test-only.json") (control.evidence.pretty ++ "\n")
  IO.println s!"synthetic negative only: {directory / "sorry.ixe"}"
  IO.println s!"  ({repr "SrcDiag.rootSorry"}, {repr control.root})"

end IxCCTests.SyntheticDiagnostic
