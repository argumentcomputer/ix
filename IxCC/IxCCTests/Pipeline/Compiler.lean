import IxCCTests.Pipeline.Support
import IxCCTests.Rt.Differential
import IxCCTests.Rt.Cases
import IxCCTests.Lam.Differential
import IxCC.CompileClaim
import IxCCTests.Recheck.Hostile
import IxCCTests.Src.AutoHints

/-! The compiler: the `ixcc` command line on the fixtures,
`produce` + `Recheck.run` against the stage suites' pipelines, the
certificate's serialisation, and the declines.

* **The command line** (`IxCC.Cli.main`, in process, or the built
  binary with `--bin`): each bench-k1 closure is compiled to an object with
  its certificate and signatures; `check-cert` accepts the certificate, and
  `compile --cert` with it writes the identical object (the recheck needs
  nothing from `produce`). `k1.ixe` is compiled with its five roots into
  one object exporting `cx_K1_fib` … `cx_K1_gcd`. With `--native`, every
  object runs as a test executable for each root at the manifest's test and
  bench sizes against `expected.txt` and `bench_expected`, its result read
  back at the type and signature the compiler printed.
* **The same object**: `produce` then `run` makes byte for byte the object
  the stage suites' pipeline makes today (`Src.load`, `Lam.erase`,
  `Anf.Pipeline.produce`, `Cfg.ofAnf`, `Rt.lower`, `Select.run`,
  `Alloc.run`, `Backend.emit`; `IxCCTests.Rt.Machine.compile`).
* **Round trips**: the certificate file reads back to a certificate whose
  file is the same bytes, and `run` on it makes the same object.
* **Failing closed** (`failClosed`): the uncertified modes, outputs all or nothing, the exit
  statuses, `--embed-cert`'s executable verifier and `verify-exe`'s `--expect-*`.
* **Declines**: the fallback route (a sidecar without equations), declined
  at `fir` with `fir.closures` before the closures step, compiles; a root
  with six parameters with
  `rt.params` (without the check, stacking would reject its wrapper); an
  unknown root name (`cli.root`), malformed certificate files (`cert.parse`) and
  another program's certificate (rejected by the table check). -/

namespace IxCCTests.Pipeline.Compiler

open IxCC IxCC.Recheck IxCCTests.Src IxCCTests.Rt
open System

structure Tools where
  native : Option Rt.Native.Tools := none
  /-- The `ixcc` binary to spawn; in process when `none`. -/
  bin : Option FilePath := none
  work : FilePath

/-- Run the command line: in process, or the binary. -/
def cli (t : Tools) (args : List String) : IO UInt32 := do
  match t.bin with
  | none => IxCC.Cli.main args
  | some b =>
    let out ← IO.Process.output { cmd := b.toString, args := args.toArray }
    unless out.stderr.isEmpty do IO.eprint out.stderr
    pure out.exitCode

/-- A signatures file's roots: name, symbol, parameters, type and sig. -/
def readSignatures (f : FilePath) : IO (List (String × String × Nat × Option String × Option String)) := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f))
  let roots ← IO.ofExcept (j.getObjValAs? (Array Lean.Json) "roots")
  roots.toList.mapM fun r => IO.ofExcept do
    let name ← r.getObjValAs? String "name"
    let symbol ← r.getObjValAs? String "symbol"
    let params ← r.getObjValAs? Nat "params"
    let ty := (r.getObjValAs? String "type").toOption
    let sig := (r.getObjValAs? String "sig").toOption
    pure (name, symbol, params, ty, sig)

/-- Native runs of one root at the test and bench sizes, through the
driver's decoder with the printed signature. -/
def runSizes (a : Assert) (nt : Rt.Native.Tools) (label bench : String) (object : ByteArray) (symbol : String)
    (ty sig : Option String) : IO String := do
  let (testArgs, testWant) ← IxCCTests.Src.Bench.testCase bench
  let (benchArgs, benchWant) ← IxCCTests.Rt.Levels.benchCase bench
  let exe ← link nt label object symbol
  let tyArgs := match ty, sig with
    | some t, some s => some (t, s)
    | _, _ => none
  let nat : Option (IxCC.Rt.Sig × IxCC.Rt.FoTy) :=
    tyArgs.bind fun (t, s) => if t == "n" && s == "" then some ({}, .nat) else none
  let o : Rt.Native.Options := { stack := 1 <<< 28, time := true, ty := nat }
  expect a o.ty.isSome s!"{label}: the signature {ty} {sig} is not Nat's"
  let lines ← Rt.Native.run exe o [testArgs, benchArgs]
  let mut ns := []
  for ((xs, want), l) in [(testArgs, testWant), (benchArgs, benchWant)].zip lines do
    expect a (l.status == 0 && l.ok) s!"{label} {xs}: status {l.status}, registers restored {l.ok}"
    expect a (l.obs == some (toString want)) s!"{label} {xs}: the driver reads back {l.obs}, expected {want}"
    ns := ns ++ [l.ns.getD 0]
  pure s!"test {testArgs} = {testWant} in {ns[0]!} ns, bench {benchArgs} = {benchWant} in {ns[1]!} ns"

/-- The command line on one closure: compile, check the certificate,
recompile from it, and (natively) run each root. -/
def closure (a : Assert) (t : Tools) (label : String) (ixe : FilePath)
    (roots : List (String × String)) (extraFlags : List String := []) : IO (Array String) := do
  let obj := t.work / s!"{label}.o"
  let cert := t.work / s!"{label}.cert"
  let sigs := t.work / s!"{label}.sig.json"
  let rootArgs ← rootArgsFor ixe (roots.map (·.1))
  let common := [ixe.toString] ++ rootArgs
  let first := common ++ extraFlags
  let (code, ms) ← timed (cli t (["compile"] ++ first ++ ["-o", obj.toString, "--emit-cert", cert.toString,
    "--signatures", sigs.toString]))
  expectEq a code 0 s!"{label}: compile exit code"
  let object ← IO.FS.readBinFile obj
  -- the certificate alone reproduces the object
  let code ← cli t (["check-cert"] ++ common ++ ["--cert", cert.toString])
  expectEq a code 0 s!"{label}: check-cert exit code"
  let obj2 := t.work / s!"{label}.from-cert.o"
  let code ← cli t (["compile"] ++ first ++ ["--cert", cert.toString, "-o", obj2.toString])
  expectEq a code 0 s!"{label}: compile --cert exit code"
  expect a ((← IO.FS.readBinFile obj2) == object) s!"{label}: compile --cert wrote a different object"
  let signatures ← readSignatures sigs
  expectEq a signatures.length roots.length s!"{label}: signatures"
  let mut out := #[s!"{label}: compiled in {ms} ms, \
    object {object.size} bytes, certificate {(← IO.FS.readBinFile cert).size} bytes; \
    check-cert and compile --cert agree"]
  for ((name, bench), (name', symbol, params, ty, sig)) in roots.zip signatures do
    expectEq a name' name s!"{label}: root order"
    expectEq a params (IxCCTests.Rt.Levels.modelArgs bench).head!.length s!"{label} {name}: parameters"
    if let some nt := t.native then
      let line ← runSizes a nt s!"{label}_{name.replace "." "_"}" bench object symbol ty sig
      out := out.push s!"  {name} ({symbol}): {line}"
  return out

/-- Exercise `compile`, `check-cert`, and `compile --cert` on a `NatLib`-free closure through the
unified counted-cells CLI (and optionally execute the Mode `0x03` executable natively). -/
def cellsClosure (a : Assert) (t : Tools) (label : String) (ixe : FilePath)
    (extraFlags : List String := []) (nativeCase : Option (List String × String) := none) :
    IO (Array String) := do
  let obj := t.work / s!"{label}.o"
  let cert := t.work / s!"{label}.cert"
  let (code, ms) ← timed (cli t (["compile", ixe.toString] ++ extraFlags ++
    ["-o", obj.toString, "--emit-cert", cert.toString]))
  expectEq a code 0 s!"{label}: compile exit code"
  let object ← IO.FS.readBinFile obj
  let certBytes ← IO.FS.readBinFile cert
  let expectedRoute := if extraFlags.contains "--no-opt" then Recheck.Codec.CellsRoute.cells else .cellsOpt
  expect a (Recheck.Codec.cellsRouteOf? certBytes == some expectedRoute)
    s!"{label}: expected {expectedRoute.render} certificate route"
  let code ← cli t ["check-cert", ixe.toString, "--cert", cert.toString]
  expectEq a code 0 s!"{label}: check-cert exit code"
  let obj2 := t.work / s!"{label}.from-cert.o"
  let code ← cli t ["compile", ixe.toString, "--cert", cert.toString, "-o", obj2.toString]
  expectEq a code 0 s!"{label}: compile --cert exit code"
  expect a ((← IO.FS.readBinFile obj2) == object) s!"{label}: compile --cert wrote a different object"
  let mut out := #[s!"{label}: compiled in {ms} ms, \
    object {object.size} bytes, certificate {certBytes.size} bytes ({expectedRoute.render}); \
    check-cert and compile --cert agree"]
  if let (some _, some (args, want)) := (t.native, nativeCase) then
    let exe := t.work / s!"{label}.exe"
    let code ← cli t (["compile", ixe.toString] ++ extraFlags ++ ["--exe", exe.toString, "--embed-cert"])
    expectEq a code 0 s!"{label}: compile --exe --embed-cert exit code"
    let r ← IO.Process.output { cmd := exe.toString, args := args.toArray }
    expectEq a r.exitCode 0 s!"{label} {args}: native exe exit code ({r.stderr})"
    expectEq a r.stdout (want ++ "\n") s!"{label} {args}: native exe output"
    out := out.push s!"  native Mode 0x03 {args} = {want}"
  return out

/-- Run the CLI capturing stdout/stderr and exit code (in process or via binary). -/
private def cliCapture (t : Tools) (args : List String) : IO (UInt32 × String) := do
  match t.bin with
  | none =>
    let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main args)
    pure (code, out)
  | some b =>
    let r ← IO.Process.output { cmd := b.toString, args := args.toArray }
    pure (r.exitCode, r.stdout ++ r.stderr)

/-- Exercise `--rc auto` and `--rc on` (and confirm `--rc off` exits 2) on `IN3P.ixe` through the
unified counted-cells CLI, verifying `cellsOpt` route certs, `check-cert`, and `compile --cert`. -/
def rcCommandLine (a : Assert) (t : Tools) : IO (Array String) := do
  let in3Ixe := "fixtures/annotations/IN3P.ixe"
  let defObj := t.work / "in3p.o"
  let autoObj := t.work / "in3p.rc-auto.o"
  let autoCert := t.work / "in3p.rc-auto.cert"
  let code ← cli t ["compile", in3Ixe, "--rc", "auto",
    "-o", autoObj.toString, "--emit-cert", autoCert.toString]
  expectEq a code 0 "IN3P --rc auto: compile exit code"
  expect a ((← IO.FS.readBinFile autoObj) == (← IO.FS.readBinFile defObj))
    "IN3P --rc auto: object differs from default compile"
  let autoCertBytes ← IO.FS.readBinFile autoCert
  expect a (Recheck.Codec.cellsRouteOf? autoCertBytes == some .cellsOpt)
    "IN3P --rc auto: should emit a cells-opt route certificate"
  let onObj := t.work / "in3p.rc-on.o"
  let onCert := t.work / "in3p.rc-on.cert"
  let code ← cli t ["compile", in3Ixe, "--rc", "on",
    "-o", onObj.toString, "--emit-cert", onCert.toString]
  expectEq a code 0 "IN3P --rc on: compile exit code"
  expect a ((← IO.FS.readBinFile onObj) == (← IO.FS.readBinFile autoObj))
    "IN3P --rc on: object differs from --rc auto"
  let onCertBytes ← IO.FS.readBinFile onCert
  expect a (Recheck.Codec.cellsRouteOf? onCertBytes == some .cellsOpt)
    "IN3P --rc on: should emit a cells-opt route certificate"
  let code ← cli t ["check-cert", in3Ixe, "--cert", onCert.toString]
  expectEq a code 0 "IN3P --rc on: check-cert exit code"
  let fromCertObj := t.work / "in3p.from-rc-cert.o"
  let code ← cli t ["compile", in3Ixe, "--cert", onCert.toString, "-o", fromCertObj.toString]
  expectEq a code 0 "IN3P --rc on: compile --cert exit code"
  expect a ((← IO.FS.readBinFile fromCertObj) == (← IO.FS.readBinFile onObj))
    "IN3P --rc on: compile --cert wrote a different object"
  let (offCode, offMsg) ← cliCapture t ["compile", in3Ixe, "--rc", "off",
    "-o", (t.work / "in3p.rc-off.o").toString]
  expectEq a offCode 2 "IN3P --rc off: exit code"
  expect a ((offMsg.splitOn "--rc off has been removed").length > 1)
    s!"IN3P --rc off: unexpected message: {offMsg}"
  return #["--rc auto/on: IN3P emits cells-opt route certs, check-cert and compile --cert agree; --rc off exits 2"]

/-- Read the `(address, name?)` root pairs recorded for a fixture `.ixe` (from `corpus.json`
or `anonFixtureRoots`). -/
private def fixtureRootAddrs (ixe : FilePath) : IO (Array (IxCC.Ixon.Address × Option String)) := do
  let specs ← rootSpecsFor ixe []
  specs.toArray.mapM fun s => do
    match Src.AutoHints.parseRootSpec s with
    | .ok (.byAddr a n?) => pure (a, n?)
    | _ => throw (IO.userError s!"{ixe}: expected NAME=HEX root spec, got {s}")

/-- `needle` occurs in `hay`. -/
private def hasBytes (hay needle : ByteArray) : Bool := Id.run do
  if needle.size == 0 then return true
  if hay.size < needle.size then return false
  for i in [0:hay.size - needle.size + 1] do
    if (hay.extract i (i + needle.size)) == needle then return true
  return false

/-- End-to-end auto-hints CLI parity & edge-case tests on `NatLib`-free closures (`IN3P`, `IN3`,
`UB3`) through the unified counted-cells CLI: bare `<64-hex>`, named `.ixe` (`--root entry` and
default root), `--no-opt` vs `--opt`, `--rc on/auto`, `--exe --embed-cert` + `verify-exe`, and
negative exit-2 cases. -/
def autoHintsCommandLine (a : Assert) (t : Tools) : IO (Array String) := do
  let in3pPath : FilePath := "fixtures/annotations/IN3P.ixe"
  let in3pIxe := in3pPath.toString
  let in3pInp ← ingressFile in3pPath []
  let some (in3pAddr, _) := in3pInp.program.roots.head?
    | throw (IO.userError "IN3P: missing recorded root")
  let refObj ← IO.FS.readBinFile (t.work / "in3p.o")
  -- 1. Bare 64-hex address exports cx_root0; explicit NAME=HEX matches primary in3p.o byte-identically
  let bareObj := t.work / "in3p.bare.o"
  let bareCert := t.work / "in3p.bare.cert"
  let (code, bareOut) ← cliCapture t ["compile", in3pIxe,
    "--root", toString in3pAddr, "-o", bareObj.toString, "--emit-cert", bareCert.toString]
  expectEq a code 0 s!"IN3P bare-hex auto-hints: compile exit code ({bareOut})"
  expect a (hasBytes (← IO.FS.readBinFile bareObj) "cx_root0".toUTF8)
    "IN3P bare-hex: expected cx_root0 symbol in object"
  let (cc, ccOut) ← cliCapture t ["check-cert", in3pIxe,
    "--root", toString in3pAddr, "--cert", bareCert.toString]
  expectEq a cc 0 s!"IN3P bare-hex auto-hints: check-cert exit code ({ccOut})"
  let explicitObj := t.work / "in3p.explicit.o"
  let (code, expOut) ← cliCapture t ["compile", in3pIxe,
    "--root", s!"entry={in3pAddr}", "-o", explicitObj.toString]
  expectEq a code 0 s!"IN3P NAME=HEX auto-hints: compile exit code ({expOut})"
  expect a ((← IO.FS.readBinFile explicitObj) == refObj)
    "IN3P NAME=HEX: object differs from primary in3p.o"
  -- 2. Named .ixe: bare --root entry AND omitted --root default to entry, byte-identical to in3p.o
  let in3pBytes ← IO.FS.readBinFile in3pPath
  let namedBytes ← IO.ofExcept (IxCCTests.Src.AutoHints.withNamedMetadata in3pBytes [("entry", in3pAddr)])
  let namedIxe := t.work / "in3p-named.ixe"
  IO.FS.writeBinFile namedIxe namedBytes
  let namedObj1 := t.work / "in3p-named-explicit.o"
  let namedObj2 := t.work / "in3p-named-default.o"
  let (c1, o1) ← cliCapture t ["compile", namedIxe.toString, "--root", "entry", "-o", namedObj1.toString]
  expectEq a c1 0 s!"named IN3P --root entry: exit code ({o1})"
  expect a ((← IO.FS.readBinFile namedObj1) == refObj)
    "named IN3P --root entry: object differs from primary in3p.o"
  let (c2, o2) ← cliCapture t ["compile", namedIxe.toString, "-o", namedObj2.toString]
  expectEq a c2 0 s!"named IN3P default root: exit code ({o2})"
  expect a ((← IO.FS.readBinFile namedObj2) == refObj)
    "named IN3P default root: object differs from primary in3p.o"
  -- 3. --no-opt via explicit NAME=HEX matches in3p-noopt.o
  let noOptObj := t.work / "in3p.named-noopt.o"
  let (cNoOpt, oNoOpt) ← cliCapture t ["compile", in3pIxe,
    "--root", s!"entry={in3pAddr}", "--no-opt", "-o", noOptObj.toString]
  expectEq a cNoOpt 0 s!"IN3P --no-opt NAME=HEX: exit code ({oNoOpt})"
  expect a ((← IO.FS.readBinFile noOptObj) == (← IO.FS.readBinFile (t.work / "in3p-noopt.o")))
    "IN3P --no-opt NAME=HEX: object differs from in3p-noopt.o"
  -- 4. Mode 0x03 --exe --embed-cert + verify-exe (pinned grounded + unpinned fail-closed)
  let in3pEnvRoot := (← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv in3pBytes)).root
  let in3pExe := t.work / "in3p.auto.exe"
  let (cExe, oExe) ← cliCapture t ["compile", in3pIxe,
    "--root", s!"entry={in3pAddr}", "--exe", in3pExe.toString, "--embed-cert"]
  expectEq a cExe 0 s!"IN3P auto-hints --exe --embed-cert: exit code ({oExe})"
  let (cVer, oVer) ← cliCapture t ["verify-exe", in3pExe.toString,
    "--expect-target", toString in3pAddr, "--expect-env", toString in3pEnvRoot]
  expectEq a cVer 0 s!"IN3P auto-hints verify-exe: exit code ({oVer})"
  -- 5. Negative tests (anonymous fib.ixe + malformed/absent root specs -> exit 2)
  let absentHex := toString (IxCC.Ixon.Address.replicate 0)
  for (lbl, args) in [
    ("anon bare name", ["compile", (benchIxe "fib").toString, "--root", "entry", "-o", (t.work / "bad1.o").toString]),
    ("invalid hex", ["compile", in3pIxe, "--root", "entry=not-valid-hex", "-o", (t.work / "bad2.o").toString]),
    ("0x prefix", ["compile", in3pIxe, "--root", s!"0x{in3pAddr}", "-o", (t.work / "bad3.o").toString]),
    ("absent addr", ["compile", in3pIxe, "--root", s!"entry={absentHex}", "-o", (t.work / "bad4.o").toString]),
    ("anon no root", ["compile", (benchIxe "fib").toString, "-o", (t.work / "bad5.o").toString])
  ] do
    let (badCode, _) ← cliCapture t args
    expectEq a badCode 2 s!"auto-hints negative ({lbl}) should exit 2"
  return #["auto-hints CLI: byte-identical .o on IN3P (bare hex, named explicit/default, --no-opt) + --exe --embed-cert/verify-exe + 5 negative controls (exit 2)"]

/-- Unified counted-cells CLI on `NatLib`-free closures (`IN3P`, `IN3`, `UB3`), `--rc auto/on`,
and auto-hints parity. -/
def commandLine (a : Assert) (t : Tools) : IO (Array String) := do
  let mut out := #[]
  out := out ++ (← cellsClosure a t "in3p" "fixtures/annotations/IN3P.ixe" [] (some (["7"], "67")))
  out := out ++ (← cellsClosure a t "in3p-noopt" "fixtures/annotations/IN3P.ixe" ["--no-opt"])
  out := out ++ (← cellsClosure a t "in3" "fixtures/annotations/IN3.ixe")
  out := out ++ (← cellsClosure a t "ub3" "fixtures/annotations/UB3.ixe")
  out := out ++ (← rcCommandLine a t)
  out := out ++ (← autoHintsCommandLine a t)
  return out

/-! ## The object the stage suites make -/

private def setPiContracts : List Ixon.V3.AllMode → Src.Term → Src.Term
  | c :: cs, .pi b d body => .pi { b with mode := c } d (setPiContracts cs body)
  | _, t => t

private def setLamContracts : List Ixon.V3.AllMode → Src.Term → Src.Term
  | c :: cs, .lam b d body => .lam { b with mode := c } d (setLamContracts cs body)
  | _, t => t

/-- Attach frontend binder modes (`@[once]` on `build`, `@[unique]` on `revAcc`,
`@[borrowed]` on `sumL`) to the `OS16-plain`
heap closure (`build` + `revAcc` + `sumL`) in memory: every producer entry point
refuses it (the kernel annotator's correspondence: its modes are not the
bytes'); with the certificate of the base program's annotation, `Recheck.run`,
`Recheck.runWithContracts` and `CompileClaim.verifyProgramRc` accept it on the
`.zeroRc` path. -/
def contractZeroRc (a : Assert) : IO String := do
  let ixe : FilePath := "fixtures/ownership/OS16-plain.ixe"
  let baseInp ← ingressFile ixe ["entry"]
  let p0 := baseInp.program
  let cOnce : Ixon.V3.AllMode := .once
  let cUnique : Ixon.V3.AllMode := .unique
  let cBorrow : Ixon.V3.AllMode := .borrowed
  let lookupEqPair (name hex : String) : IO (Src.CId × Src.CId) := do
    let some subj := Ixon.Address.fromString hex
      | throw (IO.userError s!"OS16: bad address {hex} for {name}")
    let some prop := baseInp.hints.proposals.find? fun p => p.kind == .eqn && p.subject == subj
      | throw (IO.userError s!"OS16: missing equation proposal for {name}")
    let some f := p0.lookup prop.subject
      | throw (IO.userError s!"OS16: missing definition {name}")
    let some thm := prop.theorem?.bind p0.lookup
      | throw (IO.userError s!"OS16: missing equation theorem for {name}")
    pure (f, thm)
  let (buildId, buildEqId) ← lookupEqPair "build" "ce37ca43161f13aa77baa811ea70654837065a21f7f1eb12a12b0c957f94f9c5"
  let (revId, revEqId) ← lookupEqPair "revAcc" "446a935c8ad5ac67569c8608556d75a12bfce0aafd570891f78e7c61f1074571"
  let (sumId, sumEqId) ← lookupEqPair "sumL" "b5b74be0f85c54551ca7dbcdc7dc100d697086f6071f7297f782d4b3f6cfa007"
  let specs : List (Src.CId × Src.CId × List Ixon.V3.AllMode) :=
    [(buildId, buildEqId, [cOnce, cOnce]),
     (revId, revEqId, [cUnique, cUnique]),
     (sumId, sumEqId, [cBorrow, cBorrow])]
  let mut consts := p0.consts
  for (f, thm, cs) in specs do
    let some fEntry := consts.get? f
      | throw (IO.userError s!"OS16: missing const entry for {f}")
    let Src.Decl.defn .defn .safe n tf vf := fEntry.decl
      | throw (IO.userError s!"OS16: unexpected decl for {f}")
    let some thmEntry := consts.get? thm
      | throw (IO.userError s!"OS16: missing eq const entry for {thm}")
    let Src.Decl.thm .safe n' tθ vθ := thmEntry.decl
      | throw (IO.userError s!"OS16: unexpected eq decl for {thm}")
    consts := consts.insert f { fEntry with decl := .defn .defn .safe n (setPiContracts cs tf) (setLamContracts cs vf) }
    consts := consts.insert thm { thmEntry with decl := .thm .safe n' (setPiContracts cs tθ) vθ }
  let annotatedProg : Src.Program := { p0 with consts }
  let annotatedInp : Input := { baseInp with program := annotatedProg }
  let cfg := Config.forInput { names := ["entry"], provenance := some Rt.Machine.testProvenance } annotatedInp
  -- The producer refuses a program that is not its bytes' reading: the kernel
  -- annotator's correspondence compares binder contracts with the kernel's
  -- (every producer entry point: `produce`, `compileInputWithContracts`,
  -- `RcReplay.produceAuto`, `CompileClaim.produce`).
  let refusedByCorr := fun (r : Except Err Unit) => match r with
    | .error e => e.stage == .relevance && e.code == "relevance-oracle" && (e.message.splitOn "contract").length > 1
    | .ok _ => false
  expect a (refusedByCorr ((produce cfg annotatedInp).map fun _ => ()))
    "OS16-contract: produce annotated a program whose contracts are not the bytes'"
  expect a (refusedByCorr ((compileInputWithContracts cfg annotatedInp).map fun _ => ()))
    "OS16-contract: compileInputWithContracts accepted a program whose contracts are not the bytes'"
  expect a (refusedByCorr ((RcReplay.produceAuto cfg annotatedInp).map fun _ => ()))
    "OS16-contract: produceAuto accepted a program whose contracts are not the bytes'"
  expect a ((CompileClaim.produce cfg annotatedInp).toOption.isNone)
    "OS16-contract: CompileClaim.produce accepted a program whose contracts are not the bytes'"
  -- The recheck path on that program (which runs no annotator), with the
  -- certificate the producer made for it before the switch: the base
  -- program's annotation (contracts other than erased ones change no class).
  let (table, _, _) := Src.Table.build cfg.table annotatedProg annotatedInp.hints.proposals
  let ann ← IO.ofExcept (baseInp.kernel.annotateChecked { p0 with table })
  let cert ← ofErr "OS16-contract certificate" fun _ =>
    IxCCTests.Recheck.Hostile.mkCert cfg annotatedProg (Src.Table.TableCert.ofTable table) ann
  let art ← ofErr "OS16-contract run" fun _ => run cfg annotatedProg cert
  let artWithContracts ← ofErr "OS16-contract runWithContracts" fun _ =>
    runWithContracts cfg annotatedProg cert
  expect a (artWithContracts.object == art.object)
    "OS16-contract: runWithContracts agrees with run"
  let hasHeapOps := (List.range art.fir.size).any fun f =>
    (art.fir.fun? f).any fun fd => Own.Plain.codeAllocsOrProjs art.fir.known fd.body
  expect a hasHeapOps "OS16-contract: lowered Fir must allocate or project heap cells"
  expect a (art.rcPolicy == .zeroRc) "OS16-contract: annotated heap program must select zeroRc policy"
  expect a (art.checkContractOwn) "OS16-contract: artifact must pass contract-aware Own.Plain check"
  expect a (checkZeroRcContracts art.fir) "OS16-contract: checkZeroRcContracts must hold"
  expect a (!Own.Plain.Program.check art.fir (Own.Plain.Program.canonical art.fir).bodies)
    "OS16-contract: unannotated Own.Plain.Program.check must reject non-.many contracts"
  expect a (Own.Plain.Program.checkWithContracts art.fir (Own.Plain.Program.canonical art.fir).bodies)
    "OS16-contract: Own.Plain.Program.checkWithContracts must accept annotated heap program"
  let some (rootAddr, _) := annotatedProg.roots.head? | throw (IO.userError "OS16-contract: no root")
  let osClaim : CompileClaim :=
    { env := baseInp.env.root, roleTable := baseInp.env.bindingAddress, target := rootAddr
      policy := .zeroRc, abiArity := 1, elfHash := Ixon.Address.blake3Pure art.object }
  let osCertBytes := cert.toBytes
  expect a (IxCCTests.Recheck.Hostile.verifyProgramFile cfg annotatedProg osClaim osClaim.policy.stdRoute osCertBytes)
    "OS16-contract: CompileClaim.verifyProgram must accept valid zeroRc claim"
  let badAddr := Ixon.Address.blake3Pure (ByteArray.mk #[0xde, 0xad, 0xbe, 0xef])
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile cfg annotatedProg { osClaim with elfHash := badAddr } osClaim.policy.stdRoute osCertBytes)
    "OS16-contract: CompileClaim.verifyProgram must reject tampered elfHash"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile cfg annotatedProg { osClaim with target := badAddr } osClaim.policy.stdRoute osCertBytes)
    "OS16-contract: CompileClaim.verifyProgram must reject tampered target"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile cfg annotatedProg { osClaim with abiArity := osClaim.abiArity + 1 } osClaim.policy.stdRoute osCertBytes)
    "OS16-contract: CompileClaim.verifyProgram must reject tampered abiArity"
  pure s!"OS16-contract: the producer refuses the heap closure with 1/!/~ contracts set in memory \
    (relevance-oracle: not the bytes' reading); with the base annotation's certificate, run, \
    runWithContracts and CompileClaim.verifyProgram accept it on zeroRc ({art.object.size} bytes)"

/-- Exercise `CompileClaim.produce`, `CompileClaim.verifyProgramRc`, and
`CompileClaim.verifyBytes` on both `.zeroRc` (`gcd`) and `.plainRc`
(`reverseList`), including negative checks for tampered `elfHash`, `target`,
and `abiArity`. -/
def compileClaims (a : Assert) : IO String := do
  let badAddr := Ixon.Address.blake3Pure (ByteArray.mk #[0xde, 0xad, 0xbe, 0xef])
  -- Scalar K1 fixture (`gcd` -> `.zeroRc` and `.immortal`)
  let gcdBytes ← IO.FS.readBinFile (benchIxe "gcd")
  let gcdInp ← benchInput "gcd"
  let gcdJson := Src.Hints.toK1Json gcdInp.hints
  let gcdCfg : Config := { names := ["entry"], provenance := some Rt.Machine.testProvenance }
  let (gcdClaim, gcdCert, gcdElf) ← ofErr "gcd CompileClaim.produce" fun _ =>
    CompileClaim.produce gcdCfg gcdInp
  expect a (gcdClaim.policy == .zeroRc && gcdClaim.abiArity == 2 &&
      gcdClaim.elfHash == Ixon.Address.blake3Pure gcdElf)
    "gcd CompileClaim: expected zeroRc policy, abiArity 2, and matching PureHash"
  expect a (IxCCTests.Recheck.Hostile.verifyProgramFile gcdCfg gcdInp.program gcdClaim gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyProgram must accept valid zeroRc claim"
  expect a (CompileClaim.verifyBytesFile gcdCfg gcdBytes gcdJson gcdClaim gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyBytes must accept valid zeroRc claim"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile gcdCfg gcdInp.program { gcdClaim with elfHash := badAddr } gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyProgram must reject tampered elfHash"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile gcdCfg gcdInp.program { gcdClaim with target := badAddr } gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyProgram must reject tampered target"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile gcdCfg gcdInp.program { gcdClaim with abiArity := gcdClaim.abiArity + 1 } gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyProgram must reject tampered abiArity"
  expect a (!CompileClaim.verifyBytesFile gcdCfg gcdBytes gcdJson { gcdClaim with elfHash := badAddr } gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyBytes must reject tampered elfHash"
  expect a (!CompileClaim.verifyBytesFile gcdCfg gcdBytes gcdJson { gcdClaim with target := badAddr } gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyBytes must reject tampered target"
  expect a (!CompileClaim.verifyBytesFile gcdCfg gcdBytes gcdJson { gcdClaim with abiArity := gcdClaim.abiArity + 1 } gcdClaim.policy.stdRoute gcdCert)
    "gcd CompileClaim: verifyBytes must reject tampered abiArity"
  let (immClaim, immCert, immElf) ← ofErr "gcd CompileClaim.produce immortal" fun _ =>
    CompileClaim.produce gcdCfg gcdInp .immortal
  expect a (immClaim.policy == .immortal && immElf == gcdElf &&
      IxCCTests.Recheck.Hostile.verifyProgramFile gcdCfg gcdInp.program immClaim immClaim.policy.stdRoute immCert &&
      CompileClaim.verifyBytesFile gcdCfg gcdBytes gcdJson immClaim immClaim.policy.stdRoute immCert)
    "gcd CompileClaim: immortal policy produce + verifyProgram + verifyBytes"
  -- Heap RC fixture (`reverseList` -> `.plainRc`)
  let rcIxe : FilePath := "fixtures/rc/real-source/anonymous.ixe"
  let rcRoot := "IxCCTests.Own.H0.reverseList"
  let rcBytes ← IO.FS.readBinFile rcIxe
  let rcInp ← ingressFile rcIxe [rcRoot]
  let rcJson := Src.Hints.toK1Json rcInp.hints
  let rcCfg : Config := { names := [rcRoot], provenance := some Rt.Machine.testProvenance }
  let (rcClaim, rcCert, rcElf) ← ofErr "reverseList CompileClaim.produce" fun _ =>
    CompileClaim.produce rcCfg rcInp
  expect a (rcClaim.policy == .plainRc && rcClaim.abiArity == 2 &&
      rcClaim.elfHash == Ixon.Address.blake3Pure rcElf)
    "reverseList CompileClaim: expected plainRc policy, abiArity 2, and matching PureHash"
  expect a (IxCCTests.Recheck.Hostile.verifyProgramFile rcCfg rcInp.program rcClaim rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyProgram must accept valid plainRc claim"
  expect a (CompileClaim.verifyBytesFile rcCfg rcBytes rcJson rcClaim rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyBytes must accept valid plainRc claim"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile rcCfg rcInp.program { rcClaim with elfHash := badAddr } rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyProgram must reject tampered elfHash"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile rcCfg rcInp.program { rcClaim with target := badAddr } rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyProgram must reject tampered target"
  expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile rcCfg rcInp.program { rcClaim with abiArity := rcClaim.abiArity + 1 } rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyProgram must reject tampered abiArity"
  expect a (!CompileClaim.verifyBytesFile rcCfg rcBytes rcJson { rcClaim with elfHash := badAddr } rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyBytes must reject tampered elfHash"
  expect a (!CompileClaim.verifyBytesFile rcCfg rcBytes rcJson { rcClaim with target := badAddr } rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyBytes must reject tampered target"
  expect a (!CompileClaim.verifyBytesFile rcCfg rcBytes rcJson { rcClaim with abiArity := rcClaim.abiArity + 1 } rcClaim.policy.stdRoute rcCert)
    "reverseList CompileClaim: verifyBytes must reject tampered abiArity"
  -- Wire serialization (`toPayloadBytes`, `toClaimBytes`), roundtrip (`ofPayloadBytes`, `ofClaimBytes`),
  -- commitment (`commit`), deterministic byte vector, and `makeClaim`/`checkClaim`
  expect a (CompilePolicy.immortal.toUInt8 == 0 && CompilePolicy.zeroRc.toUInt8 == 1 &&
      CompilePolicy.plainRc.toUInt8 == 2 && CompilePolicy.ofUInt8? 0 == some .immortal &&
      CompilePolicy.ofUInt8? 1 == some .zeroRc && CompilePolicy.ofUInt8? 2 == some .plainRc &&
      CompilePolicy.ofUInt8? 3 == none)
    "CompilePolicy: wire tag round-trip"
  let vecClaim : CompileClaim := {
    env := ⟨ByteArray.mk (Array.replicate 64 0x11), by decide⟩
    roleTable := none
    target := ⟨ByteArray.mk (Array.replicate 64 0x22), by decide⟩
    policy := .plainRc
    abiArity := 3
    elfHash := ⟨ByteArray.mk (Array.replicate 64 0x33), by decide⟩
  }
  -- The claim names the role table (`roleTable`, validator `07`). ix's `Tests/Ix/Claim.lean`
  -- pins the same vectors: `00` after `env` for an unbound environment, `01` and the
  -- table's address for a role-bound one; the former format (validator `06`, no role
  -- table) is refused.
  let expectedVecBytes : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x07] ++
      Array.replicate 64 0x11 ++ #[0x00] ++
      Array.replicate 64 0x22 ++
      #[0x02, 0x03] ++
      Array.replicate 64 0x33)
  let boundVecClaim : CompileClaim :=
    { vecClaim with roleTable := some ⟨ByteArray.mk (Array.replicate 64 0x44), by decide⟩ }
  let expectedBoundVecBytes : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x07] ++
      Array.replicate 64 0x11 ++ #[0x01] ++ Array.replicate 64 0x44 ++
      Array.replicate 64 0x22 ++
      #[0x02, 0x03] ++
      Array.replicate 64 0x33)
  let formerVecBytes : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x06] ++
      Array.replicate 64 0x11 ++
      Array.replicate 64 0x22 ++
      #[0x02, 0x03] ++
      Array.replicate 64 0x33)
  expect a (vecClaim.toClaimBytes == expectedVecBytes &&
      vecClaim.toClaimBytes.size == 199 &&
      CompileClaim.ofClaimBytes vecClaim.toClaimBytes == some vecClaim &&
      CompileClaim.ofPayloadBytes vecClaim.toPayloadBytes == some vecClaim)
    "CompileClaim: deterministic 199-byte wire vector (#[0xE8, 0x05, 0x04, 0x07, ...], no role table) and roundtrip"
  expect a (boundVecClaim.toClaimBytes == expectedBoundVecBytes &&
      boundVecClaim.toClaimBytes.size == 263 &&
      CompileClaim.ofClaimBytes boundVecClaim.toClaimBytes == some boundVecClaim &&
      CompileClaim.ofPayloadBytes boundVecClaim.toPayloadBytes == some boundVecClaim)
    "CompileClaim: deterministic 263-byte wire vector with a role table, and roundtrip"
  expect a (CompileClaim.ofClaimBytes formerVecBytes == none &&
      CompileClaim.ofClaimBytes (formerVecBytes.set! 3 0x07) == none &&
      CompileClaim.ofClaimBytes (expectedVecBytes.set! 3 0x06) == none &&
      CompileClaim.ofClaimBytes (expectedVecBytes.set! 68 0x02) == none)
    "CompileClaim: the former format (validator 06, no role table), either header over the other payload, and an invalid role-table tag are refused"
  -- `abiArity` is ix's `N0` code. ix's `Tests/Ix/Claim.lean` pins the same
  -- vectors: one byte below 128, then the TagN rungs; `80 80` is 256 (IxCC's former
  -- Tag0 spelling of 128); the invalid code `C4` and the code of `2 ^ 64` are refused.
  let arityClaimBytes (arity : List UInt8) : ByteArray :=
    ByteArray.mk (#[0xE8, 0x05, 0x04, 0x07] ++ Array.replicate 64 0x11 ++ #[0x00] ++
      Array.replicate 64 0x22 ++ #[0x02] ++ arity.toArray ++ Array.replicate 64 0x33)
  let arityVectors : List (Nat × List UInt8) := [
    (0, [0x00]), (5, [0x05]), (6, [0x06]), (127, [0x7F]), (128, [0x80, 0x00]),
    (256, [0x80, 0x80]), (16511, [0xBF, 0xFF]), (16512, [0xC0, 0x00, 0x00]),
    (2 ^ 64 - 1, [0xC3, 0x7F, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF])]
  let arityRejected : List (List UInt8) :=
    [[0xC4], [0xC3, 0x80, 0xBF, 0xFE, 0xFE, 0xFE, 0xFF, 0xFF, 0xFF]]
  expect a (arityVectors.all fun (arity, bytes) =>
      let claim := { vecClaim with abiArity := arity }
      claim.toClaimBytes == arityClaimBytes bytes &&
        CompileClaim.ofClaimBytes (arityClaimBytes bytes) == some claim)
    "CompileClaim: abiArity N0 vectors shared with ix's Claim.ser"
  expect a (arityRejected.all fun bytes => CompileClaim.ofClaimBytes (arityClaimBytes bytes) == none)
    "CompileClaim: invalid and overflowing abiArity codes are refused"
  expect a (CompileClaim.ofClaimBytes (vecClaim.toClaimBytes.set! 1 0x03) == none &&
      CompileClaim.ofClaimBytes (vecClaim.toClaimBytes.set! 1 0x04) == none)
    "CompileClaim: the role-binding (E8 03) and literal-class (E8 04) tags are not compile claims"
  let gcdClaimBytes := gcdClaim.toClaimBytes
  -- every committed closure is role-bound: the claim names its role table (135 bytes)
  expect a (gcdClaimBytes.size == 135 && gcdClaim.roleTable.isSome &&
      gcdClaimBytes.get! 0 == 0xE8 && gcdClaimBytes.get! 1 == 0x05 &&
      gcdClaimBytes.get! 2 == 0x04 && gcdClaimBytes.get! 3 == 0x07 &&
      gcdClaimBytes.get! 36 == 1 && gcdClaimBytes.get! 101 == 1 && gcdClaimBytes.get! 102 == 2 &&
      CompileClaim.ofClaimBytes gcdClaimBytes == some gcdClaim &&
      CompileClaim.ofPayloadBytes gcdClaim.toPayloadBytes == some gcdClaim &&
      gcdClaim.commit == Ixon.Address.blake3Pure gcdClaimBytes)
    "gcd CompileClaim: wire envelope layout (#[0xE8, 0x05, 0x04, 0x07, ...], the role table), roundtrip, and deterministic BLAKE3 commit"
  let rcClaimBytes := rcClaim.toClaimBytes
  expect a (rcClaimBytes.size == 135 && rcClaim.roleTable.isSome &&
      rcClaimBytes.get! 0 == 0xE8 && rcClaimBytes.get! 1 == 0x05 &&
      rcClaimBytes.get! 2 == 0x04 && rcClaimBytes.get! 3 == 0x07 &&
      rcClaimBytes.get! 36 == 1 && rcClaimBytes.get! 101 == 2 && rcClaimBytes.get! 102 == 2 &&
      CompileClaim.ofClaimBytes rcClaimBytes == some rcClaim &&
      CompileClaim.ofPayloadBytes rcClaim.toPayloadBytes == some rcClaim &&
      rcClaim.commit == Ixon.Address.blake3Pure rcClaimBytes &&
      rcClaim.commit != gcdClaim.commit)
    "reverseList CompileClaim: wire envelope layout (#[0xE8, 0x05, 0x04, 0x07, ...], the role table), roundtrip, and deterministic BLAKE3 commit"
  let (madeGcdClaim, madeGcdCert, madeGcdElf) ← IO.ofExcept (CompileClaim.makeClaim gcdCfg gcdBytes gcdJson)
  expect a (madeGcdClaim == gcdClaim && madeGcdCert == gcdCert && madeGcdElf == gcdElf &&
      (IxCCTests.Recheck.Hostile.checkClaimFile gcdCfg gcdBytes gcdJson madeGcdClaim madeGcdClaim.policy.stdRoute madeGcdCert).isOk &&
      !(IxCCTests.Recheck.Hostile.checkClaimFile gcdCfg gcdBytes gcdJson { madeGcdClaim with elfHash := badAddr } madeGcdClaim.policy.stdRoute madeGcdCert).isOk)
    "gcd CompileClaim: makeClaim and checkClaim agree with produce/verifyBytes"
  let (madeRcClaim, madeRcCert, madeRcElf) ← IO.ofExcept (CompileClaim.makeClaim rcCfg rcBytes rcJson)
  expect a (madeRcClaim == rcClaim && madeRcCert == rcCert && madeRcElf == rcElf &&
      (IxCCTests.Recheck.Hostile.checkClaimFile rcCfg rcBytes rcJson madeRcClaim madeRcClaim.policy.stdRoute madeRcCert).isOk &&
      !(IxCCTests.Recheck.Hostile.checkClaimFile rcCfg rcBytes rcJson { madeRcClaim with elfHash := badAddr } madeRcClaim.policy.stdRoute madeRcCert).isOk)
    "reverseList CompileClaim: makeClaim and checkClaim agree with produce/verifyBytes"
  pure s!"CompileClaim: zeroRc (gcd {gcdElf.size}B) and plainRc (reverseList {rcElf.size}B) verified end-to-end with wire commit and makeClaim/checkClaim; tampered claims rejected"

def sameObject (a : Assert) : IO (Array String) := do
  let mut out := #[]
  for name in benchNames do
    let inp ← benchInput name
    let (_, art) ← compileIn name inp { names := [name], provenance := some Rt.Machine.testProvenance }
    let (S, _) ← IxCCTests.Rt.Differential.entry name
    let c ← IO.ofExcept ((Rt.Machine.compile S.lir).mapError (s!"{name}: " ++ ·))
    expect a (art.object == c.artifact.object)
      s!"{name}: produce + run made a different object from the stage suites' pipeline"
    expect a (art.lowered.program.text == S.lir.program.text) s!"{name}: Lir differs"
    out := out.push s!"{name}: identical object ({art.object.size} bytes) and Lir"
  out := out.push (← contractZeroRc a)
  out := out.push (← compileClaims a)
  return out

/-! ## Round trips -/

def roundTrip (a : Assert) (label : String) (inp : Input) : IO String := do
  let (c, art) ← compileIn label inp
  let bytes := c.toBytes
  let c' ← ofErr label fun _ => Cert.ofBytes bytes
  expect a (c'.toBytes == bytes) s!"{label}: the certificate file does not round-trip"
  let art' ← ofErr label fun _ => run (Config.forInput {} inp) inp.program c'
  expect a (art'.object == art.object) s!"{label}: the parsed certificate makes a different object"
  pure s!"{label}: a {bytes.size}-byte certificate file round-trips; the same object"

def roundTrips (a : Assert) : IO (Array String) := do
  let mut out := #[]
  for name in benchNames do
    out := out.push (← roundTrip a name (← benchInput name))
  out := out.push (← roundTrip a "k1" (← ingressFile k1Ixe (k1Roots.map (·.1))))
  return out

/-! ## Declines and rejections -/

def expectErr {α : Type} (a : Assert) (label : String) (r : Except Err α) (stage : Stage) (code : String) :
    IO String := do
  match r with
  | .ok _ => expect a false s!"{label}: accepted, expected {stage.name}: {code}"; pure ""
  | .error e =>
    expect a (e.stage == stage && e.code == code) s!"{label}: {e.render}, expected {stage.name}: {code}"
    pure s!"{label}: {(e.render.take 150).toString}"

/-- A root with `n` `Nat` parameters returning the first (hand-written Fir). -/
def wide (n : Nat) : Cfg.Program :=
  Cases.cfgOf (Cases.prog [((List.range n), .ret (Cases.v 0))])

def declines (a : Assert) (t : Tools) : IO (Array String) := do
  let mut out := #[]
  -- the fallback route: no equations, so the middle end keeps closures, which the
  -- closures step removes (the defun part runs these objects natively)
  let k1Addrs ← fixtureRootAddrs k1Ixe
  let noEqs := Src.Hints.toK1Json { roots := k1Addrs, proposals := #[] }
  let bytes ← IO.FS.readBinFile k1Ixe
  for (root, _) in k1Roots do
    match compile {} bytes noEqs [root] with
    | .ok (_, art) =>
      expect a (Anf.firstOrder art.anf) s!"fallback route {root}: the program Fir lowers is not first order"
      expect a (Anf.Pipeline.residual art.anf).fns.isEmpty s!"fallback route {root}: a local function is left"
      out := out.push s!"fallback route {root}: compiled through the closures step ({art.object.size} bytes)"
    | .error e => expect a false s!"fallback route {root}: {e.render}, expected it to compile"
  let code ← cli t ["compile", k1Ixe.toString, "--equations", (t.work / "unused.json").toString,
    "--root", "K1.fib", "--uncertified", "-o", (t.work / "fallback.o").toString]
  expectEq a code 2 "retired --equations flag: exit code"
  -- six parameters: declined before lowering; five are fine
  out := out.push (← expectErr a "six parameters" (checkParams { names := ["wide"] } (wide 6) [(0, 0)])
    .rt "rt.params")
  match checkParams {} (wide 5) [(0, 0)] with
  | .ok () => expect a true ""
  | .error e => expect a false s!"five parameters: {e.render}"
  -- without the check, the backend would reject the wrapper
  let l ← IO.ofExcept ((IxCC.Rt.lower {} (wide 6)).mapError (·.render))
  match l.compile Rt.Machine.testProvenance with
  | .error (.stacking (.export ..)) => expect a true ""
  | .error e => expect a false s!"six parameters without the check: {e}"
  | .ok _ => expect a false "six parameters without the check: the backend accepted it"
  out := out.push "  (without the check, stacking rejects the six-parameter wrapper: stacking.export)"
  -- names, certificates
  out := out.push (← expectErr a "unknown root" (ingressAuto bytes ["K1.nope"]) .cli "cli.root")
  out := out.push (← expectErr a "an empty certificate file" (Cert.ofBytes ByteArray.empty)
    .cert "cert.parse")
  let (gcdCert, _) ← compileIn "gcd" (← benchInput "gcd")
  out := out.push (← expectErr a "a plain certificate file relabelled as the opt route"
    (Cert.ofBytes (gcdCert.toBytes.set! 5 X86.Exe.Cert.Route.opt.toUInt8)) .cert "cert.parse")
  let tak ← benchInput "tak"
  out := out.push (← expectErr a "gcd's certificate on tak" (run (Config.forInput {} tak) tak.program gcdCert)
    .table "table.entry")
  let code ← cli t ["compile", "--bogus"]
  expectEq a code 2 "a usage error's exit code"
  return out

/-! ## Failing closed -/

/-- An object's provenance note: its descriptor and its lowering and pass-policy words. -/
private def notePolicy (object : ByteArray) : Option (ByteArray × Nat × Nat) := do
  let v ← IxCC.X86.ELFRead.parse object
  match v.provenance with
  | .ixir1Policy _ lowering passPolicy => some (v.note.descriptor, lowering, passPolicy)
  | .ixir2 _ => none

/-- The two-constructor enumeration program of `Hostile.enumEnv` (`main : Bool := idc true`), its
`main` asserting `@[no_alloc]`: the closure's bytes and root spec. -/
def assertsCase : IO (ByteArray × String) := do
  let b := IxCCTests.Recheck.Hostile.base (← IxCCTests.Support.Bound.loadBase) 2
  let asserted : IxCC.Ixon.V3.ConstantInfo :=
    .defn { kind := .defn, safety := .safe, asserts := { alloc := .noAlloc }, lvls := 0
            typ := IxCCTests.Recheck.Hostile.enumC, value := .app (.ref 1 #[]) (.ref 2 #[]) }
  let (e, main) := IxCCTests.IxonV3.Builder.store b.env
    ⟨asserted, #[], #[b.enumI, b.idc, b.ctors[1]!], #[], #[]⟩
  pure (IxCCTests.Recheck.Hostile.bytes e, s!"main={main}")

/-- Section E of `failClosed`: Mode `0x03` grounded counted-cells hardening and L8
`verify-exe --nat-cells` fail-closed UX checks (extracted to keep elaborator `do`-block depth
well within default `maxRecDepth`). -/
private def failClosedMode03 (a : Assert) (t : Tools) (w : FilePath) : IO String := do
  let has := fun (s needle : String) => (s.splitOn needle).length > 1
  let in3Path : FilePath := "fixtures/annotations/IN3P.ixe"
  let in3Ixe := in3Path.toString
  let in3Inp ← ingressFile in3Path []
  let some (in3Addr, _) := in3Inp.program.roots.head?
    | throw (IO.userError "IN3P: no recorded root")
  let in3EnvRoot := (← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv (← IO.FS.readBinFile in3Path))).root
  let in3PinFlags := ["--expect-target", toString in3Addr, "--expect-env", toString in3EnvRoot]
  -- `--isa avx512 --exe` emits and self-verifies a Mode `0x04` `.ix.cert` carrying `IsaTarget` + `requiredFeatures`.
  let m04Exe := w / "in3.avx512.m04.exe"
  let (code, msg) ← cliCapture t ["compile", in3Ixe, "--nat-cells", "--isa", "avx512",
    "--exe", m04Exe.toString]
  expectEq a code 0 s!"IN3 --nat-cells --isa avx512 Mode 0x04 compile: exit code ({msg})"
  expect a (has msg "mode 0x04" && has msg "certification: grounded" && !has msg "trap-allowing")
    s!"IN3 --nat-cells --isa avx512 Mode 0x04 compile output: {msg}"
  let (code, msg) ← cliCapture t ["verify-exe", m04Exe.toString]
  expect a (code == 3 && has msg "exe.cert.unpinned")
    s!"IN3 Mode 0x04 unpinned verify-exe must fail closed (exit 3): {code}: {msg}"
  let (code, msg) ← cliCapture t ["verify-exe", m04Exe.toString, "--allow-unpinned"]
  expectEq a code 0 s!"IN3 Mode 0x04 verify-exe --allow-unpinned: exit code ({msg})"
  expect a (has msg "mode 0x04" && has msg "certification: self-contained-unpinned" &&
      !has msg "certification: grounded")
    s!"IN3 Mode 0x04 verify-exe --allow-unpinned output: {msg}"
  let (code, msg) ← cliCapture t (["verify-exe", m04Exe.toString] ++ in3PinFlags)
  expectEq a code 0 s!"IN3 Mode 0x04 verify-exe: exit code ({msg})"
  expect a (has msg "mode 0x04" && has msg "isa x86_64-avx512" && has msg "features 0x" &&
      has msg "certification: grounded")
    s!"IN3 Mode 0x04 verify-exe output: {msg}"
  -- Fail-closed Mode 0x04: `--root`, `--stack`, `--region` refused both directly and under `--replay-only`.
  for badFlags in [
      ["--root", "entry"], ["--stack", "65536"], ["--region", "1048576"],
      ["--replay-only", "--root", "entry"],
      ["--replay-only", "--stack", "65536"],
      ["--replay-only", "--region", "1048576"]] do
    let (code, msg) ← cliCapture t (["verify-exe", m04Exe.toString] ++ in3PinFlags ++ badFlags)
    expectEq a code 2 s!"IN3 Mode 0x04 verify-exe {badFlags} must fail closed (exit 2): {msg}"
  let m04Bytes ← IO.FS.readBinFile m04Exe
  -- Tampered `requiredFeatures` inside Mode `0x04` trailer must be rejected.
  match X86.Exe.Cert.extractTrailer m04Bytes with
  | .error e => expect a false s!"IN3 Mode 0x04 extractTrailer: {e.render}"
  | .ok (coreSz, m04PayloadBytes) =>
    match Exe.Cert.CellsGroundedPayloadV4.decode m04PayloadBytes with
    | .error e => expect a false s!"IN3 Mode 0x04 payload decode: {e.render}"
    | .ok m04P =>
      let coreBytes := X86.Exe.Cert.zeroShdr (m04Bytes.extract 0 coreSz)
      let badFeatP := { m04P with requiredFeatures := m04P.requiredFeatures ||| 0x00000200 }
      let badFeatExe ← IO.ofExcept ((Exe.Cert.attachCellsGroundedTrailerV4 coreBytes badFeatP).mapError (·.render))
      match Exe.Cert.verifyCellsExeBytesGroundedV4 badFeatExe with
      | .ok _ => expect a false "verifyCellsExeBytesGroundedV4 accepted tampered requiredFeatures"
      | .error e =>
        expect a (e.code == "exe.cert.isa")
          s!"Mode 0x04 tampered features expected exe.cert.isa, got {e.code}: {e.message}"
      let badIsaP := { m04P with isaTarget := .modern, requiredFeatures := 0x00000200 }
      let badIsaExe ← IO.ofExcept ((Exe.Cert.attachCellsGroundedTrailerV4 coreBytes badIsaP).mapError (·.render))
      match Exe.Cert.verifyCellsExeBytesGroundedV4 badIsaExe with
      | .ok _ => expect a false "verifyCellsExeBytesGroundedV4 accepted avx512f feature bit under modern"
      | .error e =>
        expect a (e.code == "exe.cert.isa")
          s!"Mode 0x04 modern+avx512f expected exe.cert.isa, got {e.code}: {e.message}"
  -- Extra smuggled `PT_LOAD` segment (RWX flags = 7 on PT_LOAD[1]) rejected by `extractTrailerStrict` and `verifyCellsExeBytesGroundedV4`.
  let m04Rwx := m04Bytes.set! 124 7
  match Exe.Cert.extractTrailerStrict m04Rwx with
  | .ok _ => expect a false "extractTrailerStrict accepted smuggled RWX PT_LOAD"
  | .error _ => pure ()
  match Exe.Cert.verifyCellsExeBytesGroundedV4 m04Rwx with
  | .ok _ => expect a false "verifyCellsExeBytesGroundedV4 accepted smuggled RWX PT_LOAD"
  | .error e =>
    expect a (e.code == "exe.cert.trailer")
      s!"smuggled RWX PT_LOAD expected exe.cert.trailer, got {e.code}: {e.message}"
  -- Grounded direct-object (`-o`, no `--exe`) via `Compile/CellsDirect.lean`.
  let in3DirectO := w / "in3.direct.o"
  let (code, msg) ← cliCapture t ["compile", in3Ixe, "--nat-cells", "-o", in3DirectO.toString]
  expectEq a code 0 s!"IN3 --nat-cells -o (grounded direct object): exit code ({msg})"
  expect a (has msg "certification: grounded" && has msg "direct object-level:" &&
      has msg "not Tier1/Tier2" && (← in3DirectO.pathExists))
    s!"IN3 --nat-cells -o grounded direct object output: {msg}"
  let m03Exe := w / "in3.m03.exe"
  let (code, msg) ← cliCapture t ["compile", in3Ixe, "--nat-cells", "--exe", m03Exe.toString]
  expectEq a code 0 s!"IN3 --nat-cells Mode 0x03 compile: exit code ({msg})"
  expect a (has msg "mode 0x03" && has msg "certification: grounded" && !has msg "trap-allowing")
    s!"IN3 --nat-cells Mode 0x03 compile output: {msg}"
  let m03Bytes ← IO.FS.readBinFile m03Exe
  let m03ElfHash := Ixon.Address.blake3Pure m03Bytes
  let (code, msg) ← cliCapture t (["verify-exe", m03Exe.toString, "--nat-cells"] ++ in3PinFlags)
  expectEq a code 0 s!"IN3 --nat-cells Mode 0x03 verify-exe: exit code ({msg})"
  expect a (has msg "mode 0x03" && has msg "certification: grounded" && !has msg "trap-allowing" &&
      has msg "object-hash" && has msg s!"elf-blake3 {m03ElfHash}")
    s!"IN3 --nat-cells Mode 0x03 verify-exe output: {msg}"
  -- Auto-dispatch without `--nat-cells` also verifies Mode `0x03` executables seamlessly.
  let (code, msg) ← cliCapture t (["verify-exe", m03Exe.toString] ++ in3PinFlags)
  expectEq a code 0 s!"IN3 auto-dispatch Mode 0x03 verify-exe: exit code ({msg})"
  expect a (has msg "mode 0x03" && has msg "certification: grounded" && !has msg "trap-allowing" &&
      has msg "object-hash" && has msg s!"elf-blake3 {m03ElfHash}")
    s!"IN3 auto-dispatch Mode 0x03 verify-exe output: {msg}"
  -- Fail-closed Mode 0x03: `--root`, `--stack`, `--region` refused both directly and under `--replay-only`.
  for badFlags in [
      ["--root", "entry"], ["--stack", "65536"], ["--region", "1048576"],
      ["--replay-only", "--root", "entry"],
      ["--replay-only", "--stack", "65536"],
      ["--replay-only", "--region", "1048576"]] do
    let (code, msg) ← cliCapture t (["verify-exe", m03Exe.toString] ++ in3PinFlags ++ badFlags)
    expectEq a code 2 s!"IN3 Mode 0x03 verify-exe {badFlags} must fail closed (exit 2): {msg}"
  -- Canonical Mode `0x03` wire-layout golden check (field #3 = `isStdin` at byte index 11).
  let m03GoldenP : Exe.Cert.CellsGroundedPayload := {
    isOpt := true, isaV3 := false, isStdin := true,
    stack := 65536, region := 200, rootNames := ["ab"],
    claimBytes := ByteArray.mk #[0x11, 0x22], certBytes := ByteArray.mk #[0x33],
    envBytes := ByteArray.mk #[0x44], eqBytes := ByteArray.empty,
    shapeBytes := ByteArray.mk #[0x55]
  }
  let m03GoldenBytes : List UInt8 :=
    [0x49, 0x58, 0x43, 0x45, 0x52, 0x54, 0x00, 0x03, 0x03,
     0x01, 0x00, 0x01,
     0x80, 0x80, 0x04, 0xC8, 0x01,
     0x01, 0x02, 0x61, 0x62,
     0x02, 0x11, 0x22, 0x01, 0x33, 0x01, 0x44, 0x00, 0x01, 0x55]
  expect a (m03GoldenP.encode.data.toList == m03GoldenBytes)
    "Mode 0x03 CellsGroundedPayload golden wire layout drifted"
  expect a (match Exe.Cert.CellsGroundedPayload.decode ⟨m03GoldenBytes.toArray⟩ with
      | .ok p => p == m03GoldenP | .error _ => false)
    "Mode 0x03 CellsGroundedPayload golden decode failed"
  let m03NoStdin := m03GoldenBytes.take 11 ++ m03GoldenBytes.drop 12
  expect a (!(Exe.Cert.CellsGroundedPayload.decode ⟨m03NoStdin.toArray⟩).isOk)
    "Mode 0x03 decoder accepted pre-isStdin payload layout"
  expect a (!(Exe.Cert.CellsGroundedPayload.decode ⟨(m03GoldenBytes.set 11 0x02).toArray⟩).isOk)
    "Mode 0x03 decoder accepted invalid isStdin byte 0x02"
  expect a (!(Exe.Cert.CellsGroundedPayload.decode ⟨(m03GoldenBytes.set 8 0x04).toArray⟩).isOk)
    "Mode 0x03 decoder accepted wrong mode byte 0x04"
  -- Mode disjointness: stdin Mode `0x03` verifier refuses a plain-argv Mode `0x03` executable.
  match Exe.Cert.verifyCellsExeBytesGroundedBytes m03Bytes with
  | .ok _ => expect a false "verifyCellsExeBytesGroundedBytes accepted plain-argv Mode 0x03 ELF"
  | .error e =>
    expect a (e.code == "exe.cert.mode")
      s!"Mode 0x03 plain-argv refused by stdin verifier: expected exe.cert.mode, got {e.code}: {e.message}"
  match Exe.Cert.verifyCellsExeBytesGrounded m03Bytes, X86.Exe.Cert.extractTrailer m03Bytes with
  | .error e, _ => expect a false s!"verifyCellsExeBytesGrounded IN3: {e.render}"
  | _, .error e => expect a false s!"IN3 Mode 0x03 extractTrailer: {e.render}"
  | .ok vg, .ok (_, payloadBytes) =>
    let coreBytes ← IO.ofExcept ((vg.art.buildExe vg.layout).mapError (·.render))
    match Exe.Cert.CellsGroundedPayload.decode payloadBytes with
    | .error e => expect a false s!"IN3 Mode 0x03 decode payload: {e.render}"
    | .ok payload =>
      match CompileClaim.ofClaimBytes payload.claimBytes with
      | none => expect a false "IN3 Mode 0x03 decode CompileClaim"
      | some claim =>
        expect a (claim.policy == Exe.Cert.cellsGroundedPolicy)
          s!"IN3 Mode 0x03 claim policy is {repr claim.policy}"
        -- Unpinned `roleTable = none` in Mode `0x03` claim must be refused (`exe.cert.claim`).
        let noRolePayload := { payload with claimBytes := ({ claim with roleTable := none }).toClaimBytes }
        match Exe.Cert.attachCellsGroundedTrailer coreBytes noRolePayload with
        | .error e => expect a false s!"attach noRolePayload: {e.render}"
        | .ok noRoleExe =>
          match Exe.Cert.verifyCellsExeBytesGrounded noRoleExe with
          | .ok _ => expect a false "Mode 0x03 accepted claim with roleTable = none"
          | .error e =>
            expect a (e.code == "exe.cert.claim")
              s!"Mode 0x03 noRole: expected exe.cert.claim, got {e.code}: {e.message}"
        -- Non-plainRc policy in Mode 0x03 claim must be refused (`exe.cert.claim`).
        for badPol in [CompilePolicy.zeroRc, CompilePolicy.immortal] do
          let badPayload := { payload with claimBytes := ({ claim with policy := badPol }).toClaimBytes }
          match Exe.Cert.attachCellsGroundedTrailer coreBytes badPayload with
          | .error e => expect a false s!"attach badPolicy {repr badPol}: {e.render}"
          | .ok badExe =>
            match Exe.Cert.verifyCellsExeBytesGrounded badExe with
            | .ok _ => expect a false s!"Mode 0x03 accepted non-plainRc policy {repr badPol}"
            | .error e =>
              expect a (e.code == "exe.cert.claim")
                s!"Mode 0x03 badPolicy {repr badPol}: expected exe.cert.claim, got {e.code}: {e.message}"
        -- Tampered relevance annotation in Mode 0x03 cert must be refused.
        let rec flipRelTag : List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag) →
            List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag)
          | [] => []
          | (k, ts) :: rest =>
            match ts.findIdx? (fun | .arg .rel => true | _ => false) with
            | some i => (k, ts.set i (.arg .type)) :: rest
            | none => (k, ts) :: flipRelTag rest
        match RcReplay.decodeCellsOpt payload.certBytes with
        | .error e => expect a false s!"IN3 Mode 0x03 decodeCellsOpt: {e.render}"
        | .ok optCert =>
          let flippedNodes := flipRelTag optCert.cells.base.relevance.nodes
          let badRel := { optCert.cells.base.relevance with nodes := flippedNodes }
          expect a (badRel != optCert.cells.base.relevance)
            "IN3 Mode 0x03 relevance fixture had no .arg .rel tag to flip"
          let badOptCert : RcReplay.CellsOptCert :=
            { optCert with cells := { optCert.cells with base := { optCert.cells.base with relevance := badRel } } }
          let badRelPayload := { payload with certBytes := RcReplay.encodeCellsOpt badOptCert }
          match Exe.Cert.attachCellsGroundedTrailer coreBytes badRelPayload with
          | .error e => expect a false s!"attach badRel: {e.render}"
          | .ok badRelExe =>
            match Exe.Cert.verifyCellsExeBytesGrounded badRelExe with
            | .ok _ => expect a false "Mode 0x03 accepted tampered relevance annotation"
            | .error _ => pure ()
          -- Seed-closure check accepts IN3's own table and refuses an unknown theorem CId.
          let in3Lib ← IO.ofExcept ((Recheck.NatLib.prepare in3Inp).mapError (·.render))
          match CompileClaim.checkSeedClosure in3Lib.input claim.target optCert.cells.base.table
              IxCC.Src.KernelFront.defaultLimits with
          | .ok _ => pure ()
          | .error e => expect a false s!"IN3 checkSeedClosure unexpectedly failed: {e}"
          let bogusTable : IxCC.Src.Table.TableCert :=
            { optCert.cells.base.table with resolve := (0, .eqn 999999) :: optCert.cells.base.table.resolve }
          match CompileClaim.checkSeedClosure in3Lib.input claim.target bogusTable
              IxCC.Src.KernelFront.defaultLimits with
          | .ok _ => expect a false "checkSeedClosure accepted bogus table theorem CId 999999"
          | .error _ => pure ()
          -- DefAsserts enforcement on Mode 0x03 (`verifyCellsExeBytesGrounded`) and replay-only
          -- (`verifyCellsExeCore`): clone `IN3`'s root (`entry`, which calls `UInt64.toNat` cell
          -- allocation) with `@[no_alloc]` into a real kernel-admitted closure, build hostile
          -- Mode 0x03 and replay-only trailed executables bypassing compiler assert checks, and
          -- confirm both standalone verifiers reject them with `assert.no_alloc`.
          let in3RawBytes ← IO.FS.readBinFile in3Path
          let in3Env ← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv in3RawBytes)
          match in3Inp.program.roots.head? with
          | none => expect a false "IN3 missing root"
          | some (in3RootAddr, _) =>
            match in3Env.consts[in3RootAddr]? with
            | none => expect a false "IN3 root address missing from env.consts"
            | some rootRaw =>
              let rootConst := (← IO.ofExcept (IxCC.Ixon.V3.decodeConstant rootRaw)).value
              let badRootInfo : IxCC.Ixon.V3.ConstantInfo := match rootConst.info with
                | .defn d => .defn { d with asserts := { alloc := .noAlloc } }
                | other => other
              let (badEnv, badRootAddr) :=
                IxCCTests.IxonV3.Builder.store in3Env { rootConst with info := badRootInfo }
              let badEnvBytes := IxCCTests.Recheck.Hostile.bytes badEnv
              let badRootSpec := s!"entry={badRootAddr}"
              match Recheck.ingressAuto badEnvBytes [badRootSpec] with
              | .error e => expect a false s!"badIn3 ingressAuto: {e.render}"
              | .ok badInp =>
                let badCfg := { Config.forInput { names := ["entry"] } badInp with
                  isa := some .base, requireIsa := none }
                match RcReplay.produceOptCellsPrepared badCfg badInp with
                | .error e => expect a false s!"badIn3 produceOptCellsPrepared: {e.render}"
                | .ok (_, badCert, badArt) =>
                  let badCertBytes := RcReplay.encodeCellsOpt badCert
                  let badCore ← IO.ofExcept ((badArt.buildExe {}).mapError (·.render))
                  let badEqBytes := badInp.hints.encode
                  let badShapeBytes := Shape.Codec.encode
                    (SrcShape.Produce.produceAll badArt.src (badArt.src.roots.map (·.2)))
                  -- Hostile Mode 0x03 exe with violated `@[no_alloc]` must be rejected by
                  -- `verifyCellsExeBytesGrounded` (`assert.no_alloc`).
                  match Exe.Cert.buildCellsGroundedExe badInp ["entry"] true false badCertBytes
                      badArt {} badEnvBytes badEqBytes badShapeBytes with
                  | .error e => expect a false s!"badIn3 buildCellsGroundedExe: {e.render}"
                  | .ok (badM03Exe, _) =>
                    match Exe.Cert.verifyCellsExeBytesGrounded badM03Exe with
                    | .ok _ => expect a false "verifyCellsExeBytesGrounded accepted allocating IN3 root with @[no_alloc]"
                    | .error e =>
                      expect a (e.code == "assert.no_alloc")
                        s!"Mode 0x03 DefAsserts: expected assert.no_alloc, got {e.code}: {e.message}"
                  -- Hostile replay-only trailed exe with violated `@[no_alloc]` must be rejected
                  -- by `Cli.verifyCellsExeCore` (`assert.no_alloc`).
                  match Exe.Cert.attachCellsTrailer badCore badCertBytes with
                  | .error e => expect a false s!"badIn3 attachCellsTrailer: {e.render}"
                  | .ok badReplayExe =>
                    match Cli.verifyCellsExeCore badCfg badInp {} badReplayExe none with
                    | .ok _ => expect a false "verifyCellsExeCore accepted allocating IN3 root with @[no_alloc]"
                    | .error e =>
                      expect a (e.code == "assert.no_alloc")
                        s!"verifyCellsExeCore DefAsserts: expected assert.no_alloc, got {e.code}: {e.message}"
          -- Replay-only counted-cells executables (L8): trailed + bare-with-cert.
          let ncReplayExe := w / "in3.nc.replay.exe"
          let (code, msg) ← cliCapture t ["compile", in3Ixe,
            "--nat-cells", "--replay-only", "--exe", ncReplayExe.toString, "--embed-cert"]
          expectEq a code 0 s!"IN3 --nat-cells --replay-only trailed compile: exit code ({msg})"
          let ncBareExe := w / "in3.nc.bare.exe"
          let ncCert := w / "in3.nc.cert"
          let (code, msg) ← cliCapture t ["compile", in3Ixe,
            "--nat-cells", "--replay-only", "--exe", ncBareExe.toString,
              "--no-embed-cert", "--emit-cert", ncCert.toString]
          expectEq a code 0 s!"IN3 --nat-cells --replay-only bare+cert compile: exit code ({msg})"
          -- `check-cert --nat-cells` keeps exit 0 + replay-only line and prints a loud warning.
          let (code, msg) ← cliCapture t ["check-cert", in3Ixe, "--nat-cells", "--cert", ncCert.toString]
          expectEq a code 0 s!"IN3 --nat-cells check-cert: exit code ({msg})"
          expect a (has msg "certification: replay-only" && has msg "warning: check-cert --nat-cells is replay-only" &&
              has msg "checkSeedClosure" && has msg "checkCanonicalRelevance" &&
              has msg "NatLib" && has msg "verify-exe")
            s!"IN3 --nat-cells check-cert replay-only warning missing: {msg}"
          -- Verify distinct `object-hash` and `elf-blake3` on Mode 0x03 (also check claim.elfHash != elfHash).
          expect a (has msg s!"verify-exe" && m03ElfHash != claim.elfHash)
            "Mode 0x03 object-hash and elf-blake3 unexpectedly matched"
          -- L8 fail-closed: default grounded `verify-exe --nat-cells` refuses non-Mode-0x03 exes.
          for args in [
              ["verify-exe", ncReplayExe.toString, "--nat-cells"],
              ["verify-exe", ncReplayExe.toString, "--nat-cells", "--closure", in3Ixe]] do
            let (code, msg) ← cliCapture t args
            expectEq a code 3 s!"L8 {args}: expected exit 3 ({msg})"
            expect a (has msg "Mode 0x03" && has msg "--replay-only")
              s!"L8 {args}: expected Mode 0x03 / --replay-only guidance: {msg}"
          -- L8 opt-in: `--replay-only --closure` accepts the trailed replay-only exe.
          let ncReplayHash := Ixon.Address.blake3Pure (← IO.FS.readBinFile ncReplayExe)
          let (code, msg) ← cliCapture t ["verify-exe", ncReplayExe.toString, "--nat-cells",
            "--replay-only", "--closure", in3Ixe]
          expectEq a code 0 s!"L8 trailed --replay-only verify-exe: exit code ({msg})"
          expect a (has msg "certification: replay-only" && has msg "object-hash" &&
              has msg s!"elf-blake3 {ncReplayHash}")
            s!"L8 trailed --replay-only verify-exe output: {msg}"
          -- `--cert` without `--replay-only` is refused early at option validation (exit 2).
          let (code, msg) ← cliCapture t ["verify-exe", ncBareExe.toString, "--nat-cells",
            "--closure", in3Ixe, "--cert", ncCert.toString]
          expectEq a code 2 s!"L8 --cert without --replay-only: expected exit 2 ({msg})"
          expect a (has msg "--replay-only")
            s!"L8 --cert without --replay-only guidance: {msg}"
          -- `--cert` with `--replay-only` succeeds.
          let (code, msg) ← cliCapture t ["verify-exe", ncBareExe.toString, "--nat-cells",
            "--replay-only", "--closure", in3Ixe, "--cert", ncCert.toString]
          expectEq a code 0 s!"L8 --cert --replay-only verify-exe: exit code ({msg})"
          expect a (has msg "certification: replay-only")
            s!"L8 --cert --replay-only verify-exe output: {msg}"
  return "Mode 0x03 & L8: grounded --nat-cells verifies and rejects non-plainRc/tampered-relevance/\
    bogus-table/DefAsserts; verify-exe --nat-cells fails closed on replay-only executables unless --replay-only"

/-- `ixcc` failing closed, in process (or the binary with `--bin`):
* **certification levels**: certified `--opt` (`(1, 2)` note) compiles cleanly with
  `--emit-cert`, `check-cert`, `--exe --embed-cert` (Mode `0x01` and `0x02`), and `verify-exe`;
  `--bignat` is an unknown option (exit 2); `@[no_alloc]` assertions are checked with and
  without `--opt`, and refused on `--nat-cells`, which checks none (`assert.route`);
* **all or nothing, exit statuses**: a run declined after the object was computed (`--machine`
  on a one-parameter root), a usage error (a missing closure, `--root` naming nothing) and a
  rejection (another program's certificate, `check-cert` and `compile --cert`) each write nothing,
  leave the pre-existing files at their output paths unchanged and create no new output (the
  `m-fresh` outputs); two outputs naming one file, or an output naming an input, are usage errors that leave the input intact; the outcome of each code
  (`Cli.classify`) and the exit statuses the usage text lists;
* **`--embed-cert`**: `Scalar.factorial`'s executable (refused by `verify-exe`'s KF-4 until the
  seed-closure check submitted its closure in check order) and `fib`'s are verified, print their
  claims and are written with their outputs; the policy recheck refusing is an error, not
  `immortal`; a verifier refusing the bytes is a rejection with nothing written;
* **`verify-exe`**: prints the environment root; `--expect-target` and `--expect-env` accept the
  claim's own and reject (exit 3) others; malformed addresses, or the flags on `compile`, are
  usage errors. -/
def failClosed (a : Assert) (t : Tools) : IO (Array String) := do
  let w := t.work / "failclosed"
  IO.FS.createDirAll w
  let has := fun (s needle : String) => (s.splitOn needle).length > 1
  let in3pPath : FilePath := "fixtures/annotations/IN3P.ixe"
  let in3pIxe := in3pPath.toString
  let in3pInpTop ← ingressFile in3pPath []
  let some (in3pAddrTop, _) := in3pInpTop.program.roots.head?
    | throw (IO.userError "IN3P: no recorded root")
  let in3pEnvRootTop :=
    (← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv (← IO.FS.readBinFile in3pPath))).root
  let in3pPinFlags := ["--expect-target", toString in3pAddrTop, "--expect-env", toString in3pEnvRootTop]
  let in3Path : FilePath := "fixtures/annotations/IN3.ixe"
  let in3Ixe := in3Path.toString
  let in3p := [in3pIxe]
  let stale := fun (fs : List FilePath) => fs.forM fun f => IO.FS.writeFile f "stale"
  let noneLeft := fun (label : String) (fs : List FilePath) => fs.forM fun f => do
    expect a (!(← f.pathExists)) s!"{label}: {f} is left behind"
  let preserved := fun (label : String) (fs : List FilePath) => fs.forM fun f => do
    let ok ← if ← f.pathExists then pure ((← IO.FS.readBinFile f) == "stale".toUTF8) else pure false
    expect a ok s!"{label}: pre-existing {f} was deleted or modified on failure"
  let mut out := #[]
  -- A. retired flags & certification levels: grounded Mode 0x03 by default with and without `--opt`
  for (flags, needle) in [
      (["--machine"], "--machine has been removed"),
      (["--bignat"], "unknown option --bignat"),
      (["--shape-only"], "shape-only mode has been removed"),
      (["--rc", "off"], "--rc off has been removed"),
      (["--cert-mode", "02"], "--cert-mode has been removed"),
      (["--check-ct"], "unknown option --check-ct"),
      (["--split-recheck"], "unknown option --split-recheck"),
      (["--certified", "--uncertified"], "conflicting")] do
    let obj := w / "refused.o"
    let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ flags ++ ["-o", obj.toString])
    expectEq a code 2 s!"{flags}: exit code"
    expect a (has msg needle) s!"{flags}: the refusal does not say {needle}: {msg}"
    noneLeft s!"{flags}" [obj]
  -- `thread-exe` is wired to `IxCC.Cli.Thread.runThreadExe` (help succeeds; missing inputs fail closed)
  let (codeHelp, msgHelp) ← cliCapture t ["threads", "--help"]
  expectEq a codeHelp 0 s!"threads --help: exit code ({msgHelp})"
  expect a (has msgHelp "ixcc thread-exe") s!"threads --help: missing usage: {msgHelp}"
  for args in [["thread-exe", "--obj", (w / "worker.o").toString, "-o", (w / "t.elf").toString],
      ["thread-exe", "verify", (w / "t.elf").toString]] do
    let (code, msg) ← cliCapture t args
    expectEq a code 2 s!"{args}: exit code ({msg})"
    expect a (!(← (w / "t.elf").pathExists)) s!"{args}: wrote an executable"
  for (label, flags) in [("default", ["--opt", "--grounded"]), ("rc-on", ["--opt", "--grounded", "--rc", "on"])] do
    let gOptExe := w / s!"in3p.opt.{label}.exe"
    let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ flags ++ ["--exe", gOptExe.toString, "--embed-cert"])
    expectEq a code 0 s!"IN3P {flags} ({label}): exit code ({msg})"
    expect a (has msg "certification: grounded" && has msg "mode 0x03")
      s!"IN3P {flags}: status line must state grounded Mode 0x03: {msg}"
    let (code, msg) ← cliCapture t (["verify-exe", gOptExe.toString, "--grounded"] ++ in3pPinFlags)
    expectEq a code 0 s!"IN3P {flags} verify-exe --grounded: exit code ({msg})"
  let certObj := w / "in3p.noopt.o"
  let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ ["--no-opt", "-o", certObj.toString])
  expectEq a code 0 s!"IN3P --no-opt (default grounded): exit code ({msg})"
  expect a (has msg "certification: grounded (counted-cells cells; direct object-level:" &&
      has msg "not Tier1/Tier2")
    s!"IN3P --no-opt: expected grounded counted-cells cells line: {msg}"
  expect a (!has msg "uncertified") s!"IN3P --no-opt: a certified compile printed an uncertified line: {msg}"
  let optObj := w / "in3p.opt.o"
  let optExe := w / "in3p.opt.exe"
  let optCert := w / "in3p.opt.cert"
  let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ ["-o", optObj.toString,
    "--exe", optExe.toString, "--embed-cert", "--emit-cert", optCert.toString])
  expectEq a code 0 s!"IN3P (default opt, default grounded) --embed-cert: exit code ({msg})"
  expect a (!has msg "uncertified") s!"IN3P (default opt): certified compile printed uncertified line: {msg}"
  expect a (has msg "certification: grounded" && has msg "mode 0x03")
    s!"IN3P (default opt): status line must state grounded Mode 0x03: {msg}"
  let (chkCode, chkMsg) ← cliCapture t (["check-cert"] ++ in3p ++ ["--cert", optCert.toString])
  expectEq a chkCode 0 s!"IN3P (default opt) check-cert: exit code ({chkMsg})"
  let (verCode, verMsg) ← cliCapture t (["verify-exe", optExe.toString] ++ in3pPinFlags)
  expectEq a verCode 0 s!"IN3P (default opt) verify-exe: exit code ({verMsg})"
  expect a (has verMsg "certification: grounded" && has verMsg "mode 0x03")
    s!"IN3P (default opt) verify-exe status: {verMsg}"
  let (verGCode, verGMsg) ← cliCapture t (["verify-exe", optExe.toString, "--grounded"] ++ in3pPinFlags)
  expectEq a verGCode 0 s!"IN3P (default opt) verify-exe --grounded: exit code ({verGMsg})"
  let repExe := w / "in3p.opt.replay.exe"
  let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ ["--replay-only", "--exe", repExe.toString, "--embed-cert"])
  expectEq a code 0 s!"IN3P --replay-only --embed-cert: exit code ({msg})"
  let (verDownCode, verDownMsg) ← cliCapture t ["verify-exe", repExe.toString]
  expect a (verDownCode == 3 && has verDownMsg "Mode 0x03")
    s!"IN3P --replay-only: default verify-exe (grounded) refuses replay-only exe: {verDownCode}: {verDownMsg}"
  let (verRepCode, verRepMsg) ← cliCapture t ["verify-exe", repExe.toString, "--replay-only", "--closure", in3pIxe]
  expect a (verRepCode == 0 && has verRepMsg "certification: replay-only")
    s!"IN3P --replay-only verify-exe --replay-only: {verRepCode}: {verRepMsg}"
  let certNote := notePolicy (← IO.FS.readBinFile certObj)
  let optNote := notePolicy (← IO.FS.readBinFile optObj)
  expect a (certNote.map (·.2) == some (3, 1)) s!"IN3P --no-opt: the certified note's words are {certNote.map (·.2)}"
  expect a (optNote.map (·.2) == some (3, 2))
    s!"IN3P (default opt): the note's words are {optNote.map (·.2)}, not (3, 2)"
  let exeBytes ← IO.FS.readBinFile optExe
  match certNote, optNote with
  | some (certDesc, _), some (optDesc, _) =>
    expect a (hasBytes exeBytes optDesc && !hasBytes exeBytes certDesc)
      "IN3P (default opt): the executable does not carry the certified opt note alone"
    expectEq a (certDesc.size, (certDesc.extract 0 (certDesc.size - 8)) == optDesc.extract 0 (optDesc.size - 8))
      (optDesc.size, true) "IN3P: the notes differ outside their policy words"
  | _, _ => expect a false "IN3P: a note could not be read"
  out := out.push "certification levels: retired flags exit 2; grounded Mode 0x03 by default (--no-opt (3,1), --opt (3,2)); replay-only refused by default verify-exe (exit 3)"
  -- a definition assertion: checked on grounded --no-opt and --opt, refused on fast uncertified route (`assert.route`)
  let (asBytes, asRoot) ← assertsCase
  let asIxe := w / "asserts.ixe"
  IO.FS.writeBinFile asIxe asBytes
  let asserted := [asIxe.toString, "--root", asRoot]
  let (code, msg) ← cliCapture t (["compile"] ++ asserted ++ ["--no-opt", "-o", (w / "asserts.o").toString])
  expectEq a code 0 s!"@[no_alloc] main --no-opt: compile ({msg})"
  let (code, msg) ← cliCapture t (["compile"] ++ asserted ++ ["--opt", "-o", (w / "asserts.opt.o").toString])
  expectEq a code 0 s!"@[no_alloc] main --opt: compile ({msg})"
  let ncOut := w / "asserts.nc.o"
  let (code, msg) ← cliCapture t (["compile"] ++ asserted ++ ["--replay-only", "-o", ncOut.toString])
  expect a (code == 1 && has msg "assert.route" && !(← ncOut.pathExists))
    s!"@[no_alloc] main --replay-only: refused, the route checks no assertions ({code}: {msg})"
  out := out.push "definition assertions: @[no_alloc] main checked and accepted on --no-opt and --opt; \
    refused on --replay-only (assert.route)"
  -- B. all or nothing (pre-existing files untouched on failure), and the exit statuses
  let mOuts := [w / "m.o", w / "m.exe", w / "m.cert", w / "m.sig"]
  stale mOuts
  let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ ["-o", (w / "m.o").toString, "--exe", (w / "m.exe").toString,
    "--stack", "4096", "--emit-cert", (w / "m.cert").toString, "--signatures", (w / "m.sig").toString])
  expectEq a code 1 s!"IN3P --exe --stack 4096: exit code ({msg})"
  preserved "declined after the object was computed" mOuts
  let mFresh := [w / "m-fresh.o", w / "m-fresh.exe", w / "m-fresh.cert", w / "m-fresh.sig"]
  let (code, _) ← cliCapture t (["compile"] ++ in3p ++ ["-o", (w / "m-fresh.o").toString, "--exe", (w / "m-fresh.exe").toString,
    "--stack", "4096", "--emit-cert", (w / "m-fresh.cert").toString, "--signatures", (w / "m-fresh.sig").toString])
  expectEq a code 1 "IN3P --exe --stack 4096 (fresh outputs): exit code"
  noneLeft "declined with fresh outputs" mFresh
  let uOuts := [w / "u.o", w / "u.cert"]
  stale uOuts
  let (code, _) ← cliCapture t ["compile", (w / "missing.ixe").toString,
    "-o", (w / "u.o").toString, "--emit-cert", (w / "u.cert").toString]
  expectEq a code 2 "a missing closure: exit code"
  preserved "a missing closure" uOuts
  let (code, _) ← cliCapture t ["compile", in3pIxe, "--root", "nosuch",
    "-o", (w / "u.o").toString, "--emit-cert", (w / "u.cert").toString]
  expectEq a code 2 "--root naming no root: exit code"
  preserved "--root naming no root" uOuts
  let (code, msg) ← cliCapture t ["check-cert", in3Ixe, "--cert", optCert.toString]
  expectEq a code 3 s!"check-cert of IN3P's certificate on IN3: exit code ({msg})"
  let rOuts := [w / "r.o", w / "r.sig"]
  stale rOuts
  let (code, _) ← cliCapture t ["compile", in3Ixe, "--cert", optCert.toString, "-o", (w / "r.o").toString,
    "--signatures", (w / "r.sig").toString]
  expectEq a code 3 "compile --cert with IN3P's certificate on IN3: exit code"
  preserved "a rejected certificate" rOuts
  let copy := w / "in.ixe"
  IO.FS.writeBinFile copy (← IO.FS.readBinFile in3pPath)
  for args in [["compile", copy.toString, "-o", copy.toString],
      ["compile"] ++ in3p ++ ["-o", (w / "c.o").toString, "--emit-cert", (w / "./c.o").toString]] do
    let (code, msg) ← cliCapture t args
    expectEq a code 2 s!"{args}: exit code ({msg})"
  expect a ((← IO.FS.readBinFile copy) == (← IO.FS.readBinFile in3pPath))
    "an output naming the input: the input changed"
  let err := fun (code : String) => ({ stage := .cli, code, message := "" } : Err)
  let cases : List (Cli.Outcome × String × Cli.Outcome) := [(.declined, "rt.internal", .internal),
    (.rejected, "cli.read", .usage), (.rejected, "assert.no_alloc", .declined),
    (.rejected, "table.entry", .rejected), (.declined, "erase-const-kind", .declined)]
  for (k, code, want) in cases do
    expect a (Cli.classify k (err code) == want) s!"classify {repr k} {code}"
  let outcomes : List Cli.Outcome := [.declined, .usage, .rejected, .internal]
  expect a (outcomes.map (·.exitCode) == [1, 2, 3, 4])
    "the outcomes' exit statuses"
  expect a (has Cli.usage "1 declined" && has Cli.usage "2 usage error" && has Cli.usage "3 rejected"
    && has Cli.usage "4 internal error" && has Cli.usage "6 declined by a kernel limit")
    "the usage text does not list the exit statuses"
  out := out.push "all or nothing: declined (exit 1: --stack 4096), usage (exit 2: missing closure, --root naming nothing, \
    clashing outputs, an output naming the input) and rejected (exit 3: check-cert, compile --cert) runs \
    write nothing and leave pre-existing outputs untouched; classify and the exit-status table"
  -- C. --embed-cert runs the executable verifier on its bytes and writes every output atomically over stale files
  let fOuts := [w / "in3p-emb.exe", w / "in3p-emb.o", w / "in3p-emb.cert"]
  stale fOuts
  let (code, msg) ← cliCapture t (["compile"] ++ in3p ++ ["--exe", (w / "in3p-emb.exe").toString,
    "--embed-cert", "-o", (w / "in3p-emb.o").toString, "--emit-cert", (w / "in3p-emb.cert").toString])
  expectEq a code 0 s!"IN3P --exe --embed-cert: exit code ({msg})"
  expect a (has msg "executable certificate verified: target ")
    s!"IN3P --embed-cert: no claim line: {msg}"
  for f in fOuts do
    let written ← if ← f.pathExists then pure ((← IO.FS.readBinFile f) != "stale".toUTF8) else pure false
    expect a written s!"IN3P --embed-cert: {f} not written"
  -- D. verify-exe states what it verified, and checks what it is told to expect
  let in3pExe := w / "in3p-emb.exe"
  let in3pInp ← ingressFile in3pPath []
  let some (in3pAddr, _) := in3pInp.program.roots.head? | throw (IO.userError "IN3P: no recorded root")
  let envRoot := (← IO.ofExcept (IxCC.Ixon.V3.decodeAnonymousEnv (← IO.FS.readBinFile in3pPath))).root
  let other := toString (IxCC.Ixon.Address.replicate 7)
  let in3pExeBytes ← IO.FS.readBinFile in3pExe
  let in3pExeHash := Ixon.Address.blake3Pure in3pExeBytes
  let (code, msg) ← cliCapture t ["verify-exe", in3pExe.toString]
  expect a (code == 3 && has msg "exe.cert.unpinned")
    s!"verify-exe without pins must fail closed (exit 3): {code}: {msg}"
  let (code, msg) ← cliCapture t ["verify-exe", in3pExe.toString, "--expect-target", toString in3pAddr]
  expect a (code == 3 && has msg "exe.cert.unpinned")
    s!"verify-exe with only --expect-target must fail closed (exit 3): {code}: {msg}"
  let (code, msg) ← cliCapture t ["verify-exe", in3pExe.toString, "--allow-unpinned"]
  expectEq a code 0 s!"verify-exe --allow-unpinned: exit code ({msg})"
  expect a (has msg s!"target {in3pAddr}" && has msg s!"environment: root {envRoot}" &&
      has msg "object-hash" && has msg s!"elf-blake3 {in3pExeHash}" &&
      has msg "certification: self-contained-unpinned" && !has msg "certification: grounded")
    s!"verify-exe --allow-unpinned does not report self-contained-unpinned and digests: {msg}"
  let (code, msg) ← cliCapture t ["verify-exe", in3pExe.toString, "--expect-target", toString in3pAddr,
    "--expect-env", toString envRoot]
  expectEq a code 0 s!"verify-exe with the claim's own target and environment: exit code ({msg})"
  expect a (has msg "certification: grounded")
    s!"verify-exe with both pins must report grounded: {msg}"
  for (flag, needle) in [("--expect-target", "not " ++ other ++ " (--expect-target)"),
      ("--expect-env", "not " ++ other ++ " (--expect-env)")] do
    let (code, msg) ← cliCapture t ["verify-exe", in3pExe.toString, flag, other]
    expectEq a code 3 s!"verify-exe {flag} another: exit code ({msg})"
    expect a (has msg needle) s!"verify-exe {flag} another: {msg}"
  for args in [["verify-exe", in3pExe.toString, "--expect-target", "xyz"],
      ["verify-exe", in3pExe.toString, "--expect-env", "0x" ++ toString in3pAddr],
      ["compile"] ++ in3p ++ ["-o", (w / "e.o").toString, "--expect-target", toString in3pAddr]] do
    let (code, _) ← cliCapture t args
    expectEq a code 2 s!"{args}: exit code"
  out := out.push "verify-exe: target and environment root stated; --expect-target/--expect-env accept the \
    claim's own, reject others (exit 3); malformed or misplaced, usage errors"
  -- E. Mode 0x03 grounded counted-cells hardening & L8 verify-exe --nat-cells fail-closed UX
  out := out.push (← failClosedMode03 a t w)
  return out

/-! ## Reports -/

/-- The command line's parser, its IR dumps, statistics and signatures
(the parts `compile` prints). -/
def reports (a : Assert) : IO (Array String) := do
  let base := ["compile", "c.ixe", "-o", "o.o"]
  match IxCC.Cli.parse (base ++ ["--root", "A", "--root", "B", "--stats"]) with
  | .ok o => expect a (o.roots == ["A", "B"] && o.stats &&
      o.rc == .auto && !o.rcExplicit && o.opt && !o.optExplicit &&
      o.effectiveCertLevel == .grounded && !o.certLevelExplicit) "parse"
  | .error e => expect a false s!"parse: {e}"
  match IxCC.Cli.parse (base ++ ["--no-opt"]) with
  | .ok o => expect a (!o.opt && o.optExplicit && o.effectiveCertLevel == .grounded) "parse --no-opt"
  | .error e => expect a false s!"parse --no-opt: {e}"
  match IxCC.Cli.parse (base ++ ["--opt"]) with
  | .ok o => expect a (o.opt && o.effectiveCertLevel == .grounded) "parse --opt"
  | .error e => expect a false s!"parse --opt: {e}"
  match IxCC.Cli.parse (base ++ ["--opt", "--replay-only"]) with
  | .ok o => expect a (o.opt && o.effectiveCertLevel == .replayOnly) "parse --opt --replay-only"
  | .error e => expect a false s!"parse --opt --replay-only: {e}"
  let addr := toString (IxCC.Ixon.Address.replicate 9)
  match IxCC.Cli.parse ["verify-exe", "a.out", "--expect-target", addr, "--expect-env", addr] with
  | .ok o => expect a (o.expectTarget == some (IxCC.Ixon.Address.replicate 9) &&
      o.expectEnv == some (IxCC.Ixon.Address.replicate 9)) "parse verify-exe --expect-target --expect-env"
  | .error e => expect a false s!"parse verify-exe --expect-target --expect-env: {e}"
  -- `compile` and `check-cert` parse cleanly with auto-hints (no `--equations`)
  match IxCC.Cli.parse ["compile", "c.ixe", "-o", "o.o"] with
  | .ok o => expect a (o.out == some "o.o") "parse compile"
  | .error e => expect a false s!"parse compile: {e}"
  match IxCC.Cli.parse ["compile", "c.ixe", "--root", "entry", "-o", "o.o"] with
  | .ok o => expect a (o.roots == ["entry"]) "parse compile --root"
  | .error e => expect a false s!"parse compile --root: {e}"
  -- a certificate fixes the RC policy: `check-cert` parses without `--rc`, and refuses it (below)
  match IxCC.Cli.parse ["check-cert", "c.ixe", "--cert", "c.cert"] with
  | .ok o => expect a (o.cert == some "c.cert" && !o.rcExplicit) "parse check-cert"
  | .error e => expect a false s!"parse check-cert: {e}"
  for (flag, mode) in [("on", IxCC.Cli.RcMode.on), ("auto", .auto)] do
    match IxCC.Cli.parse (base ++ ["--rc", flag]) with
    | .ok o => expect a (o.rc == mode) s!"parse --rc {flag}"
    | .error e => expect a false s!"parse --rc {flag}: {e}"
  for bad in [["compile", "c.ixe"], ["check-cert", "c.ixe"],
      base ++ ["--equations", "e.json"],
      ["check-cert", "c.ixe", "--equations", "e.json", "--cert", "c.cert"],
      ["verify-exe", "a.out", "--equations", "e.json"],
      base ++ ["--dump-ir", "asm"], base ++ ["--rc", "bogus"], ["frobnicate"],
      base ++ ["extra"], base ++ ["--cert", "c.cert", "--rc", "auto"],
      base ++ ["--opt", "--cert", "c.cert"],
      base ++ ["--no-opt", "--cert", "c.cert"],
      base ++ ["--bignat", "--cert", "c.cert"],
      base ++ ["--exe", "a.out", "--bignat", "--machine"],
      base ++ ["--bignat", "--rc", "on"], base ++ ["--bignat", "--rc", "auto"],
      base ++ ["--bignat-lib", "b.json"],
      -- fail-closed certification-level combinations
      base ++ ["--grounded", "--exe", "a.out", "--machine"],
      base ++ ["--bignat"],
      -- experimental flags need --experimental
      base ++ ["--split-recheck"], base ++ ["--check-ct"], base ++ ["--experimental"],
      base ++ ["--shape-only", "--bignat"],
      base ++ ["--certified", "--uncertified"],
      base ++ ["--shape-only", "--uncertified"],
      base ++ ["--uncertified", "--opt", "--cert", "c.cert"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--opt"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--no-opt"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--bignat"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--certified"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--shape-only"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--uncertified"],
      ["verify-exe", "a.out", "--opt"],
      ["verify-exe", "a.out", "--no-opt"],
      ["verify-exe", "a.out", "--split-recheck"],
      ["verify-exe", "a.out", "--check-ct"],
      ["verify-exe", "a.out", "--bignat"],
      ["verify-exe", "a.out", "--bignat-lib", "b.json"],
      ["verify-exe", "a.out", "--shape-only", "--bignat-lib", "b.json"],
      ["verify-exe", "a.out", "--expect-bignat-digest", addr],
      ["verify-exe", "a.out", "--certified", "--uncertified"],
      -- `--expect-*` take addresses, and only on `verify-exe`
      ["verify-exe", "a.out", "--expect-target", "abc"], ["verify-exe", "a.out", "--expect-env", addr ++ "00"],
      base ++ ["--expect-target", addr], base ++ ["--expect-env", addr],
      -- no two outputs on one file, no output on an input
      base ++ ["--emit-cert", "o.o"], base ++ ["--signatures", "./o.o"], base ++ ["--exe", "c.ixe"],
      ["check-cert", "c.ixe", "--cert", "c.cert", "--rc", "auto"]] do
    expect a (!(IxCC.Cli.parse bad).toBool) s!"parse accepted {bad}"
  -- every erasure decline renders with its own code
  let eraseCodes := ["erase-const-kind", "erase-mode", "erase-minor", "erase-lazy",
    "erase-proj", "erase-ctor-layout", "erase-C2", "erase-C4", "erase-S2", "erase-scope", "erase-recursor",
    "erase-root", "erase-record", "erase-fuel", "erase-budget", "erase-univs", "erase-unbox-elim",
    "erase-pin", "erase-key", "erase-progwf", "erase-modes"]
  for code in eraseCodes do
    let e := Err.ofErase { code, const := some 7, message := "why" }
    expect a (e.render == s!"erase: {code}: at constant 7: why") s!"erasure's {code} renders as {e.render}"
  return #["CLI option parsing and erasure decline rendering ok"]

end IxCCTests.Pipeline.Compiler
