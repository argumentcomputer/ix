import IxCCTests.Grounding.Pipeline
import IxCC.Cli

/-! # `tests-grounding strings`: string literals on the grounding routes

On `fixtures/corpus/strings05`, each root checked alone (as `tests-grounding pipeline` does):
1. on the roots whose closure holds a string literal and whose signature is first-order
   (`Nat`/`Bool` arguments and result), the array route's (`groundCheckA`) `strLits` part, which
   checks every literal's constructor form, holds (their other refusals are the recursors of
   `String`'s library, not literals), and `Strings.size` (`("é" ++ toString n).utf8ByteSize`) is
   accepted;
2. the default route (`groundCheck`) refuses them by name (`strs`: E9 is not stuck there);
3. a closure whose E9 pins are not the constructors `strPinsB` asks for (`List.cons` read as
   `List.nil`) is refused by name at `strLits`;
4. `ixcc compile` at the default level, root by root (`defaultVerdicts`, the rows of `expected`).
   A row either was observed on the built compiler or is marked *expected after rebuild*, with
   the change it rests on. Observed: every root with a parameter and `Strings.push` is refused
   at `shape.root`, because the trap-allowing producer's pruning drops the root's instance. That
   is the cascade from `Array.toList`, whose body projects field 0 out of an array.
   `Strings.lit` is refused by erasure (`erase-string`, `Input.strArrB`: its closure reaches no
   record of `ByteArray.mk` or of the `UInt8` tower). Each root's row lists the codes it is
   expected to be refused under;
5. `ixcc compile --shape-only` on `Strings.lit` (`shapedVerdicts`): shaped, its `String` result
   read at `.arr .nat` through its byte field (`SrcShape.strReads`). *Expected after rebuild*:
   it rests on the annotator's E9 records and on `strReads`;
6. a negative control on that reading (`strReadingControl`), on the default route's replayed
   artifact and trap-allowing shape certificate: `Strings.lit`'s `String` entry is read at
   `.arr .nat`, and refused at another readback type and on a certificate whose `String` entry's
   field 0 is not the `ByteArray` entry. -/

namespace IxCCTests.Grounding.Strings

open IxCC IxCC.Src IxCC.Correct IxCCTests.Grounding.Pipeline

def dir : String := "fixtures/corpus/strings05"

/-- The literal roots with a first-order signature. -/
def literalRoots : List String :=
  ["Strings.len", "Strings.size", "Strings.eq", "Strings.stringLength"]

/-- Counts a failed expectation, printing it. -/
def check (fails : IO.Ref Nat) (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    IO.println s!"FAIL: {msg}"
    fails.modify (· + 1)

def errOf : Except String Abi → String
  | .ok _ => "accept"
  | .error e => e

/-- A root's expected verdict at the default level: grounded, or refused with an error naming one
of the codes. -/
inductive Verdict where
  | grounded
  | refused (codes : List String)

/-- The verdict of each root at the default level, with the codes a refusal may name.

* `Strings.size`: *expected after rebuild*. Observed at `shape.root`: the pruning drops
  `ByteArray.append`, whose body reads `a.data.toList`. With `HasShape.projArr` (field 0 of an
  array, `Cert.arrLists`) nothing else in its closure is refused, and `groundCheckA` accepts it
  (part 1);
* `Strings.lit`: *expected after rebuild*, refused by name at `ground.strResult`. Observed at
  `erase-string`. It rests on the annotator's E9 records (`Input.strArrB`), `Readback.isStr`,
  `SrcShape.strReads` and `Compile.strGroundErr`;
* `Strings.app`, `Strings.push`, `Strings.repr`: observed at `shape.root`. After rebuild, either
  `shape.root` (an instance outside the array cascade is still refused) or `ground.strResult`;
* `Strings.len`, `Strings.stringLength`, `Strings.eq`: observed at `shape.root`. Instances outside
  the array cascade are refused too (projections out of word towers, `ToString Nat`), so they are
  expected to stay there; past it, the grounding checks on `String`'s library recursors refuse
  them. -/
def expected : List (String × Verdict) :=
  [("Strings.lit", .refused ["ground.strResult"]),
   ("Strings.app", .refused ["shape.root", "ground.strResult"]),
   ("Strings.push", .refused ["shape.root", "ground.strResult"]),
   ("Strings.repr", .refused ["shape.root", "ground.strResult"]),
   ("Strings.size", .grounded),
   ("Strings.len", .refused ["shape.root", "recShape", "caseRecP", "caseShapeOkP", "caseProgOkP"]),
   ("Strings.stringLength",
     .refused ["shape.root", "recShape", "caseRecP", "caseShapeOkP", "caseProgOkP"]),
   ("Strings.eq", .refused ["shape.root", "caseRecP", "caseShapeOkP", "caseProgOkP"])]

/-- **The default level**, through the command line (in process): each root of `strings05`
compiled alone, as `ixcc compile <closure> --equations <sidecar> --root <root>` runs it. -/
def defaultVerdicts (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  for (root, v) in expected do
    let obj := work / s!"{root}.o"
    let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["compile",
      s!"{dir}/strings05.ixe", "--equations", s!"{dir}/strings05.equations.json", "--root", root,
      "-o", obj.toString])
    let line := ((out.splitOn "\n").find? fun l => (l.splitOn "certification:").length > 1).getD ""
    IO.println s!"  {root} (default level): exit {code}; {if line.isEmpty then out.take 300 else line}"
    match v with
    | .grounded =>
      check fails (code == 0 && (out.splitOn "certification: grounded").length > 1)
        s!"{root}: expected grounded at the default level, got exit {code}: {out.take 400}"
    | .refused codes =>
      check fails (code != 0 && (out.splitOn "certification:").length == 1 &&
          codes.any fun c => (out.splitOn c).length > 1)
        s!"{root}: expected a refusal naming one of {codes}, got exit {code}: {out.take 400}"

/-- The roots with a `String` result the shaped level is asserted on. -/
def strResultRoots : List String := ["Strings.lit"]

/-- **The shaped level**, through the command line (in process): each root with a `String` result
compiled alone with `--shape-only` is shaped. -/
def shapedVerdicts (fails : IO.Ref Nat) : IO Unit := IO.FS.withTempDir fun work => do
  for root in strResultRoots do
    let obj := work / s!"{root}.o"
    let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main ["compile",
      s!"{dir}/strings05.ixe", "--equations", s!"{dir}/strings05.equations.json", "--root", root,
      "--shape-only", "-o", obj.toString])
    let line := ((out.splitOn "\n").find? fun l => (l.splitOn "certification:").length > 1).getD ""
    IO.println s!"  {root} (--shape-only): exit {code}; {if line.isEmpty then out.take 300 else line}"
    check fails (code == 0 && (out.splitOn "certification: shaped").length > 1)
      s!"{root}: expected shaped with --shape-only, got exit {code}: {out.take 400}"

/-- `root` of `strings05` as `ixcc compile <closure> --equations <sidecar> --root <root>` compiles
it at the default options (`Cli.compileCore`'s producer and verifier): the sidecar converted for
this root alone, ingress, `Cli.produceTextWith` under `--rc auto` with the optimizer, and
`Cli.checkText`. Returns the verified certificate and the replayed artifact. -/
def cliArtifact (root : String) : IO (Cli.CliCert × Recheck.Artifact) := do
  let bytes ← IO.FS.readBinFile s!"{dir}/strings05.ixe"
  let json ← readEquations bytes s!"{dir}/strings05.equations.json" [root]
  let inp ← IO.ofExcept ((Recheck.ingress bytes json []).mapError (·.render))
  let cfg := { Recheck.Config.forInput {} inp with isa := some .base, requireIsa := none }
  let (text, _, _, _) ← IO.ofExcept ((Cli.produceTextWith true .auto cfg inp).mapError (·.render))
  IO.ofExcept ((Cli.checkText cfg inp text).mapError (·.render))

/-- **Negative control on the `String` reading** (`SrcShape.strReads`), on the inputs the default
route reads: `Strings.lit`'s replayed plain-RC artifact (`cliArtifact`), its erasure input, and
the trap-allowing shape certificate `Exe.Cert.checkArtifactShapeT` accepts. The `String` entry is
read at `.arr .nat`. With the pins checked to be erasure's (`strPinsOk`), the two refusals are
each the conjunct they name: at `.arr (.arr .nat)` the readback type, and on a certificate whose
`String` entry's field 0 is `Nat` the entry's field. -/
def strReadingControl (fails : IO.Ref Nat) : IO Unit := do
  let (cc, a) ← cliArtifact "Strings.lit"
  check fails cc.isPlainRc "Strings.lit: the default route should replay a plain-RC certificate"
  let src := a.src
  let I := Lam.Erase.Input.ofProgram src a.checked
  let sc := Exe.Cert.produceShapeT a
  check fails (Exe.Cert.checkArtifactShapeT .plainRc .plain 0 (Shape.Codec.encode sc) a).toBool
    "Strings.lit: the trap-allowing shape check should accept the produced certificate"
  check fails (SrcShape.strPinsOk src I) "Strings.lit: the string pins should be erasure's"
  let isStr := fun (cs : List (CId × List IxCC.Shape.Shape)) => match cs with
    | [(c, _)] => src.known.stringOfByteArray == some c
    | _ => false
  let some d := sc.datas.findIdx? (fun D => isStr D.ctors)
    | check fails false "Strings.lit: the shape certificate has no String entry"
  check fails (SrcShape.strReads src I sc.datas [] d (.arr .nat))
    "Strings.lit: the String entry should be read at .arr .nat"
  check fails (!SrcShape.strReads src I sc.datas [] d (.arr (.arr .nat)))
    "Strings.lit: the String entry should be refused at .arr (.arr .nat)"
  let tampered := sc.datas.mapIdx fun j D =>
    if j == d then { D with ctors := D.ctors.map fun (c, fl) => (c, fl.set 0 .nat) } else D
  check fails (!SrcShape.strReads src I tampered [] d (.arr .nat))
    "Strings.lit: a String entry whose field 0 is Nat should be refused"

def run : IO Bool := do
  let a ← IO.mkRef 0
  try
    let some (_, ixe, eqs) := (← closuresOf dir).head? | throw (IO.userError "strings05: no closure")
    let ld ← load ixe eqs (sidecarRoots "strings05")
    IO.println s!"strings05: {ld.mode}"
    for (name, i) in ld.names.zipIdx do
      let some r := ld.src.roots[i]? | continue
      let srcI := { ld.src with roots := [r] }
      let lits := !(IxCC.Grounding.closureStrs srcI (closureOf srcI r.2)).isEmpty
      let rA := groundCheckA ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      let rD := groundCheck ld.kernel srcI ld.checked ld.ann (ld.view i) r.1
      IO.println s!"  {name}: literals {lits}; groundCheckA {errOf rA}; groundCheck {errOf rD}"
      if literalRoots.contains name then
        check a lits s!"{name}: its closure should hold a string literal"
        check a (((errOf rA).splitOn "strLits").length == 1)
          s!"{name}: groundCheckA's strLits part should hold, got {errOf rA}"
        check a ((errOf rD).startsWith "check: " && ((errOf rD).splitOn "strs").length > 1)
          s!"{name}: groundCheck should refuse at strs, got {errOf rD}"
        if name == "Strings.size" then
          check a rA.isOk s!"{name}: groundCheckA should accept, got {errOf rA}"
        let k := srcI.known
        let hostile := { srcI with known := { k with listCons := k.listNil } }
        let rH := groundCheckA ld.kernel hostile ld.checked ld.ann (ld.view i) r.1
        check a (((errOf rH).splitOn "strLits").length > 1)
          s!"{name}: groundCheckA should refuse mismatched E9 pins at strLits, got {errOf rH}"
    strReadingControl a
    defaultVerdicts a
    shapedVerdicts a
  catch e =>
    IO.println s!"FAIL: {e}"
    a.modify (· + 1)
  let fails ← a.get
  IO.println s!"tests-grounding strings: {fails} failure(s)"
  return fails == 0

/-- Whether a relevance error is `checkCanonical`'s string-literal clause (`dropsProofB` at
`String.ofByteArray` and `Fin.mk`). -/
def strClauseErr (e : Relevance.RelError) : Bool :=
  e.message.startsWith "a string literal's constructor form"

/-- **The string-literal clause's coverage**, per root of every committed closure
(`GROUND_ONLY=<family>` runs one): the front end the default route runs (table with `autoArrays`,
the kernel annotator, `install`, `check`), then `checkCanonical` with and without that clause's
error. It prints every root the clause alone refuses, every root the annotator or `check` refuses,
and the totals; it asserts nothing. -/
def canonProbe : IO Unit := do
  let only ← IO.getEnv "GROUND_ONLY"
  let mut total := 0
  let mut accepted := 0
  let mut lost : List String := []
  let mut other := 0
  for (family, dir) in families do
    if only.isSome && only != some family then continue
    for (stem, ixe, eqs) in ← closuresOf dir do
      let label := s!"{family} {stem}"
      let k? ← try
          let bytes ← IO.FS.readBinFile ixe
          let json ← readEquations bytes eqs (sidecarRoots family)
          pure (Recheck.ingress bytes json []).toOption
        catch _ => pure none
      let some k := k? | IO.println s!"{label}: not loaded"; continue
      let cfg : Recheck.Config := ({} : Recheck.Config).forInput k
      for (name, r) in k.names.zip k.program.roots do
        total := total + 1
        let P := { k.program with roots := [r] }
        let (table, _, _) := Src.Table.build { cfg.table with autoArrays := true } P k.hints.proposals
        let p0 := { P with table }
        match k.kernel.annotateChecked p0 with
        | .error e =>
          other := other + 1
          IO.println s!"{label} {name}: annotator refuses: {e.take 200}"
        | .ok ann =>
          match Relevance.install p0 ann with
          | .error e =>
            other := other + 1
            IO.println s!"{label} {name}: install refuses: {e.take 200}"
          | .ok p1 =>
            match Relevance.check p1 ann with
            | .error _ => other := other + 1
            | .ok ch =>
              let errs := Relevance.checkCanonical p1 ann ch
              if errs.isEmpty then accepted := accepted + 1
              else if errs.all strClauseErr then
                lost := lost ++ [s!"{label} {name}"]
                IO.println s!"{label} {name}: LOST to the string-literal clause"
              else other := other + 1
  IO.println s!"canonical (string-literal clause): {total} roots, {accepted} pass, \
    {lost.length} refused by the clause alone, {other} refused elsewhere; lost: {lost}"
/-- **The literal part's own cost**, per closure of every committed family (`GROUND_ONLY=<family>`
runs one): for each root whose check closure holds a literal, the time of `strLitsB` alone on the
closure and environment `groundCheckA` gives it, with the closure's literal count and UTF-8 bytes.
The clock brackets `strLitsB` alone; closure and environment are formed before. -/
def cost : IO Unit := do
  let only ← IO.getEnv "GROUND_ONLY"
  for (family, dir) in families do
    if only.isSome && only != some family then continue
    for (stem, ixe, eqs) in ← closuresOf dir do
      let ld ← try pure (some (← load ixe eqs (sidecarRoots family)))
        catch e => do
          IO.println s!"{family} {stem}: not loaded: {(toString e).take 200}"
          pure none
      let some ld := ld | continue
      let κ := keyMap ld.kernel.rd
      let lpsOf := lpsMap ld.kernel.acc.env κ
      let mut worst := 0
      let mut timed := 0
      for (name, i) in ld.names.zipIdx do
        let some r := ld.src.roots[i]? | continue
        let srcI := { ld.src with roots := [r] }
        let Sl := IxCC.Grounding.slWithArraysP srcI (closureOf srcI r.2)
        let lits := IxCC.Grounding.closureStrs srcI Sl
        if lits.isEmpty then continue
        let env' := IxCC.Grounding.selEnv srcI ld.kernel.acc.env κ Sl
        let t0 ← IO.monoNanosNow
        let ok ← IO.lazyPure fun _ => IxCC.Grounding.strLitsB srcI env' κ lpsOf Sl
        let t1 ← IO.monoNanosNow
        let ms := (t1 - t0) / 1000000
        worst := max worst ms
        timed := timed + 1
        IO.println s!"{family} {stem} {name}: strLits {ok}, {lits.length} literals, \
          {(lits.map (·.utf8ByteSize)).sum} bytes, {ms} ms"
      if timed > 0 then
        IO.println s!"{family} {stem}: {timed} literal roots, worst strLits {worst} ms"

end IxCCTests.Grounding.Strings
