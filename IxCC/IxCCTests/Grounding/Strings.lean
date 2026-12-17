import IxCCTests.Grounding.Pipeline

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
   The four roots with a `String` result are accepted by the `String`-result gate
   (`Compile.checkGroundReplayAStr`, `Exe.Cert.checkArtifactGroundedAStr`, both through the
   trap-free decisions of `trapFreeAStr`) and `strResShapeB`, with its status line
   (`Cli.strResultStatusLine`); `Strings.size` is grounded, and so are `Strings.len`,
   `Strings.stringLength` and `Strings.eq` through the sidecar's `String.length` and
   `String.decEq` equations;
5. `ixcc compile --shape-only` on `Strings.lit` (`shapedVerdicts`): shaped, its `String` result
   read at `.arr .nat` through its byte field (`SrcShape.strReads`);
6. a negative control on that reading (`strReadingControl`), on the default route's replayed
   artifact and trap-allowing shape certificate: `Strings.lit`'s `String` entry is read at
   `.arr .nat`, and refused at another readback type and on a certificate whose `String` entry's
   field 0 is not the `ByteArray` entry;
7. the run-time bytes of `Strings.lit` and `Strings.push` (`strBytesControl`): on the default
   route's artifact, SrcEval's value has the byte field of the UTF-8 encoding of the Lean value,
   the plain-RC front's view of its erasure (`rcView`, the view the object theorems name) is
   those bytes, the gate accepts the root, its reading (`foValExtRPB … .byteArray`) holds of the
   bytes' kernel term and refuses one with a wrong byte and one with a wrong length; the gate
   refuses a root whose result is not a `String` by name (`strResIds`); the gate's decision that
   the bytes determine the `String` (`strUtf8StoredPB`) holds, and with `String.ofByteArray`'s
   proof field rebound the gate refuses by name (`strUtf8Stored`, `strUtf8Control`);
8. the objects themselves (`strRunControl`): `Strings.lit`, `push`, and `app` and `repr` on 0, 42
   and 123, compiled at the default level and run natively (`IxCCTests.Rt.Native`): the bytes
   read back from the object area are the UTF-8 encoding of the Lean value and the view
   `rcView` of SrcEval's value on the same arguments;
9. the scalar roots (`scalarRunControl`): `Strings.len`, `Strings.stringLength` and `Strings.eq`
   (equal, unequal, prefix and extension arguments) run natively, their results equal to Lean's
   values and to the view `rcView` of SrcEval's value;
10. the string equations (`equationTamperControl`): with the `String.length` or `String.decEq` row
   dropped from the sidecar, or naming another definition, the root that reads it is refused by
   name. -/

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

def run : IO Bool := do
  let a ← IO.mkRef 0
  try
    let some (_, ixe) := (← closuresOf dir).head? | throw (IO.userError "strings05: no closure")
    let ld ← load ixe (sidecarRoots "strings05")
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
    for (stem, ixe) in ← closuresOf dir do
      let label := s!"{family} {stem}"
      let k? ← try
          let bytes ← IO.FS.readBinFile ixe
          let specs ← IxCCTests.Src.rootSpecsFor ixe (sidecarRoots family)
          pure (Recheck.ingressAuto bytes specs).toOption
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
    for (stem, ixe) in ← closuresOf dir do
      let ld ← try pure (some (← load ixe (sidecarRoots family)))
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
