import Ix.IxVM.ClaimHarness
import Ix.LeanExport
import Ix.IndFlags
import Ix.CanonM
import Ix.SemanticContract
import IxCCAiur.IxVM.PureVerify
import Tests.Ix.Kernel.LeanDivergence

/-! # The over-acceptance fixtures through the producer, `ixck` and native IxVM-C

For each fixture of `Tests.Ix.Kernel.LeanDivergence` (declarations Lean v4.34.1 rejects, with
a few honest controls), this file puts the fixture's constants into a copy of its own
environment without checking, and reports, next to Lean's pinned verdict:

* the producer: `IxVM.ClaimHarness.loadSharedIxonEnv` on the fixture's subjects, which compiles
  their closure with the certified compiler and binds the default roles; a refusal here means
  no verifier was reached;
* the IxCK host kernel: the compiled environment written as an `.ixe` and checked by the
  shipped `ixck check <file>` (a whole run of a bound artifact, so the certified entry), by
  its exit code (`0` accepted, `3` rejected, `6` declined, `8` unsupported; `docs/cli.md`);
* IxVM-C: `IxCCAiur.IxVM.verify`, run natively on the channels of the `Check` claim the
  producer builds for each subject (`buildClaimWitness`, converted to `VerifyParams` as in
  `ParamsOfEnv.lean`), with IxCK's reference fold on the declarations the verifier prepares
  for a self-contained claim.

It is report-only: it prints what it finds and never fails on a verdict. An over-acceptance
is a fixture Lean rejects and a verifier accepts; each fixture names the stage that closes it.

The `.ixe` files and the report (`report.md`, appended as each row is ready) go to
`$LEAN_DIVERGENCE_OUT` (default `.lake/lean-divergence`). `LEAN_DIVERGENCE_ONLY` (a
comma-separated list of fixture ids) selects fixtures. Run from the repository root, after
building `ixck` and the fixture module:

```
lake build ixck Tests.Ix.Kernel.LeanDivergence
B=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so \
  --load-dynlib=$B/libBlake3_Blake3Rust.so IxCCAiur/tests/LeanDivergenceVerdicts.lean
```
-/

namespace LeanDivergenceVerdicts

open Tests.Ix.Kernel.LeanDivergence
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.ClaimVerify

def outDir : IO System.FilePath := do
  let d : System.FilePath := (← IO.getEnv "LEAN_DIVERGENCE_OUT").getD ".lake/lean-divergence"
  IO.FS.createDirAll d
  return d

/-- Print `s` and append it to the report. -/
def say (s : String) : IO Unit := do
  IO.println s
  let h ← IO.FS.Handle.mk ((← outDir) / "report.md") .append
  h.putStrLn s
  h.flush

def oneLine (s : String) (n : Nat := 200) : String := ((s.replace "\n" " ").take n).toString

/-! ## The claim's channels, as in `ParamsOfEnv.lean` -/

def bytesOfGs (xs : Array Aiur.G) : ByteList := byteListOfNatList (xs.toList.map (·.val.toNat))
def wordsOfKey (key : Array Aiur.G) : DigestWords := digestWordsOfByteList (bytesOfGs key)

def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

def paramsOfWitness (w : _root_.IxVM.ClaimHarness.ClaimWitness) : VerifyParams × List Nat :=
  let io := w.inputIOBuffer
  let blobCh (ch : Nat) := (channelEntries io ch).map fun (k, v) => (wordsOfKey k, bytesOfGs v)
  ({ claim := ((channelEntries io 0).head?.map fun (_, v) => bytesOfGs v).getD .nil
     trees := blobCh 1, consts := blobCh 2
     hints := (channelEntries io 3).map fun (k, v) => (wordsOfKey k, (v.getD 0 (.ofNat 0)).val.toNat)
     blobs := blobCh 4, roles := blobCh 6, advice := blobCh 7 },
   w.input.toList.map (·.val.toNat))

def runVerify (p : VerifyParams) (d : List Nat) : Nat :=
  IxCCAiur.IxVM.verify p (d.getD 0 0) (d.getD 1 0) (d.getD 2 0) (d.getD 3 0)
    (d.getD 4 0) (d.getD 5 0) (d.getD 6 0) (d.getD 7 0)

/-- IxCK's reference fold on the declarations the verifier prepares for a self-contained
claim. -/
def referenceFold (p : VerifyParams) (d : List Nat) : String := Id.run do
  let s := p.index
  let some claimBytes := s.readClaim ⟨d.getD 0 0, d.getD 1 0, d.getD 2 0, d.getD 3 0,
      d.getD 4 0, d.getD 5 0, d.getD 6 0, d.getD 7 0⟩ | return "readClaim: none"
  let hdr := parseClaimHeader claimBytes
  match prepareCheckStore s hdr.validator hdr.rest with
  | none => return "prepare: none"
  | some (.compositional ..) => return "compositional"
  | some (.selfContained _ _ _ ds ev _) =>
    match Ix.Kernel.Cached.checkDecls .verified ev (ds.map (·.1)).toArray with
    | .ok _ => return "fold ok"
    | .error (e, i) => return s!"fold rejects decl {i}/{ds.length}: {oneLine (toString e) 160}"

/-! ## The verifiers -/

/-- An environment holding the constants of `env` and `cs`, inserted without checking. -/
def insertConsts (env : Lean.Environment) (cs : Array Lean.ConstantInfo) : IO Lean.Environment := do
  let names : Std.HashSet Lean.Name := cs.foldl (fun s ci => s.insert ci.name) {}
  let kept := env.constants.fold (init := #[]) fun acc n ci =>
    if names.contains n then acc else acc.push (n, ci)
  Ix.LeanExport.environment (kept ++ cs.map fun ci => (ci.name, ci))

/-- `cs` with every inductive group's `isRec`, `isReflexive` and `numNested` set to the values
Lean computes from the stored types (`Ix.IndFlags.computeLeanIndFlags`). A fixture whose
constructor types were rewritten after Lean generated the block keeps the flags of the
original types. Lean's replay recomputes the flags and never reads the stored ones, while
the producer refuses a group whose stored flags differ from Lean's, so the flags an honest
encoder of the rewritten types would store are the ones that reach the verifiers. -/
def withLeanFlags (env : Lean.Environment) (cs : Array Lean.ConstantInfo) :
    IO (Array Lean.ConstantInfo) := do
  let canon (c : Lean.ConstantInfo) : Ix.ConstantInfo := ((Ix.CanonM.canonConst c).run {}).1
  let fixture : Std.HashMap Ix.Name Ix.ConstantInfo :=
    cs.foldl (fun m c => m.insert (Ix.Name.fromLeanName c.name) (canon c)) {}
  let fallback (n : Ix.Name) : Option Ix.ConstantInfo :=
    (env.find? (Ix.SemanticContract.toLeanName n)).map canon
  let cenv := Ix.CompileM.CompileEnv.new { consts := fixture, fallback? := some fallback }
  let mut out := cs
  let mut seen : Std.HashSet Lean.Name := {}
  for c in cs do
    let .inductInfo v := c | continue
    let some first := v.all.head? | continue
    if seen.contains first then continue
    seen := seen.insert first
    let all := v.all.toArray.map Ix.Name.fromLeanName
    let blockEnv : Ix.CompileM.BlockEnv :=
      { all := {}, current := Ix.Name.fromLeanName first, mutCtx := default, univCtx := [] }
    match Ix.CompileM.CompileM.run cenv blockEnv {} (Ix.IndFlags.computeLeanIndFlags all) with
    | .error e => throw (IO.userError s!"flags of {first}: {e}")
    | .ok (flags, _) =>
      out := out.map fun
        | .inductInfo w =>
          if v.all.contains w.name then
            .inductInfo { w with isRec := flags.isRec, isReflexive := flags.isReflexive,
                                 numNested := flags.numNested }
          else .inductInfo w
        | d => d
  return out

def ixckExit : UInt32 → String
  | 0 => "ACCEPT"
  | 3 => "reject"
  | 6 => "decline (limit)"
  | 8 => "decline (unsupported)"
  | c => s!"exit {c}"

/-- `ixck check` on the compiled environment, by its exit code and last line of output. -/
def hostVerdict (ixon : Ixon.Env) (id : String) : IO String := do
  let path := (← outDir) / s!"{id}.ixe"
  IO.FS.writeBinFile path (← IO.ofExcept (Ixon.serEnv ixon))
  let t0 ← IO.monoMsNow
  let out ← IO.Process.output
    { cmd := "timeout", args := #["1800", ".lake/build/bin/ixck", "check", path.toString] }
  let t1 ← IO.monoMsNow
  let lines := (out.stdout ++ "\n" ++ out.stderr).splitOn "\n" |>.filter (!·.trimAscii.isEmpty)
  let why := lines.filter fun l => (l.splitOn "reject").length > 1 || (l.splitOn "decline").length > 1
  let detail := (why.head? <|> lines.getLast?).getD ""
  return s!"{ixckExit out.exitCode} ({t1 - t0} ms): {oneLine detail 220}"

/-- Native `verify` on the `Check` claim of `n`. -/
def vmVerdict (ixon : Ixon.Env) (n : Lean.Name) : IO String := do
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon false)
  let a ← _root_.IxVM.ClaimHarness.lookupAddr ixon n
  match _root_.IxVM.ClaimHarness.buildClaimWitness ixon (.check ctx a none) (form := .headsOnly) with
  | .error e => return s!"no witness: {oneLine e}"
  | .ok w =>
    let (p, d) := paramsOfWitness w
    let t0 ← IO.monoMsNow
    let v ← IO.lazyPure fun _ => runVerify p d
    let t1 ← IO.monoMsNow
    return s!"{if v == 1 then "ACCEPT" else "reject"} ({t1 - t0} ms; @{(toString a).take 12}; {referenceFold p d})"

def verdictCell : LeanVerdict → String
  | .accept => "accept"
  | .reject m => s!"reject (\"{m}\")"

def runFixture (env : Lean.Environment) (fx : Fixture) : IO Unit := do
  let cs ← try pure (some (← withLeanFlags env (← fx.build env.toKernelEnv)))
    catch e => say s!"| {fx.id} | {verdictCell fx.lean} | build error: {oneLine (toString e)} | | |"; pure none
  let some cs := cs | return
  let env' ← insertConsts env cs
  let t0 ← IO.monoMsNow
  let ixon ← try pure (Except.ok (← _root_.IxVM.ClaimHarness.loadSharedIxonEnv fx.subjects env'))
    catch e => pure (Except.error (toString e))
  let t1 ← IO.monoMsNow
  match ixon with
  | .error e =>
    say s!"| {fx.id} | {verdictCell fx.lean} | refuses ({t1 - t0} ms): {oneLine e 300} | not reached | not reached |"
  | .ok ixon =>
    let host ← try hostVerdict ixon fx.id catch e => pure s!"harness error: {oneLine (toString e)}"
    let vm ← match fx.ixSkip with
      | some why => pure s!"skipped: {why}"
      | none => do
        let mut cells := #[]
        for n in fx.subjects do
          let v ← try vmVerdict ixon n catch e => pure s!"harness error: {oneLine (toString e)}"
          cells := cells.push s!"`{n.componentsRev.head!}`: {v}"
        pure ("; ".intercalate cells.toList)
    say s!"| {fx.id} | {verdictCell fx.lean} | compiles ({t1 - t0} ms, {ixon.consts.size} records) | {host} | {vm} |"

def main (env : Lean.Environment) : IO Unit := do
  let only := (← IO.getEnv "LEAN_DIVERGENCE_ONLY").map (·.splitOn ",")
  let selected := fixtures.filter fun fx => match only with
    | some ids => ids.contains fx.id
    | none => true
  say s!"## Lean-divergence fixtures ({selected.length} of {fixtures.length})"
  say "| fixture | Lean v4.34.1 (pinned) | producer | ixck check | IxVM-C verify |"
  say "| --- | --- | --- | --- | --- |"
  for fx in selected do runFixture env fx

end LeanDivergenceVerdicts

open Lean Elab Command in
#eval show CommandElabM Unit from do LeanDivergenceVerdicts.main (← getEnv)
