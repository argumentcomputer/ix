import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines

/-!
# The `Matches` hypotheses of the hop packages, evaluated (`Scripts/CheckNarrowMatches.lean`)

Every hop package of the multi-hop theorems carries a hypothesis `Matches prep`: the source of a
preparation `prep : Aiur.Modules.Prepared prog` of the deployed program `prog` has the program
and the static tables that the refinement proofs are about. The proofs do not establish it for
any preparation; the modules that emit those programs check, when they are elaborated, that the
emitted declarations agree with a preparation, on sample keys for the fixed hop. This script
evaluates the proposition itself on the preparation Lean builds, for

* `aggregate`: `MultiStarkSource.Aggregate.Matches` (`MultiStark.aggregateProgram`);
* `recursion`: `MultiStarkSource.Recursion.Matches` (`MultiStark.recursionProgram`);
* `narrow-recursion`: `Refine.Outer.NarrowRec.Matches`
  (`MultiStark.StarkShrinkNarrow.recursionProgram`);
* `narrow-compress-wrap`: `Refine.Outer.NarrowCW.Matches`
  (`MultiStark.StarkShrinkNarrow.compressWrapProgram`);
* `fixed-hop <key file>`: `Refine.Outer.NarrowFixedHop.Matches key`
  (`MultiStark.StarkShrinkNarrow.FixedHopKey.program key`), for the bytes of the file as the
  predecessor key. Hops 2, 3 and 4 of the shipped ladder are this program at the keys of hops
  1, 2 and 3.

The wide wrapper's `MultiStarkSource.WideCW.Matches` is evaluated by `Scripts/CheckWideHopPins.lean`.

For each it prints `matches` (the two equations of the proposition, by `==` on the prepared
source), `entry` (the fields `hfind` and `hres` of the hop packages: the entry is among the
preparation's selections under its own name) and the number of prepared functions. The
preparation is `Aiur.Modules.prepareWithKey ZMod.val`, which returns a `Modules.Prepared prog`
as `Modules.prepare` does, with a linear check of the table rows.

Run from the repository root, interpreted (the programs live in `IxCCAiur`, which has no
executable for this):

```
lake -d IxCCAiur env lean --run Scripts/CheckNarrowMatches.lean narrow-compress-wrap
lake -d IxCCAiur env lean --run Scripts/CheckNarrowMatches.lean fixed-hop <predecessor key file>
lake -d IxCCAiur env lean --run Scripts/CheckNarrowMatches.lean all <predecessor key file>…
```

Exit code 0 when every line requested is true, 1 otherwise, 2 on a usage error.
-/

open Aiur

namespace CheckNarrowMatches

def hexBytes (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- Prepare `prog` at `entry` and compare the prepared source with the expected program and
static tables. -/
def checkOne (label : String) (prog : Modules.Program MultiStark.F) (entry : String)
    (expectedProgram : Generic.Program MultiStark.F)
    (expectedTables : Aiur.Program MultiStark.F) : IO Bool := do
  let out ← IO.getStdout
  let t0 ← IO.monoMsNow
  match ← IO.lazyPure fun _ => Modules.prepareWithKey ZMod.val prog [entry] with
  | .error e =>
    IO.println s!"{label}: prepare fails: {e}"
    return false
  | .ok prepared =>
    let source := prepared.environment.source
    let programOk := source.program == expectedProgram
    let tablesOk := source.tables == expectedTables
    let entryOk := match prepared.find? entry with
      | some sel => sel.resolved.name == entry
      | none => false
    IO.println s!"{label}: matches={programOk && tablesOk} program={programOk} \
      tables={tablesOk} entry={entryOk} functions={source.program.functions.length} \
      tables_count={source.tables.tables.length} ({(← IO.monoMsNow) - t0} ms)"
    out.flush
    return programOk && tablesOk && entryOk

def aggregate : IO Bool :=
  checkOne "aggregate" MultiStark.aggregateProgram MultiStark.aggregateEntry
    MultiStarkSource.Aggregate.program IxVM_A.coreTables

def recursion : IO Bool :=
  checkOne "recursion" MultiStark.recursionProgram MultiStark.recursionEntry
    MultiStarkSource.Recursion.program IxVM_A.coreTables

def narrowRecursion : IO Bool :=
  checkOne "narrow-recursion" MultiStark.StarkShrinkNarrow.recursionProgram
    MultiStark.StarkShrinkNarrow.recursionEntry
    Refine.Outer.NarrowRec.program IxVM_A.coreTables

def narrowCompressWrap : IO Bool :=
  checkOne "narrow-compress-wrap" MultiStark.StarkShrinkNarrow.compressWrapProgram
    MultiStark.StarkShrinkNarrow.compressWrapEntry
    Refine.Outer.NarrowCW.program IxVM_A.coreTables

def fixedHop (keyFile : String) : IO Bool := do
  let key ← IO.FS.readBinFile keyFile
  IO.println s!"fixed-hop {keyFile}: predecessor key bytes={key.size} \
    blake3={hexBytes (Cryptix.CertiFRI.P3.blake3 key)}"
  checkOne s!"fixed-hop {keyFile}" (MultiStark.StarkShrinkNarrow.FixedHopKey.program key)
    MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
    (Refine.Outer.NarrowFixedHop.program key) (Refine.Outer.NarrowFixedHop.coreTables key)

def usage : IO UInt32 := do
  IO.eprintln "usage: CheckNarrowMatches.lean \
    (aggregate | recursion | narrow-recursion | narrow-compress-wrap | \
    fixed-hop <key file> | all <key file>…)"
  return 2

def report (ok : Bool) : IO UInt32 := do
  IO.println (if ok then "narrow-matches: all checks passed"
    else "narrow-matches: FAILED (see the lines above)")
  return if ok then 0 else 1

end CheckNarrowMatches

open CheckNarrowMatches in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["aggregate"] => report (← aggregate)
  | ["recursion"] => report (← recursion)
  | ["narrow-recursion"] => report (← narrowRecursion)
  | ["narrow-compress-wrap"] => report (← narrowCompressWrap)
  | ["fixed-hop", keyFile] => report (← fixedHop keyFile)
  | "all" :: keyFiles =>
    let mut ok := true
    ok := (← aggregate) && ok
    ok := (← recursion) && ok
    ok := (← narrowRecursion) && ok
    ok := (← narrowCompressWrap) && ok
    for keyFile in keyFiles do
      ok := (← fixedHop keyFile) && ok
    report ok
  | _ => usage
