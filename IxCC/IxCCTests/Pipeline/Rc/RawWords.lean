import IxCCTests.Pipeline.Rc.Support
import IxCCTests.Exe.Support

/-! # Raw 64-bit words under plain RC (VS0, raw results)

`phase1-boundary`'s `vs0` (`Vs0.vs0`): a `UInt64` loop whose value has its top bit set on most
iterations. Under `--rc on` (`RcReplay.produce`) the loop holds the `UInt64` in a raw 64-bit
register: the layout the replay infers (`Cfg.Rc.Raw.withLayout`) names raw registers, and the
replay accepts it. Natively each case gives the value the manifest records (Lean's interpreter;
`vs0 1` is `0x9E3779B97F4A7C15 >>> 1`), where a tagged word fails `natOverflow` (the immortal
route's cases are `allow`ed that failure in the manifest).

`rc-words`'s `vs0r` (`Vs0r.vs0r`, lane L5 step S1, `docs/raw-words-design.md`): `UInt64`s with
their top bit set returned through a non-tail recursive call and from a tail-recursive loop, and
passed as parameters across calls. Its layout must hold raw results (`RawLayout.rets`); before raw
results every case past `0` failed `natOverflow` at a function's result.

`rc-words`'s `s2list` (`S2List.s2`, step S2): a function that allocates a list cell per iteration
while it carries a `UInt64` with its top bit set in raw registers across each allocation. Its
layout must name raw registers; before step S2 a function with a heap construct held none.

Under `--rc auto` (`RcReplay.produceAuto`) `vs0` and `vs0r` qualify for zero RC (they allocate
nothing), and their raw registers make the selection prefer plain RC (`Own.Plain.preferRawWords`);
for every fixture `--rc auto` selects plain RC and makes the object `--rc on` makes. -/

set_option autoImplicit false
namespace IxCCTests.Pipeline.Rc.RawWords
open IxCC

/-- A frozen word program, its root and the manifest's cases. -/
structure Fixture where
  dir : String
  name : String
  root : String
  cases : List (List Nat × Nat)
  /-- The replayed layout must hold a raw result. -/
  rawResults : Bool := false
  /-- The program allocates nothing, so it qualifies for zero RC before the raw registers make
  `--rc auto` prefer plain RC. -/
  zeroRc : Bool := true

def fixtures : List Fixture :=
  [{ dir := "fixtures/corpus/phase1-boundary", name := "vs0", root := "Vs0.vs0"
     cases := [([0], 0), ([1], 5700357409661599242), ([5], 4534217853761136988),
       ([100], 6003660798864633857), ([1000], 3519181292577463013)] },
   { dir := "fixtures/corpus/rc-words", name := "vs0r", root := "Vs0r.vs0r", rawResults := true
     cases := [([0], 3), ([1], 7411120505570298944), ([2], 274288525229210671),
       ([5], 5038675628753356308), ([100], 2607130922989611268), ([1000], 6193558318985740592)] },
   { dir := "fixtures/corpus/rc-words", name := "s2list", root := "S2List.s2", zeroRc := false
     cases := [([0], 0), ([1], 700590601), ([2], 2253161696), ([5], 4682341647),
       ([100], 101752951404), ([1000], 1082447275766)] }]

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"FAIL: {label}")

/-- One fixture compiles to plain RC with raw registers (and raw results where required); with
`work`, each case also runs natively as the standalone executable IxCC writes. -/
def runOne (f : Fixture) (work : Option System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile s!"{f.dir}/{f.name}.ixe"
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{f.dir}/{f.name}.equations.json"))
  let inp ← IO.ofExcept ((Recheck.ingress bytes eqs [f.root]).mapError (·.message))
  let cfg : Recheck.Config := { names := [f.root] }
  match Recheck.RcReplay.produce cfg inp with
  | .error e => throw (IO.userError s!"FAIL: {f.name}: {e.render}")
  | .ok (cert, artifact) =>
    let layout := artifact.front.cfg.raw
    let raws := layout.vars.toList.foldl (fun n entry => n + entry.2.length) 0
    check s!"{f.name}: the replayed layout names no raw register" (raws > 0)
    if f.rawResults then
      check s!"{f.name}: the replayed layout names no raw result" (!layout.rets.isEmpty)
    IO.println s!"PASS {f.name}: --rc on compiles {f.root} to plain RC with {raws} raw registers and {layout.rets.length} raw results, replay accepted"
    -- `--rc auto`: zero RC qualifies, and the raw registers make it prefer plain RC
    let front ← IO.ofExcept ((Recheck.RcReplay.produceFir (cfg.forInput inp) inp).mapError (·.render))
    if f.zeroRc then
      check s!"{f.name}: the program does not qualify for zero RC"
        (Own.Plain.selectRcPolicy (Own.Plain.enrichFirContracts front.src front.fir) == .zeroRc)
    check s!"{f.name}: the program's plain-RC route holds no raw register" (Own.Plain.rawWords front.fir)
    check s!"{f.name}: the selection is not plain RC" (Own.Plain.selectRcPolicyForSrc front.src front.fir == .plainRc)
    match Recheck.RcReplay.produceAuto cfg inp with
    | .ok (.plainRc _ auto _) =>
      check s!"{f.name}: --rc auto's object is not --rc on's" (auto.backend.object == artifact.backend.object)
      IO.println s!"PASS {f.name}: --rc auto prefers plain RC (raw registers) and makes --rc on's object"
    | .ok _ => throw (IO.userError s!"FAIL: {f.name}: --rc auto compiles under another policy than plain RC")
    | .error e => throw (IO.userError s!"FAIL: {f.name}: --rc auto: {e.render}")
    if let some d := work then
      IO.FS.createDirAll d
      let art ← IO.ofExcept ((Recheck.RcReplay.Artifact.toRecheckArtifact cert artifact).mapError (·.render))
      let exe := d / s!"raw-{f.name}"
      match ← IxCCTests.Exe.build exe art {} with
      | .error e => throw (IO.userError s!"FAIL: {f.name}: executable: {e.render}")
      | .ok () =>
        for (args, want) in f.cases do
          let r ← IxCCTests.Exe.run exe (args.map toString)
          let label := s!"{f.name} {args}"
          check s!"{label}: {r.outcome} {r.obs}, expected {want}"
            (r.outcome == "ok" && r.obs == toString want)
          IO.println s!"PASS {label}: {r.outcome} {r.obs}"

/-- Every fixture compiles to plain RC with raw registers; with `work`, each case also runs
natively. -/
def run (work : Option System.FilePath) : IO Unit := do
  for f in fixtures do
    runOne f work

end IxCCTests.Pipeline.Rc.RawWords
