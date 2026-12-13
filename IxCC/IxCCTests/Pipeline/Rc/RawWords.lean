import IxCCTests.Pipeline.Rc.Support
import IxCCTests.Exe.Support

/-! # Raw 64-bit words under plain RC (VS0)

`phase1-boundary`'s `vs0` (`Vs0.vs0`): a `UInt64` loop whose value has its top bit set on most
iterations. Under `--rc on` (`RcReplay.produce`) the loop holds the `UInt64` in a raw 64-bit
register: the layout the lowering uses (`Cfg.Rc.ArrayNative.verifiedArrLayout`) names raw 64-bit
registers, and the replay accepts it. Natively each case gives the value the manifest records (Lean's interpreter;
`vs0 1` is `0x9E3779B97F4A7C15 >>> 1`), where a tagged word fails `natOverflow` (the immortal
route's cases are `allow`ed that failure in the manifest).

Under `--rc auto` (`RcReplay.produceAuto`) the program qualifies for zero RC (it allocates
nothing), and its raw registers make the selection prefer plain RC (`Own.Plain.preferRawWords`):
auto compiles it to the object `--rc on` makes. -/

set_option autoImplicit false
namespace IxCCTests.Pipeline.Rc.RawWords
open IxCC

def dir : String := "fixtures/corpus/phase1-boundary"
def root : String := "Vs0.vs0"

/-- The manifest's cases. -/
def cases : List (List Nat × Nat) :=
  [([0], 0), ([1], 5700357409661599242), ([5], 4534217853761136988),
   ([100], 6003660798864633857), ([1000], 3519181292577463013)]

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"FAIL: {label}")

/-- VS0 compiles to plain RC with raw registers; with `work`, each case also runs natively as the
standalone executable IxCC writes. -/
def run (work : Option System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile s!"{dir}/vs0.ixe"
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{dir}/vs0.equations.json"))
  let inp ← IO.ofExcept ((Recheck.ingress bytes eqs [root]).mapError (·.message))
  let cfg : Recheck.Config := { names := [root] }
  match Recheck.RcReplay.produce cfg inp with
  | .error e => throw (IO.userError s!"FAIL: vs0: {e.render}")
  | .ok (cert, artifact) =>
    let layout := Cfg.Rc.ArrayNative.verifiedArrLayout artifact.front.fir
    let raws := layout.vars.toList.foldl
      (fun n entry => n + (entry.2.toList.filter (·.2 == .w64)).length) 0
    check "vs0: the replayed layout names no raw register" (raws > 0)
    IO.println s!"PASS vs0: --rc on compiles {root} to plain RC with {raws} raw registers, replay accepted"
    -- `--rc auto`: zero RC qualifies, and the raw registers make it prefer plain RC
    let front ← IO.ofExcept ((Recheck.RcReplay.produceFir (cfg.forInput inp) inp).mapError (·.render))
    check "vs0: the program does not qualify for zero RC"
      (Own.Plain.selectRcPolicy (Own.Plain.enrichFirContracts front.src front.fir) == .zeroRc)
    check "vs0: the program's plain-RC route holds no raw register" (Own.Plain.rawWords front.fir)
    check "vs0: the selection is not plain RC" (Own.Plain.selectRcPolicyForSrc front.src front.fir == .plainRc)
    match Recheck.RcReplay.produceAuto cfg inp with
    | .ok (.plainRc _ auto _) =>
      check "vs0: --rc auto's object is not --rc on's" (auto.backend.object == artifact.backend.object)
      IO.println s!"PASS vs0: --rc auto prefers plain RC (raw registers) and makes --rc on's object"
    | .ok _ => throw (IO.userError "FAIL: vs0: --rc auto compiles under another policy than plain RC")
    | .error e => throw (IO.userError s!"FAIL: vs0: --rc auto: {e.render}")
    if let some d := work then
      IO.FS.createDirAll d
      let art ← IO.ofExcept ((Recheck.RcReplay.Artifact.toRecheckArtifact cert artifact).mapError (·.render))
      let exe := d / "raw-vs0"
      match ← IxCCTests.Exe.build exe art {} with
      | .error e => throw (IO.userError s!"FAIL: vs0: executable: {e.render}")
      | .ok () =>
        for (args, want) in cases do
          let r ← IxCCTests.Exe.run exe (args.map toString)
          let label := s!"vs0 {args}"
          check s!"{label}: {r.outcome} {r.obs}, expected {want}"
            (r.outcome == "ok" && r.obs == toString want)
          IO.println s!"PASS {label}: {r.outcome} {r.obs}"

end IxCCTests.Pipeline.Rc.RawWords
