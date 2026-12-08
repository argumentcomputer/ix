import IxCCAiur.Driver
import IxCCAiur.IxonSchedule
import IxCCTranslate.Tools.Dump

/-! # The checked source program of the driver's front half

`frontSrc`: the `src` of the `Recheck.FrontFir` that `Driver.frontWithGuesses` returns for a
closure, called as `ixcc-aiur` calls it for the IxVM build (embedded schedule metadata and
guesses, intrinsic addresses kept out of line). This is the program the pipeline theorem
`Recheck.front_fir` is about; the translator's data tool and its manifest check run on it. -/

open IxCC IxCC.AiurBackend

namespace IxCC.AiurBackend.Translate

/-- Run the driver's front half (`Driver.frontWithGuesses`) and extract the §4 name table. -/
def frontDriver (bytes : ByteArray) (equations : Lean.Json) (root : String) :
    Except String (Driver.Front × Std.HashMap String IxCC.Ixon.Address) := do
  let embedded? ← IxonSchedule.fromIxeBytesFast bytes
  let (baseSched, loaded) : Schedule.CircuitSchedule × Bool := match embedded? with
    | some (s, _) => (s, true)
    | none => ({}, false)
  let guesses : List Src.Proposal := match embedded? with
    | some (_, gs) => gs
    | none => []
  let noInlineAddrs :=
    (Driver.intrinsicAddresses baseSched ++
      (if loaded then Driver.noInlineAddresses baseSched else [])).eraseDups
  let frontOpts : Driver.FrontOptions := { inlineAddrs := Driver.inlineAddresses baseSched }
  let limits := Driver.admissionLimitsFor Driver.defaultMaxIxeBytes
  let f ← Driver.frontWithGuesses bytes equations [root] limits noInlineAddrs frontOpts
    guesses.toArray
  let env ← IxCC.Ixon.V3.decodeAnonymousEnv bytes frontOpts.maxIxeBytes frontOpts.maxIxeEntries
    frontOpts.maxObjectBytes
  let named ← IxCC.Src.AutoHints.extractNamedMap env
  return (f, named)

/-- Return only the checked `Src.Program` and §4 name table from `frontDriver`. -/
def frontSrc (bytes : ByteArray) (equations : Lean.Json) (root : String) :
    Except String (Src.Program × Std.HashMap String IxCC.Ixon.Address) := do
  let (f, named) ← frontDriver bytes equations root
  return (f.levels.src, named)

/-- Run the certified driver front half (`Driver.frontCertified`) via the single shared
`Driver.certifiedFrontInputs` helper (stripping `Driver.uncertifiedTypeErasureIntrinsics` and
computing `noInlineAddrs`/`inlineAddrs`/`limits` identically to `Main.run` under
`--certified-build`), guaranteeing definitionally aligned `Src.Program` AND unfolding table
between `ixvm-translate`, `ixvm-translate-check`, `ixvm-translate-check-all`, and
`ixcc-aiur --preset ixvm --certified-build`.
Optional `sched?` overrides the embedded `.ixe` schedule (still dropping
`Driver.uncertifiedTypeErasureIntrinsics`), and optional `frontOpts` forwards custom ingress /
ANF budget / inline options (merging `inlineAddrs` with `ci.sched`). -/
def frontDriverCertified (bytes : ByteArray) (equations : Lean.Json) (root : String)
    (sched? : Option Schedule.CircuitSchedule := none)
    (frontOpts : Driver.FrontOptions := {}) :
    Except String (Driver.Front × Std.HashMap String IxCC.Ixon.Address) := do
  let resolvedSched? : Option Schedule.CircuitSchedule ← match sched? with
    | some s => pure (some s)
    | none => do
      let embedded? ← IxonSchedule.fromIxeBytesFast bytes
      pure (embedded?.map Prod.fst)
  let ci := Driver.certifiedFrontInputs resolvedSched? frontOpts
  let f ← Driver.frontCertified bytes equations [root] ci.noInlineAddrs ci.limits ci.frontOpts
  let env ← IxCC.Ixon.V3.decodeAnonymousEnv bytes ci.frontOpts.maxIxeBytes
    ci.frontOpts.maxIxeEntries ci.frontOpts.maxObjectBytes
  let named ← IxCC.Src.AutoHints.extractNamedMap env
  return (f, named)

/-- Return only the certified checked `Src.Program` and §4 name table from `frontDriverCertified`. -/
def frontSrcCertified (bytes : ByteArray) (equations : Lean.Json) (root : String)
    (sched? : Option Schedule.CircuitSchedule := none)
    (frontOpts : Driver.FrontOptions := {}) :
    Except String (Src.Program × Std.HashMap String IxCC.Ixon.Address) := do
  let (f, named) ← frontDriverCertified bytes equations root sched? frontOpts
  return (f.levels.src, named)

/-- Read the closure and its sidecar and run the certified driver front half (`Driver.Front`). -/
def frontDriverCertifiedOfFiles (ixe eq root : String)
    (sched? : Option Schedule.CircuitSchedule := none)
    (frontOpts : Driver.FrontOptions := {}) :
    IO (Driver.Front × Std.HashMap String IxCC.Ixon.Address) := do
  let bytes ← IO.FS.readBinFile ixe
  let text ← IO.FS.readFile eq
  let json ← IO.ofExcept (Src.Hints.checkJsonText text >>= fun () => Lean.Json.parse text)
  IO.ofExcept (frontDriverCertified bytes json root sched? frontOpts)

/-- Read the closure and its sidecar and run the certified front half (`Src.Program`). -/
def frontCertifiedOfFiles (ixe eq root : String)
    (sched? : Option Schedule.CircuitSchedule := none)
    (frontOpts : Driver.FrontOptions := {}) :
    IO (Src.Program × Std.HashMap String IxCC.Ixon.Address) := do
  let (f, named) ← frontDriverCertifiedOfFiles ixe eq root sched? frontOpts
  return (f.levels.src, named)

/-- Read the closure and its sidecar and run the full driver front half (`Driver.Front`). -/
def frontDriverOfFiles (ixe eq root : String) :
    IO (Driver.Front × Std.HashMap String IxCC.Ixon.Address) := do
  let bytes ← IO.FS.readBinFile ixe
  let text ← IO.FS.readFile eq
  let json ← IO.ofExcept (Lean.Json.parse text)
  IO.ofExcept (frontDriver bytes json root)

/-- Read the closure and its sidecar and run the front half (`Src.Program`). -/
def frontOfFiles (ixe eq root : String) :
    IO (Src.Program × Std.HashMap String IxCC.Ixon.Address) := do
  let (f, named) ← frontDriverOfFiles ixe eq root
  return (f.levels.src, named)

end IxCC.AiurBackend.Translate
