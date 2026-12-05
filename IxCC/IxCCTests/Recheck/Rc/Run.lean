import IxCC.Recheck.DefAsserts
import IxCCTests.Recheck.Rc.CodecIO
import IxCCTests.Recheck.Rc.ReplayIO
import IxCCTests.Recheck.Rc.FreshIO
import IxCCTests.Recheck.Rc.OwnedIO
import IxCCTests.Recheck.Rc.ParamsIO
import IxCCTests.Recheck.Rc.NatCellsIO

namespace IxCCTests.Recheck.Rc
open IxCC Lean System

/-- Verify that `RcReplay.produce` / `Own.Plain.Program.canonicalForSrc` honors
`Src` contract annotations (`borrowed` -> `.borrow`,
`once`/`unique` -> `.unique`) and that `selectPolicy` / `produceAuto` select
`.zeroRc` vs `.plainRc` in a single front-end pass. -/
def verifyContractsAndPolicy : IO Unit := do
  let input ← Fixtures.source "reverseList"
  let cfg := ReplayIO.config "reverseList"
  let p ← IO.ofExcept ((Recheck.RcReplay.produceWith cfg input).mapError (·.message))
  let (cert, artifact) ← IO.ofExcept ((Recheck.RcReplay.produce cfg input).mapError (·.message))
  unless cert.toText == p.cert.toText do
    throw (IO.userError "single-pass produceWith and produce certificates differ")
  let some rootFun := p.front.fir.exports.head? |
    throw (IO.userError "reverseList: missing exported FIR function")
  let some (_, rootCId) := p.front.src.roots.head? |
    throw (IO.userError "reverseList: missing Src root")
  unless p.own.funParamModes rootFun == [.shared, .shared] do
    throw (IO.userError s!"reverseList unannotated param modes: {repr (p.own.funParamModes rootFun)}")
  let rec setPiContracts : List Ixon.V3.BinderMode → Src.Term → Src.Term
    | c :: cs, .pi b dom cod => .pi { b with mode := { b.mode with input := c } } dom (setPiContracts cs cod)
    | _, t => t
  let contracts : List Ixon.V3.BinderMode :=
    [ .borrowed,
      .unique ]
  let some rootEntry := p.front.src.entry? rootCId |
    throw (IO.userError "reverseList: missing Src root entry")
  let annotatedDecl := match rootEntry.decl with
    | .defn k s lvls ty val => .defn k s lvls (setPiContracts contracts ty) val
    | d => d
  let annotatedSrc : Src.Program :=
    { p.front.src with
      consts := p.front.src.consts.insert rootCId { rootEntry with decl := annotatedDecl } }
  let canonicalOwn := Own.Plain.Program.canonicalForSrc p.front.src p.front.fir
  let contractOwn := Own.Plain.Program.canonicalForSrc annotatedSrc p.front.fir
  unless contractOwn.funParamModes rootFun == [.borrow, .unique] do
    throw (IO.userError
      s!"canonicalForSrc did not map borrowed/unique contracts: got {repr (contractOwn.funParamModes rootFun)}")
  unless contractOwn.funParamSigs rootFun ==
      [ { mode := .borrowed false, kind := .shared, rep := .tobj },
        { mode := .owned, kind := .unique true, rep := .tobj } ] do
    throw (IO.userError
      s!"canonicalForSrc PSigs mismatch: got {repr (contractOwn.funParamSigs rootFun)}")
  unless Own.Plain.bodyMapEq contractOwn.bodies canonicalOwn.bodies do
    throw (IO.userError "canonicalForSrc bodies differ from canonical bodies")
  let (wantBodies, wantBorrows, wantUniqs) := Own.Plain.Live.liveMapFull p.front.fir
  unless Own.Plain.bodyMapEq p.own.bodies wantBodies do
    throw (IO.userError "produceWith did not emit liveness/FBIP ownership bodies")
  unless Own.Plain.checkOwned p.front.fir p.own.bodies wantBorrows wantUniqs do
    throw (IO.userError "produceWith liveness/FBIP bodies failed checkOwned")
  let pol ← IO.ofExcept ((Recheck.RcReplay.selectPolicy cfg input).mapError (·.message))
  unless pol == .plainRc do
    throw (IO.userError s!"reverseList selectPolicy expected .plainRc, got {repr pol}")
  match ← IO.ofExcept ((Recheck.RcReplay.produceAuto cfg input).mapError (·.message)) with
  | .plainRc autoCert autoArt _ =>
    unless autoCert.toText == cert.toText && autoArt.backend.object == artifact.backend.object do
      throw (IO.userError "produceAuto (.plainRc) differs from produce")
  | .zeroRc .. =>
    throw (IO.userError "reverseList produceAuto unexpectedly selected .zeroRc")
  | .immortal _ _ _ reason =>
    throw (IO.userError s!"reverseList produceAuto fell back to .immortal: {reason.render}")
  let gcdBytes ← IO.FS.readBinFile "fixtures/ixon-v4/bench-k1/gcd.ixe"
  let gcdEqs ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/ixon-v4/bench-k1/gcd.equations.json"))
  let gcdInput ← IO.ofExcept ((Recheck.ingress gcdBytes gcdEqs ["entry"]).mapError (·.message))
  let gcdCfg : Recheck.Config := { names := ["gcd"] }
  let gcdPol ← IO.ofExcept ((Recheck.RcReplay.selectPolicy gcdCfg gcdInput).mapError (·.message))
  unless gcdPol == .zeroRc do
    throw (IO.userError s!"gcd selectPolicy expected .zeroRc, got {repr gcdPol}")
  match ← IO.ofExcept ((Recheck.RcReplay.produceAuto gcdCfg gcdInput).mapError (·.message)) with
  | .zeroRc zeroCert zeroArt _ =>
    let (wantCert, wantArt) ← IO.ofExcept ((Recheck.compileInput gcdCfg gcdInput).mapError (·.message))
    unless zeroCert.toText == wantCert.toText && zeroArt.object == wantArt.object do
      throw (IO.userError "gcd produceAuto (.zeroRc) differs from Recheck.compileInput")
  | .plainRc .. | .immortal .. =>
    throw (IO.userError "gcd produceAuto did not select .zeroRc")
  IO.println "PASS contract-aware canonicalForSrc (.borrow/.unique), selectPolicy, and single-pass produceAuto"

  -- M-4 regression: plain-RC cert produced with `allowRbp := true` MUST replay under
  -- both `RcReplay.run` and `RcReplay.runUnified` even when verifier passes `allowRbp := false`
  -- (and vice versa for `allowRbp := false` cert under `allowRbp := true` verifier)!
  let cfg14 : Recheck.Config := { cfg with env := { allowRbp := true } }
  let cfg13 : Recheck.Config := { cfg with env := { allowRbp := false } }
  let (cert14, art14) ← IO.ofExcept ((Recheck.RcReplay.produce cfg14 input).mapError (·.message))
  unless cert14.base.allowRbp == true do
    throw (IO.userError "M-4: expected produce with allowRbp=true to record cert.base.allowRbp=true")
  let art14From13 ← IO.ofExcept ((Recheck.RcReplay.run cfg13 input.program cert14).mapError (·.message))
  unless art14From13.backend.object == art14.backend.object do
    throw (IO.userError "M-4: RcReplay.run under cfg.env.allowRbp=false diverged on allowRbp=true cert")
  let art14UniFrom13 ← IO.ofExcept ((Recheck.RcReplay.runUnified cfg13 input.program cert14).mapError (·.message))
  unless art14UniFrom13.backend.object == art14.backend.object do
    throw (IO.userError "M-4: RcReplay.runUnified under cfg.env.allowRbp=false diverged on allowRbp=true cert")
  let (cert13, art13) ← IO.ofExcept ((Recheck.RcReplay.produce cfg13 input).mapError (·.message))
  unless cert13.base.allowRbp == false do
    throw (IO.userError "M-4: expected produce with allowRbp=false to record cert.base.allowRbp=false")
  let art13From14 ← IO.ofExcept ((Recheck.RcReplay.runUnified cfg14 input.program cert13).mapError (·.message))
  unless art13From14.backend.object == art13.backend.object do
    throw (IO.userError "M-4: RcReplay.runUnified under cfg.env.allowRbp=true diverged on allowRbp=false cert")
  IO.println "PASS M-4: RcReplay.run and runUnified honor cert.base.allowRbp across cfg.env.allowRbp"

  -- M-1 regression: `DefAsserts.rcProcIds` branches on `front.fir.hasArrPrim` so read-only
  -- array helpers (`classFor`/`classWords`/`copy`/`size`/`get`/`wrapEmpty`/`wrapSize`/`wrapGet`)
  -- never collide with `isUniqueProc`/`reset*`/`reuse*` on array-using plain-RC programs!
  let arrFir : Fir.Program :=
    { art14.front.fir with
      funs := art14.front.fir.funs.insert 0
        { key := .const 0 [], params := [(0, .tobj)], vars := 2
          body := .bind 1 (.prim (.arr .size) [.var 0]) (.ret (.var 1)) }
      size := max art14.front.fir.size 1 }
  unless arrFir.hasArrPrim do
    throw (IO.userError "M-1 setup: synthetic arrFir must have hasArrPrim = true")
  let arrFront : Recheck.RcReplay.Front := { art14.front with fir := arrFir }
  let (arrRcProcs, arrAllocProcs) := Recheck.DefAsserts.rcProcIds arrFront
  let lay := arrFront.layout
  let arrBase := Cfg.Rc.ArrayNative.arrBase lay
  let nArrProcs := (Cfg.Rc.ArrayNative.arrayProcs lay {}).length
  unless nArrProcs == 126 do
    throw (IO.userError s!"M-1: expected 126 arrayProcs (+0..125), got {nArrProcs}")
  -- Exhaustively verify EVERY proc ID in `arrBase + 0 .. arrBase + 125`!
  let expectedClass (off : Nat) : Bool × Bool :=
    if off == 0 || off == 1 || off == 3 || off == 5 || off == 6 then (false, false)
    else if off == 2 || off == 13 then (false, true)
    else if off == 4 then (true, false)
    else if off < 15 then (true, true)
    else if off < 27 then
      let idx := off - 15
      if idx == 0 || idx == 2 || idx == 3 then (false, false) else (true, true)
    else if off < 67 then
      let rel := (off - 27) % 10
      if rel == 0 || rel == 6 then (false, true)
      else if rel == 1 || rel == 2 then (false, false)
      else (true, true)
    else if off < 107 then
      let rel := (off - 67) % 10
      if rel == 1 then (false, false)
      else if rel == 0 || rel == 6 then (false, true)
      else (true, true)
    else if off == 107 then (true, false)
    else if off < 112 then (false, false)
    else if off < 117 then (true, true)
    else if off == 117 then (false, false)
    else (false, true)
  for off in List.range nArrProcs do
    let pid := arrBase + off
    let got := (arrRcProcs.contains pid, arrAllocProcs.contains pid)
    let want := expectedClass off
    unless got == want do
      throw (IO.userError s!"M-1: arrBase+{off} (FunId {pid}) classified as {got}, expected {want}")
  IO.println s!"PASS M-1: DefAsserts.rcProcIds exhaustively verified across all {nArrProcs} ArrayNative FunIds (+0..{nArrProcs - 1})"

def run (args : List String) : IO Unit := do
  Fixtures.verify
  match args with
  | [] | ["--native"] =>
    verifyContractsAndPolicy
    IO.FS.withTempDir fun logs => do
      FreshIO.run logs
      OwnedIO.run (logs / "owned")
      ParamsIO.run
    NatCellsIO.run
  | ["fresh", logs] =>
    verifyContractsAndPolicy
    FreshIO.run logs
    OwnedIO.run (logs / "owned")
    ParamsIO.run
    NatCellsIO.run
  | ["nat-cells"] => NatCellsIO.run
  | [mode, phase, bundle, logs] =>
    IO.FS.createDirAll bundle
    IO.FS.createDirAll logs
    match mode, phase with
    | "codec", "write" => CodecIO.write bundle
    | "codec", "read" => CodecIO.read bundle logs
    | "replay", "write" => ReplayIO.write bundle
    | "replay", "read" => ReplayIO.read bundle logs
    | _, _ => throw (IO.userError "expected codec/replay write/read BUNDLE LOGDIR")
  | _ => throw (IO.userError "expected [--native], fresh LOGDIR, or codec/replay write/read BUNDLE LOGDIR")
  Fixtures.verify

private def expectedArrProcClass (off : Nat) : Bool × Bool :=
  if off == 0 || off == 1 || off == 3 || off == 5 || off == 6 then (false, false)
  else if off == 2 || off == 13 then (false, true)
  else if off == 4 then (true, false)
  else if off < 15 then (true, true)
  else if off < 27 then
    let idx := off - 15
    if idx == 0 || idx == 2 || idx == 3 then (false, false) else (true, true)
  else if off < 67 then
    let rel := (off - 27) % 10
    if rel == 0 || rel == 6 then (false, true)
    else if rel == 1 || rel == 2 then (false, false)
    else (true, true)
  else if off < 107 then
    let rel := (off - 67) % 10
    if rel == 1 then (false, false)
    else if rel == 0 || rel == 6 then (false, true)
    else (true, true)
  else if off == 107 then (true, false)
  else if off < 112 then (false, false)
  else if off < 117 then (true, true)
  else if off == 117 then (false, false)
  else (false, true)

-- Compile-time exhaustive `#guard` over all 126 `ArrayNative.arrayProcs` offsets (`+0..125`): lane D's
-- static drop (`+117`) is in neither list; the packed `replicate`/`extract` wrappers, `Ops.extract` and the
-- count-free push (`+118..125`, D3) allocate only.
#guard
  let lay : Cfg.Rc.Native.Layout := { sourceCount := 4, ctors := [] }
  let arrBase := Cfg.Rc.ArrayNative.arrBase lay
  let nArrProcs := (Cfg.Rc.ArrayNative.arrayProcs lay {}).length
  let (rcProcs, allocProcs) := Recheck.DefAsserts.arrayRcProcIds lay (arrBase + nArrProcs)
  nArrProcs == 126 &&
    (List.range nArrProcs).all fun off =>
      let pid := arrBase + off
      (rcProcs.contains pid, allocProcs.contains pid) == expectedArrProcClass off

end IxCCTests.Recheck.Rc
