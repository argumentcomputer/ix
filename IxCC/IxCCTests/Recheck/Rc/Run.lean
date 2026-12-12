import IxCC.Recheck.DefAsserts
import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.BigNatReplayCore
import IxCC.Rt.BigNat.Link
import IxCC.VerifySound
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
    throw (IO.userError "produceWith did not emit FBIP liveness ownership bodies")
  unless Own.Plain.checkOwned p.front.fir p.own.bodies wantBorrows wantUniqs do
    throw (IO.userError "produceWith FBIP liveness bodies failed checkOwned")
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
  -- `RcReplay.runUnified` even when verifier passes `allowRbp := false`
  -- (and vice versa for `allowRbp := false` cert under `allowRbp := true` verifier)!
  let cfg14 : Recheck.Config := { cfg with env := { allowRbp := true } }
  let cfg13 : Recheck.Config := { cfg with env := { allowRbp := false } }
  let (cert14, art14) ← IO.ofExcept ((Recheck.RcReplay.produce cfg14 input).mapError (·.message))
  unless cert14.base.allowRbp == true do
    throw (IO.userError "M-4: expected produce with allowRbp=true to record cert.base.allowRbp=true")
  let art14UniFrom13 ← IO.ofExcept ((Recheck.RcReplay.runUnified cfg13 input.program cert14).mapError (·.message))
  unless art14UniFrom13.backend.object == art14.backend.object do
    throw (IO.userError "M-4: RcReplay.runUnified under cfg.env.allowRbp=false diverged on allowRbp=true cert")
  let (cert13, art13) ← IO.ofExcept ((Recheck.RcReplay.produce cfg13 input).mapError (·.message))
  unless cert13.base.allowRbp == false do
    throw (IO.userError "M-4: expected produce with allowRbp=false to record cert.base.allowRbp=false")
  let art13From14 ← IO.ofExcept ((Recheck.RcReplay.runUnified cfg14 input.program cert13).mapError (·.message))
  unless art13From14.backend.object == art13.backend.object do
    throw (IO.userError "M-4: RcReplay.runUnified under cfg.env.allowRbp=true diverged on allowRbp=false cert")
  IO.println "PASS M-4: RcReplay.runUnified honours cert.base.allowRbp across cfg.env.allowRbp"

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

  -- `DefAsserts.rcProcIds` follows the lowering, not `hasArrPrim`: reverseList has no array
  -- primitive and is lowered by `ArrayPublic.lower`, so its RC/allocation procedures are the
  -- array numbering's (`isUniqueProc` there is the read-only `arrBase + 0`, the real
  -- `isUnique`/`reset`/`reuse` sit at `arrReuseBase`), and `@[no_rc]`/`@[no_alloc]` on its root
  -- are refused on the plain `--rc on` route.
  let revFront := art14.front
  unless !revFront.fir.hasArrPrim && revFront.usesArrLowering do
    throw (IO.userError "dispatch setup: reverseList must be array-free and array-lowered")
  unless Recheck.DefAsserts.rcProcIds revFront ==
      Recheck.DefAsserts.arrayRcProcIds revFront.layout revFront.drop do
    throw (IO.userError "dispatch: rcProcIds of an array-lowered array-free front is not the array numbering")
  let (revRc, revAlloc) := Recheck.DefAsserts.rcProcIds revFront
  let revLay := revFront.layout
  unless revRc.contains (Cfg.Rc.ArrayNative.arrIsUniqueProc revLay) &&
      !revRc.contains (Cfg.Rc.ArrayNative.arrBase revLay) &&
      !revAlloc.contains (Cfg.Rc.ArrayNative.arrBase revLay) do
    throw (IO.userError "dispatch: array-lowered isUnique/classFor misclassified")
  let ctx14 := Recheck.DefAsserts.ctxOfRcArtifact art14 cert14.base.frames
  unless ctx14.countCfg.isSome do
    throw (IO.userError "dispatch: array-lowered front must be checked against the elided count view")
  let rootOnly (a : _root_.Ixon.DefAsserts) : Src.NatMap _root_.Ixon.DefAsserts :=
    Src.NatMap.insert .leaf rootCId a
  match Recheck.DefAsserts.check ctx14 (rootOnly { alloc := .noRc, boundedStack := false }) none,
      Recheck.DefAsserts.check ctx14 (rootOnly { alloc := .noAlloc, boundedStack := false }) none with
  | .error e1, .error e2 =>
    unless e1.code == "assert.no_rc" && e2.code == "assert.no_alloc" do
      throw (IO.userError s!"dispatch: expected assert.no_rc / assert.no_alloc, got {e1.code} / {e2.code}")
  | _, _ => throw (IO.userError "dispatch: @[no_rc]/@[no_alloc] on reverseList accepted on --rc on")
  IO.println "PASS DefAsserts dispatch follows usesArrLowering on an array-free array-lowered program"

  -- P0 #2 regression: `@[no_rc]` under `--rc on --opt` (`OptReplay.checkRcOptWithReading`) MUST
  -- reject both (a) a real plain-RC `--opt` root carrying `@[no_rc]` and (b) an `@[no_rc]` caller
  -- calling a small leaf helper whose zero-call inlined RC `inc` gets inlined by `Lir.Opt.run`
  -- (erasing the call edge `f → g` in `art.optLir`).
  let optCert ← IO.ofExcept ((Recheck.OptReplay.produceOptRc cfg14 input).mapError (·.message))
  let optArt ← IO.ofExcept ((Recheck.OptReplay.runOptRc cfg14 input.program optCert).mapError (·.message))
  let noRcOnly : _root_.Ixon.DefAsserts := { alloc := .noRc, boundedStack := false }
  let patchRd (rd : Src.KernelFront.Reading) (src : Src.Program) (cid : Src.CId)
      (da : _root_.Ixon.DefAsserts) : Src.KernelFront.Reading :=
    let sources' := rd.sources.modify cid fun rs =>
      let info' := match rs.constant.info with
        | .defn d => .defn { d with asserts := da }
        | .muts ms =>
          match src.cref cid with
          | .member _ idx =>
            .muts (ms.modify idx fun
              | .defn d => .defn { d with asserts := da }
              | m => m)
          | _ => .muts ms
        | other => other
      { rs with constant := { rs.constant with info := info' } }
    { rd with sources := sources' }
  let rdNoRc := patchRd input.kernel.rd input.program rootCId noRcOnly
  match Recheck.OptReplay.checkRcOptWithReading rdNoRc optArt optCert with
  | .error e =>
    unless e.code == "assert.no_rc" do
      throw (IO.userError s!"P0 #2: expected assert.no_rc on --rc on --opt reverseList, got {e.code}: {e.message}")
  | .ok () =>
    throw (IO.userError "P0 #2: checkRcOptWithReading bypassed @[no_rc] on plain-RC --opt reverseList!")
  -- Exact inlined-inc helper bypass scenario: `f` (FunId 0, `@[no_rc]`) tail-calls `g` (FunId 1),
  -- where `g` performs a 0-call inlined RC `inc` (`.store .w32 [v0+4] v2`) and `Lir.Opt.run`
  -- inlines `g` into `f`, erasing call edge `0 → 1` in `optLir`.
  let callerFn : Lir.Func :=
    { name := "f_no_rc", params := [0], results := 1, conv := .sysvExport "f_no_rc",
      blocks := #[{ term := .tail 1 [.v 0] }] }
  let helperIncFn : Lir.Func :=
    { name := "g_inline_inc", params := [0], results := 1,
      blocks := #[
        { term := .br .tnz .w64 (.v 0) (.imm 1) { target := 4 } { target := 1 } },
        { body := #[.assign 1 (.load .w32 .zero { base := some (.v 0), index := none, disp := 4 })],
          term := .br .slt .w32 (.v 1) (.imm 0) { target := 4 } { target := 2 } },
        { body := #[.assign 2 (.bin .add .w32 (.v 1) (.imm 1))],
          term := .br .eq .w32 (.v 2) (.imm 0) { target := 3 } { target := 5 } },
        { term := .fail .heap, cold := true },
        { term := .ret [.v 0] },
        { body := #[.store .w32 { base := some (.v 0), index := none, disp := 4 } (.v 2)],
          term := .jump { target := 4 } }
      ] }
  let preProg : Lir.Program := ({ funcs := #[callerFn, helperIncFn], main := 0 } : Lir.Program).splitCriticalEdges
  let postProg : Lir.Program := Lir.Opt.run preProg
  unless (Recheck.DefAsserts.computeReach preProg 0).map (·.contains 1) == some true do
    throw (IO.userError "P0 #2 setup: pre-opt program must contain call edge 0 -> 1")
  unless Recheck.DefAsserts.computeReach postProg 0 == some [0] do
    throw (IO.userError "P0 #2 setup: Lir.Opt.run must inline helper 1 into caller 0 (erasing edge 0 -> 1)")
  let synCfg : Cfg.Program :=
    { funs := Src.NatMap.empty
        |>.insert 0 { key := .const rootCId [], sig := default, blocks := [{ body := [], term := .ret (.var 0) }] }
        |>.insert 1 { key := .const (rootCId + 1) [], sig := default, blocks := [{ body := [], term := .ret (.var 0) }] }
      size := 2, exports := [0], ctors := [], known := {} }
  let synFront : Recheck.RcReplay.Front :=
    { optArt.front with
      cfg := { base := synCfg, actions := .leaf }
      lowered := { optArt.front.lowered with program := preProg } }
  let synArt : Recheck.OptReplay.RcOptArtifact :=
    { optArt with front := synFront, optLir := postProg }
  let synCert : Recheck.OptReplay.RcOptReplayCert :=
    { optCert with
      rc := { optCert.rc with
        base := { optCert.rc.base with
          frames := [{ size := 16, slotOff := [], saveOff := [], outArgs := 0 },
                     { size := 16, slotOff := [], saveOff := [], outArgs := 0 }] } } }
  match Recheck.OptReplay.checkRcOptWithReading rdNoRc synArt synCert with
  | .error e =>
    unless e.code == "assert.no_rc" do
      throw (IO.userError s!"P0 #2: expected assert.no_rc on inlined-inc helper, got {e.code}: {e.message}")
  | .ok () =>
    throw (IO.userError "P0 #2: checkRcOptWithReading bypassed @[no_rc] via inlined RC inc helper!")
  IO.println "PASS P0 #2: checkRcOptWithReading rejects @[no_rc] calling inlined-inc helper under --rc on --opt"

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

-- Compile-time `#guard` negative controls for P0 #2 (`DefAsserts.stmtWritesRcHeader`,
-- `stmtWritesRcHeaderSlot`, `lirHasInlineRcStore`, `lirHasRcHeaderStore` across hot and cold blocks, immortal-header exclusion, and
-- `Lir.Opt.run` inlining a zero-call RC `inc` helper into an `@[no_rc]` caller).
#guard
  let hotRcStore : Lir.Stmt := .store .w32 { base := some (.v 0), index := none, disp := 4 } (.v 2)
  let fastDecStore : Lir.Stmt := .store .w32 { base := some (.v 0), index := none, disp := 4 } (.imm 1)
  let immortalInit : Lir.Stmt :=
    .store .w32 { base := some (.v 0), index := none, disp := 4 } (.imm (UInt64.ofNat Rt.immortalRc))
  let fieldStore : Lir.Stmt := .store .w64 { base := some (.v 0), index := none, disp := 8 } (.v 2)
  let fnHot : Lir.Func :=
    { name := "hot", params := [0, 2], results := 1,
      blocks := #[{ body := #[hotRcStore], term := .ret [.v 0], cold := false }] }
  let fnCold : Lir.Func :=
    { name := "cold", params := [0, 2], results := 1,
      blocks := #[{ body := #[hotRcStore], term := .ret [.v 0], cold := true }] }
  let fnImm : Lir.Func :=
    { name := "imm", params := [0], results := 1,
      blocks := #[{ body := #[immortalInit, fieldStore], term := .ret [.v 0] }] }
  Recheck.DefAsserts.stmtWritesRcHeaderSlot hotRcStore &&
  Recheck.DefAsserts.stmtWritesRcHeaderSlot fastDecStore &&
  !Recheck.DefAsserts.stmtWritesRcHeaderSlot immortalInit &&
  !Recheck.DefAsserts.stmtWritesRcHeaderSlot fieldStore &&
  Recheck.DefAsserts.stmtWritesRcHeader hotRcStore &&
  !Recheck.DefAsserts.stmtWritesRcHeader fastDecStore &&
  !Recheck.DefAsserts.stmtWritesRcHeader immortalInit &&
  !Recheck.DefAsserts.stmtWritesRcHeader fieldStore &&
  Recheck.DefAsserts.lirHasInlineRcStore fnHot &&
  Recheck.DefAsserts.lirHasInlineRcStore fnCold &&
  !Recheck.DefAsserts.lirHasInlineRcStore fnImm &&
  Recheck.DefAsserts.lirHasRcHeaderStore fnHot &&
  Recheck.DefAsserts.lirHasRcHeaderStore fnCold &&
  !Recheck.DefAsserts.lirHasRcHeaderStore fnImm

#guard
  let callerFn : Lir.Func :=
    { name := "f_no_rc", params := [0], results := 1, conv := .sysvExport "f_no_rc",
      blocks := #[{ term := .tail 1 [.v 0] }] }
  let helperIncFn : Lir.Func :=
    { name := "g_inline_inc", params := [0], results := 1,
      blocks := #[
        { term := .br .tnz .w64 (.v 0) (.imm 1) { target := 4 } { target := 1 } },
        { body := #[.assign 1 (.load .w32 .zero { base := some (.v 0), index := none, disp := 4 })],
          term := .br .slt .w32 (.v 1) (.imm 0) { target := 4 } { target := 2 } },
        { body := #[.assign 2 (.bin .add .w32 (.v 1) (.imm 1))],
          term := .br .eq .w32 (.v 2) (.imm 0) { target := 3 } { target := 5 } },
        { term := .fail .heap, cold := true },
        { term := .ret [.v 0] },
        { body := #[.store .w32 { base := some (.v 0), index := none, disp := 4 } (.v 2)],
          term := .jump { target := 4 } }
      ] }
  let preProg : Lir.Program := ({ funcs := #[callerFn, helperIncFn], main := 0 } : Lir.Program).splitCriticalEdges
  let postProg : Lir.Program := Lir.Opt.run preProg
  let cfg : Cfg.Program :=
    { funs := Src.NatMap.empty
        |>.insert 0 { key := .const 10 [], sig := default, blocks := [{ body := [], term := .ret (.var 0) }] }
        |>.insert 1 { key := .const 11 [], sig := default, blocks := [{ body := [], term := .ret (.var 0) }] }
      size := 2, exports := [0], ctors := [], known := {} }
  let frames : List Xv.Stacking.FrameLayout :=
    [{ size := 16, slotOff := [], saveOff := [], outArgs := 0 },
     { size := 16, slotOff := [], saveOff := [], outArgs := 0 }]
  let asserts : Src.NatMap _root_.Ixon.DefAsserts :=
    Src.NatMap.empty.insert 10 { alloc := .noRc, boundedStack := false }
  let preCtx : Recheck.DefAsserts.CheckCtx :=
    { cfg, rcActions := some .leaf, rcProcs := [], lir := preProg, frames }
  let postCtx : Recheck.DefAsserts.CheckCtx :=
    { cfg, rcActions := some .leaf, rcProcs := [], lir := postProg, frames }
  -- 1. Confirm Lir.Opt.run really inlined helper 1 into caller 0 (erasing edge 0 -> 1).
  let edgeErased :=
    (Recheck.DefAsserts.computeReach preProg 0).map (·.contains 1) == some true &&
    Recheck.DefAsserts.computeReach postProg 0 == some [0]
  -- 2. Confirm BOTH pre-opt and post-opt DefAsserts.check reject @[no_rc] with assert.no_rc.
  let preRejected := match Recheck.DefAsserts.check preCtx asserts none with
    | .error e => e.code == "assert.no_rc"
    | .ok () => false
  let postRejected := match Recheck.DefAsserts.check postCtx asserts none with
    | .error e => e.code == "assert.no_rc"
    | .ok () => false
  -- 3. Confirm zero-RC / BigNat (rcActions := none, rcProcs := []) has NO false positive on
  --    non-RC `[lp + 4] := 1` limb-header init (review-2h-1 P1 #4).
  let limbInitFn : Lir.Func :=
    { name := "bignat_limb_init", params := [0], results := 1,
      blocks := #[{ body := #[.store .w32 { base := some (.v 0), index := none, disp := 4 } (.imm 1)],
                    term := .ret [.v 0] }] }
  let limbProg : Lir.Program := { funcs := #[limbInitFn], main := 0 }
  let limbNoFalsePos := !Recheck.DefAsserts.funcHasRc cfg none [] limbProg 0
  edgeErased && preRejected && postRejected && limbNoFalsePos

-- Compile-time `#guard` negative & positive controls for Round 2:
-- 1. P1 #4a: shape+SSA-valid bogus BigNat lib rewrite (`add → sub`) is REJECTED by
--    `Rt.BigNat.validateLibFuncRewrite`, `applyLibPassValidated`, and `BigNatReplay.validateBigNatLibOpt`.
#guard
  let fnOk : Lir.Func :=
    { name := "lib_add", params := [0, 1], results := 1,
      blocks := #[{ body := #[.assign 2 (.bin .add .w64 (.v 0) (.v 1))],
                    term := .ret [.v 2] }] }
  let fnBogus : Lir.Func :=
    { name := "lib_add", params := [0, 1], results := 1,
      blocks := #[{ body := #[.assign 2 (.bin .sub .w64 (.v 0) (.v 1))],
                    term := .ret [.v 2] }] }
  let pOk : Lir.Program := { funcs := #[fnOk], main := 0 }
  let pBogus : Lir.Program := { funcs := #[fnBogus], main := 0 }
  pBogus.wellFormed &&
  !Rt.BigNat.validateLibFuncRewrite fnOk fnBogus &&
  Rt.BigNat.applyLibPassValidated 1 pOk (fun _ => fnBogus) == pOk &&
  !(Recheck.BigNatReplay.validateBigNatLibOpt pOk pBogus).isOk

-- 2. P1 #4b: injecting a hoisted `.fail .natOverflow` guard (accepted by `checkOptCert` alone via
--    `isFailEdge` / `Refines.resource`) is REJECTED by `BigNatReplay.validateBigNatLibOpt` with `bignat.no_ovf`.
#guard
  let fnOk : Lir.Func :=
    { name := "lib_add", params := [0, 1], results := 1,
      blocks := #[
        { term := .jump { target := 1 } },
        { body := #[.assign 2 (.bin .add .w64 (.v 0) (.v 1))],
          term := .ret [.v 2] }
      ] }
  let fnOvf : Lir.Func :=
    { name := "lib_add", params := [0, 1], results := 1,
      blocks := #[
        { term := .br .eq .w64 (.v 0) (.imm 0) { target := 2 } { target := 1 } },
        { body := #[.assign 2 (.bin .add .w64 (.v 0) (.v 1))],
          term := .ret [.v 2] },
        { term := .fail .natOverflow, cold := true }
      ] }
  let pOk : Lir.Program := { funcs := #[fnOk], main := 0 }
  let pOvf : Lir.Program := { funcs := #[fnOvf], main := 0 }
  (Recheck.OptReplay.checkOptCert pOk pOvf none).isOk &&
  match Recheck.BigNatReplay.validateBigNatLibOpt pOk pOvf with
  | .error e => e.code == "bignat.no_ovf"
  | .ok _ => false

-- 3. P1 #4c: valid simplification + cold marking is ACCEPTED by `validateLibFuncRewrite`,
--    `applyLibPassValidated`, and `BigNatReplay.validateBigNatLibOpt`.
#guard
  let fnColdSrc : Lir.Func :=
    { name := "lib_cold", params := [0, 1], results := 1,
      blocks := #[
        { term := .br .ult .w64 (.v 0) (.v 1) { target := 1 } { target := 2 } },
        { body := #[.assign 2 (.bin .add .w64 (.v 0) (.imm 0))], term := .ret [.v 2] },
        { term := .ret [.v 1], cold := false }
      ] }
  let fnColdValid : Lir.Func :=
    { name := "lib_cold", params := [0, 1], results := 1,
      blocks := #[
        { term := .br .ult .w64 (.v 0) (.v 1) { target := 1 } { target := 2 } },
        { term := .ret [.v 0] },
        { term := .ret [.v 1], cold := true }
      ] }
  let pColdSrc : Lir.Program := { funcs := #[fnColdSrc], main := 0 }
  let pColdValid : Lir.Program := { funcs := #[fnColdValid], main := 0 }
  Rt.BigNat.validateLibFuncRewrite fnColdSrc fnColdValid &&
  Rt.BigNat.applyLibPassValidated 1 pColdSrc (fun _ => fnColdValid) == pColdValid &&
  (Recheck.BigNatReplay.validateBigNatLibOpt pColdSrc pColdValid).isOk

-- 4. P0 #2 (`BigNatReplayCore.checkBigNatWithReading` pre/post `DefAsserts` check):
--    pre-opt `DefAsserts.check` catches an allocating helper even if post-opt drops the call edge.
#guard
  let bnCaller : Lir.Func :=
    { name := "bn_f", params := [0], results := 1, blocks := #[{ term := .tail 1 [.v 0] }] }
  let bnCalleeAlloc : Lir.Func :=
    { name := "bn_g", params := [0], results := 1,
      blocks := #[
        { term := .br .eq .w64 (.v 0) (.imm 0) { target := 1 } { target := 2 } },
        { term := .fail .heap, cold := true },
        { term := .ret [.v 0] }
      ] }
  let bnCallerClean : Lir.Func :=
    { name := "bn_f", params := [0], results := 1, blocks := #[{ term := .ret [.v 0] }] }
  let bnPre : Lir.Program := { funcs := #[bnCaller, bnCalleeAlloc], main := 0 }
  let bnPost : Lir.Program := { funcs := #[bnCallerClean, bnCalleeAlloc], main := 0 }
  let bnCfg : Cfg.Program :=
    { funs := Src.NatMap.empty
        |>.insert 0 { key := .const 20 [], sig := default, blocks := [{ body := [], term := .ret (.var 0) }] }
        |>.insert 1 { key := .const 21 [], sig := default, blocks := [{ body := [], term := .ret (.var 0) }] }
      size := 2, exports := [0], ctors := [], known := {} }
  let bnFrames : List Xv.Stacking.FrameLayout :=
    [{ size := 16, slotOff := [], saveOff := [], outArgs := 0 },
     { size := 16, slotOff := [], saveOff := [], outArgs := 0 }]
  let bnAsserts : Src.NatMap _root_.Ixon.DefAsserts :=
    Src.NatMap.empty.insert 20 { alloc := .noAlloc, boundedStack := false }
  let bnPreRejected := match Recheck.DefAsserts.check { cfg := bnCfg, lir := bnPre, frames := bnFrames } bnAsserts none with
    | .error e => e.code == "assert.no_alloc"
    | .ok () => false
  let bnPostWouldPassAlone :=
    (Recheck.DefAsserts.check { cfg := bnCfg, lir := bnPost, frames := bnFrames } bnAsserts none).isOk
  bnPreRejected && bnPostWouldPassAlone

-- 5. G21 / D-X2 (`SrcShape.rcDataRootOk` on `Recheck.RcReplay.Front`):
--    verifies that `SrcShape.rcDataRootOk` checks `Nat` roots at exact arity AND checks enum roots
--    against the RC front's actual `treeViewOf` (accepting when `anf.ctors` exposes the ctors
--    and rejecting when `treeViewOf` cannot read back an enum constructor).
#guard
  let natTy : Src.Term := .const 1 []
  let enumTy : Src.Term := .const 2 []
  let natEntry : Src.ConstEntry :=
    { ref := default, addr := default,
      decl := .defn .defn .safe 0 (.pi default natTy natTy) (.natLit 0) }
  let enumIndEntry : Src.ConstEntry :=
    { ref := default, addr := default,
      decl := .induct true 0 0 0 (.sort .zero) [3, 4] }
  let ctor3Entry : Src.ConstEntry :=
    { ref := default, addr := default,
      decl := .ctor true 0 2 0 0 0 enumTy }
  let ctor4Entry : Src.ConstEntry :=
    { ref := default, addr := default,
      decl := .ctor true 0 2 1 0 0 enumTy }
  let enumRootEntry : Src.ConstEntry :=
    { ref := default, addr := default,
      decl := .defn .defn .safe 0 enumTy (.const 3 []) }
  let srcProg : Src.Program :=
    { consts := Src.NatMap.empty
        |>.insert 2 enumIndEntry
        |>.insert 3 ctor3Entry
        |>.insert 4 ctor4Entry
        |>.insert 10 natEntry
        |>.insert 11 enumRootEntry
      size := 12
      roots := [(default, 10), (default, 11)]
      known := { nat := some 1, bool := some 2 } }
  let anfOk : Anf.Program :=
    { (default : Anf.Program) with
      ctors := [{ key := .src 3, tag := 0, arity := 0 }, { key := .src 4, tag := 1, arity := 0 }] }
  let rcFrontOk : Recheck.RcReplay.Front :=
    { src := srcProg, checked := default, lam := default, anf := anfOk,
      fir := default, own := { source := default, bodies := .leaf },
      cfg := { base := default, actions := .leaf }, lowered := default, drop := 0 }
  let rcFrontBadView : Recheck.RcReplay.Front :=
    { rcFrontOk with anf := default }
  let scNat : SrcShape.Cert :=
    { insts := [(10, [], .fn .nat .nat)], enums := [], datas := [], lets := [], words := [] }
  let scEnum : SrcShape.Cert :=
    { insts := [(11, [], .enum 2)], enums := [(2, [3, 4])], datas := [], lets := [], words := [] }
  IxCC.SrcShape.rcDataRootOk rcFrontOk scNat 0 1 &&
  !IxCC.SrcShape.rcDataRootOk rcFrontOk scNat 0 2 &&
  IxCC.SrcShape.rcDataRootOk rcFrontOk scEnum 1 0 &&
  !IxCC.SrcShape.rcDataRootOk rcFrontBadView scEnum 1 0

end IxCCTests.Recheck.Rc
