import IxCC.Recheck.Split.Proof
import IxCC.Xv.Alloc.Driver
import IxCCTests.Recheck.Artifact
import IxCCTests.GuardRunner

/-!
# End-to-End Tests for Per-Function Split Back-Half Rechecker (`Recheck.Split`)

Verifies:
1. Exact equality of `backHalfSplit` / `backHalfSplitMemo` against the monolithic
   back-half pipeline (`Select → Validate → Alloc.applyProgram → Backend.lay`) on
   multi-function LIR programs (both laid-out x86 and final ELF object bytes).
2. Exact error equality (stage, code, message, and stage-ordering under multi-fault
   tampering) on 6 tampered negative certificate cases:
   - selection failure (unsupported 64-bit address displacement),
   - corrupted per-function allocation certificate,
   - truncated and over-length allocation lists,
   - corrupted and truncated frame layouts,
   - multi-fault stage ordering (frame error in fn 1 + alloc error in fn 9 → alloc fn 9),
   - corrupted block layout order.
3. Content-addressed shallow-key cache reuse (`FuncMemo`):
   - 15/16 cache hits (1 miss) when 1 function in a 16-function program changes,
   - 16/16 cache hits (0 misses) when independent functions are reordered (proving
     position-independence of `FuncKey`),
   - 16/16 cache hits (0 misses) on unchanged replay,
   - cache isolation when `env.allowRbp` changes.
4. Full end-to-end `Recheck.runSplit` / `Recheck.runSplitMemo` vs `Recheck.run` on
   real `Src.Program` + `Recheck.Cert` fixtures (positive + tampered certificates)
   and measured incremental speedup on an 80-function program (`IxCCTests.Recheck.SplitTests.main : IO Unit`).
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Recheck.SplitTests

open IxCC IxCC.Lir IxCC.Recheck IxCC.Recheck.Split

/-! ## Synthetic multi-function LIR builder & monolithic oracle -/

/-- Monolithic reference back-half pipeline matching `backHalfSplit_eq`. -/
private def monolithicBackHalf (lir : Lir.Program) (alloc : List Xv.Alloc.Output)
    (frames : List Xv.Stacking.FrameLayout) (order : X86.Layout.Order)
    (reps : FunId → Option (List Xv.Stacking.ArgRep)) (env : Xv.Xl.Env)
    (onBackendErr : Backend.Error → Err) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let xv ← (Xv.Select.select lir).mapError Err.ofSelect
  (Xv.Validate.program env xv alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg : Backend.Config :=
    { layouts := some frames, order := some order, reps, provenance := default, env }
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError onBackendErr
  pure (xv, xl, stacked, program, exports)

/-- Build a non-trivial leaf helper function `k` with a counted loop and arithmetic
parametrized by seed `salt`, so changing `salt` changes only that function's code. -/
private def mkHelperFunc (idx : Nat) (salt : UInt64) (rounds : Nat := 12) : Lir.Func :=
  -- params: v0 (input), v1 (count)
  -- block 0: initialize accumulator and jump to loop header (block 1)
  -- block 1 (params v2=acc, v3=rem): branch rem == 0 -> block 3 else block 2
  -- block 2: straight-line arithmetic chain of length `rounds`, decrement rem, jump to block 1
  -- block 3: return acc
  let stepStmts : List Lir.Stmt :=
    (List.range rounds).flatMap fun r =>
      let prev := if r == 0 then 2 else 10 + (r - 1) * 3 + 2
      let a := 10 + r * 3
      let b := a + 1
      let c := a + 2
      let k1 : Word := salt + UInt64.ofNat (r * 17 + idx + 3)
      let k2 : Word := UInt64.ofNat ((r % 7) + 1)
      [ .assign a (.bin .add .w64 (.v prev) (.imm k1))
      , .assign b (.bin .xor .w64 (.v a) (.v 0))
      , .assign c (.bin .add .w64 (.v b) (.imm k2)) ]
  let finalAcc : VReg := if rounds == 0 then 2 else 10 + (rounds - 1) * 3 + 2
  let decReg : VReg := 10 + rounds * 3
  let b0 : Lir.Block :=
    { params := []
      body := #[.assign 4 (.bin .xor .w64 (.v 0) (.imm (salt + UInt64.ofNat idx)))]
      term := .jump { target := 1, args := [.v 4, .v 1] } }
  let b1 : Lir.Block :=
    { params := [2, 3]
      body := #[]
      term := .br .eq .w64 (.v 3) (.imm 0) { target := 3, args := [] } { target := 2, args := [] } }
  let b2 : Lir.Block :=
    { params := []
      body := (stepStmts ++ [Lir.Stmt.assign decReg (.bin .sub .w64 (.v 3) (.imm 1))]).toArray
      term := .jump { target := 1, args := [.v finalAcc, .v decReg] } }
  let b3 : Lir.Block :=
    { params := []
      body := #[]
      term := .ret [.v 2] }
  { name := s!"helper_{idx}"
    params := [0, 1]
    results := 1
    blocks := #[b0, b1, b2, b3]
    conv := .internal }

/-- Build an exported `main` function calling helper `0` and helper `lastIdx` (if present). -/
private def mkMainFunc (numHelpers : Nat) : Lir.Func :=
  if numHelpers == 0 then
    { name := "main"
      params := [0]
      results := 1
      blocks := #[{ params := [], body := #[], term := .ret [.v 0] }]
      conv := .sysvExport "cx_main" }
  else
    let last := numHelpers - 1
    { name := "main"
      params := [0]
      results := 1
      blocks := #[
        { params := []
          body := #[
            .assign 1 (.arg (.imm 4)),
            .call [2] 0 [.v 0, .v 1],
            .call [3] last [.v 2, .v 1],
            .assign 4 (.bin .add .w64 (.v 2) (.v 3))
          ]
          term := .ret [.v 4] }]
      conv := .sysvExport "cx_main" }

/-- Build a multi-function LIR program with `numHelpers` helpers (`0..numHelpers-1`)
and exported `main` at index `numHelpers`. -/
private def mkMultiProg (numHelpers : Nat) (salts : List UInt64) (rounds : Nat := 12) : Lir.Program :=
  let helpers := (List.range numHelpers).map fun i =>
    mkHelperFunc i (salts.getD i (UInt64.ofNat (100 + i * 31))) rounds
  { funcs := (helpers ++ [mkMainFunc numHelpers]).toArray, main := numHelpers }

/-- Produce valid back-half certificate slices `(alloc, frames, order)` for `lir` under `env`. -/
private def produceBackCert (lir : Lir.Program) (env : Xv.Xl.Env := {})
    (reps : FunId → Option (List Xv.Stacking.ArgRep) := fun _ => none) :
    Option (List Xv.Alloc.Output × List Xv.Stacking.FrameLayout × X86.Layout.Order) :=
  match Xv.Select.select lir with
  | .error _ => none
  | .ok xv =>
      match Xv.Alloc.run env xv with
      | .error _ => none
      | .ok allocRes =>
          let xl := allocRes.program
          let frames := Xv.Stacking.produce xl
          match Xv.Stacking.run xl frames reps env with
          | .error _ => none
          | .ok stacked =>
              let tunnelled := X86.Layout.tunnel stacked.program
              let order := X86.Layout.Order.produce tunnelled stacked.shape
              some (allocRes.outs, frames, order)

/-- Exact observable comparison of two back-half outcomes (both `.ok` and `.error`). -/
private def sameBackResult :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) →
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) → Bool
  | .error e1, .error e2 => e1 == e2
  | .ok (xv1, xl1, st1, p1, ex1), .ok (xv2, xl2, st2, p2, ex2) =>
      xv1 == xv2 &&
      xl1 == xl2 &&
      st1.program == st2.program &&
      st1.exports == st2.exports &&
      p1 == p2 &&
      ex1 == ex2
  | _, _ => false

/-- Check ELF bytes from `Backend.finish` also match identically. -/
private def finishBytes (main : FunId)
    (r : Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId))) : Except Err (List UInt8) := do
  let (_, _, stacked, program, exports) ← r
  let art ← (Backend.finish main stacked program exports default).mapError Split.ofBackendClean
  pure art.object.data.toList

private def sameExceptBytes : Except Err (List UInt8) → Except Err (List UInt8) → Bool
  | .ok b1, .ok b2 => b1 == b2
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

/-! ## Compile-time `#guard` suite (16-function positive, tampered, incremental, reorder) -/

private def reps16 : FunId → Option (List Xv.Stacking.ArgRep) :=
  fun g => if g == 15 then some [.word] else none

private def prog16 : Lir.Program := mkMultiProg 15 [] 8

-- 1. Positive exact equality (unmemoized + cold memo + ELF bytes)
private def _guard_1 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, order) =>
      let mono := monolithicBackHalf prog16 alloc frames order reps16 {} Split.ofBackendClean
      let split := backHalfSplit prog16 alloc frames order reps16 {} Split.ofBackendClean
      let (memoRes, memo1) :=
        backHalfSplitMemo FuncMemo.empty prog16 alloc frames order reps16 {} Split.ofBackendClean
      mono.isOk &&
      sameBackResult split mono &&
      sameBackResult memoRes mono &&
      sameExceptBytes (finishBytes prog16.main split) (finishBytes prog16.main mono) &&
      memo1.hits == 0 &&
      memo1.misses == 16 &&
      memo1.entryCount == 16

-- 2a. Tampered negative control: selection error (out-of-range 32-bit displacement in fn 5)
private def _guard_2 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, order) =>
      let badFunc : Lir.Func :=
        { name := "bad_sel"
          params := [0]
          results := 1
          blocks := #[
            { params := []
              body := #[.assign 1 (.load .w64 .zero { base := some (.v 0), disp := 5000000000 })]
              term := .ret [.v 1] }]
          conv := .internal }
      let badProg : Lir.Program := { prog16 with funcs := prog16.funcs.set! 5 badFunc }
      let mono := monolithicBackHalf badProg alloc frames order reps16 {} Split.ofBackendClean
      let split := backHalfSplit badProg alloc frames order reps16 {} Split.ofBackendClean
      match mono, split with
      | .error e1, .error e2 => e1 == e2 && e1.stage == .select
      | _, _ => false

-- 2b. Tampered negative control: corrupted allocation certificate in fn 4
private def _guard_3 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, order) =>
      let badAlloc := alloc.zipIdx.map fun (o, i) =>
        if i == 4 then { o with blocks := [] } else o
      let mono := monolithicBackHalf prog16 badAlloc frames order reps16 {} Split.ofBackendClean
      let split := backHalfSplit prog16 badAlloc frames order reps16 {} Split.ofBackendClean
      match mono, split with
      | .error e1, .error e2 => e1 == e2 && e1.stage == .alloc
      | _, _ => false

-- 2c. Tampered negative control: truncated & over-length allocation lists
private def _guard_4 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, order) =>
      let shortAlloc := alloc.take 6
      let longAlloc := alloc ++ [alloc.headD { blocks := [], numSlots := 0 }]
      let mShort := monolithicBackHalf prog16 shortAlloc frames order reps16 {} Split.ofBackendClean
      let sShort := backHalfSplit prog16 shortAlloc frames order reps16 {} Split.ofBackendClean
      let mLong := monolithicBackHalf prog16 longAlloc frames order reps16 {} Split.ofBackendClean
      let sLong := backHalfSplit prog16 longAlloc frames order reps16 {} Split.ofBackendClean
      sameBackResult sShort mShort &&
      sameBackResult sLong mLong &&
      (match sShort, sLong with
       | .error e1, .error e2 => e1.stage == .alloc && e2.stage == .alloc
       | _, _ => false)

-- 2d. Tampered negative control: corrupted frame layout in fn 3 + truncated frames
private def _guard_5 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, order) =>
      let badFrames := frames.zipIdx.map fun (fl, i) =>
        if i == 3 then { fl with size := fl.size + 1 } else fl
      let shortFrames := frames.take 6
      let mBad := monolithicBackHalf prog16 alloc badFrames order reps16 {} Split.ofBackendClean
      let sBad := backHalfSplit prog16 alloc badFrames order reps16 {} Split.ofBackendClean
      let mShort := monolithicBackHalf prog16 alloc shortFrames order reps16 {} Split.ofBackendClean
      let sShort := backHalfSplit prog16 alloc shortFrames order reps16 {} Split.ofBackendClean
      sameBackResult sBad mBad &&
      sameBackResult sShort mShort &&
      (match sBad, sShort with
       | .error e1, .error e2 => e1.code == "stacking.layout" && e2.code == "stacking.layouts"
       | _, _ => false)

-- 2e. Multi-fault stage-ordering control: tamper fn 1's frame layout AND fn 9's allocation.
-- Both monolithic and split must fail at `.alloc` (fn 9), never `.stacking` (fn 1).
private def _guard_6 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, order) =>
      let badFrames := frames.zipIdx.map fun (fl, i) =>
        if i == 1 then { fl with size := fl.size + 1 } else fl
      let badAlloc := alloc.zipIdx.map fun (o, i) =>
        if i == 9 then { o with blocks := [] } else o
      let mono := monolithicBackHalf prog16 badAlloc badFrames order reps16 {} Split.ofBackendClean
      let split := backHalfSplit prog16 badAlloc badFrames order reps16 {} Split.ofBackendClean
      match mono, split with
      | .error e1, .error e2 => e1 == e2 && e1.stage == .alloc && e1.code == "alloc.shape"
      | _, _ => false

-- 2f. Tampered negative control: corrupted block layout order
private def _guard_7 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc, frames, _order) =>
      let mono := monolithicBackHalf prog16 alloc frames [] reps16 {} Split.ofBackendClean
      let split := backHalfSplit prog16 alloc frames [] reps16 {} Split.ofBackendClean
      match mono, split with
      | .error e1, .error e2 => e1 == e2 && e1.stage == .layout
      | _, _ => false

-- 3. Incremental 1-function edit cache reuse: 15 hits / 1 miss across 16 functions!
private def _guard_8 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc1, frames1, order1) =>
      let (_, memo1) :=
        backHalfSplitMemo FuncMemo.empty prog16 alloc1 frames1 order1 reps16 {} Split.ofBackendClean
      -- Edit ONLY helper function 7 (change its salt from default to 999999)
      let editedFunc7 := mkHelperFunc 7 999999 8
      let prog16Edited : Lir.Program := { prog16 with funcs := prog16.funcs.set! 7 editedFunc7 }
      match produceBackCert prog16Edited {} reps16 with
      | none => false
      | some (alloc2, frames2, order2) =>
          let (res2, memo2) :=
            backHalfSplitMemo memo1.resetStats prog16Edited alloc2 frames2 order2 reps16 {}
              Split.ofBackendClean
          let mono2 :=
            monolithicBackHalf prog16Edited alloc2 frames2 order2 reps16 {} Split.ofBackendClean
          res2.isOk &&
          sameBackResult res2 mono2 &&
          memo2.hits == 15 &&
          memo2.misses == 1 &&
          memo2.entryCount == 17

-- 4. Position-independence: swapping helper 2 and helper 11 yields 16/16 cache hits (0 misses)!
private def _guard_9 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc1, frames1, order1) =>
      let (_, memo1) :=
        backHalfSplitMemo FuncMemo.empty prog16 alloc1 frames1 order1 reps16 {} Split.ofBackendClean
      let f2 := prog16.funcs[2]!
      let f11 := prog16.funcs[11]!
      let swappedProg : Lir.Program :=
        { prog16 with funcs := (prog16.funcs.set! 2 f11).set! 11 f2 }
      match produceBackCert swappedProg {} reps16 with
      | none => false
      | some (allocS, framesS, orderS) =>
          let (resS, memoS) :=
            backHalfSplitMemo memo1.resetStats swappedProg allocS framesS orderS reps16 {}
              Split.ofBackendClean
          let monoS :=
            monolithicBackHalf swappedProg allocS framesS orderS reps16 {} Split.ofBackendClean
          resS.isOk &&
          sameBackResult resS monoS &&
          memoS.hits == 16 &&
          memoS.misses == 0

-- 5. Full warm replay (16 hits / 0 misses) + `allowRbp` cache isolation (0 hits / 16 misses)
private def _guard_10 (_ : Unit) : Bool :=
  match produceBackCert prog16 {} reps16 with
  | none => false
  | some (alloc1, frames1, order1) =>
      let (_, memo1) :=
        backHalfSplitMemo FuncMemo.empty prog16 alloc1 frames1 order1 reps16 {} Split.ofBackendClean
      let (resWarm, memoWarm) :=
        backHalfSplitMemo memo1.resetStats prog16 alloc1 frames1 order1 reps16 {} Split.ofBackendClean
      let envRbp : Xv.Xl.Env := { allowRbp := true }
      let (resRbp, memoRbp) :=
        backHalfSplitMemo memoWarm.resetStats prog16 alloc1 frames1 order1 reps16 envRbp
          Split.ofBackendClean
      let monoRbp :=
        monolithicBackHalf prog16 alloc1 frames1 order1 reps16 envRbp Split.ofBackendClean
      resWarm.isOk &&
      memoWarm.hits == 16 &&
      memoWarm.misses == 0 &&
      sameBackResult resRbp monoRbp &&
      memoRbp.hits == 0 &&
      memoRbp.misses == 16

/-! ## Exported theorem API sanity checks -/

example (cfg : Config) (P : Src.Program) (c : Cert) :
    runSplit cfg P c = Recheck.run cfg P c :=
  runSplit_eq cfg P c

example (cfg : Config) (P : Src.Program) (c : Cert) :
    (runSplitMemo FuncMemo.empty cfg P c).1 = Recheck.run cfg P c :=
  runSplitMemo_eq FuncMemo.empty_valid cfg P c

example (cfg : Config) (P : Src.Program) (cert : OptReplay.OptReplayCert) :
    runOptSplit cfg P cert = OptReplay.runOpt cfg P cert :=
  runOptSplit_eq cfg P cert

example (cfg : Config) (P : Src.Program) (cert : OptReplay.RcOptReplayCert) :
    runOptRcSplit cfg P cert = OptReplay.runOptRc cfg P cert :=
  runOptRcSplit_eq cfg P cert

example (cfg : Config) (P : Src.Program) (c : RcReplay.Cert) :
    runRcUnifiedSplit cfg P c = RcReplay.runUnified cfg P c :=
  runRcUnifiedSplit_eq cfg P c

/-! ## Executable end-to-end & incremental speedup test runner -/

private def assertTrue (cond : Bool) (msg : String) : IO Unit := do
  if !cond then throw (IO.userError s!"SplitTests FAIL: {msg}")

/-- Test `Recheck.runSplit` and `Recheck.runSplitMemo` end-to-end against `Recheck.run`
on committed `Src.Program` fixtures (positive + tampered negative certificates). -/
private def testEndToEndFixtures : IO Unit := do
  let mut memo := FuncMemo.empty
  let mut checked := 0
  for (name, modName) in IxCCTests.Recheck.Artifact.artifacts do
    let x ← IxCCTests.Recheck.Artifact.load name modName
    let mono := Recheck.run x.cfg x.program x.cert
    let split := Recheck.Split.runSplit x.cfg x.program x.cert
    let (memoRes, memo1) := Recheck.Split.runSplitMemo memo x.cfg x.program x.cert
    memo := memo1
    match mono, split, memoRes with
    | .ok a1, .ok a2, .ok a3 =>
        assertTrue (a1.bytes == a2.bytes) s!"{name}: runSplit bytes differ from run"
        assertTrue (a1.bytes == a3.bytes) s!"{name}: runSplitMemo bytes differ from run"
    | _, _, _ =>
        throw (IO.userError s!"SplitTests FAIL: {name}: positive recheck did not succeed")
    -- Re-run same fixture on warm cache: 100% cache hit rate (0 misses)
    let (warmRes, memoWarm) := Recheck.Split.runSplitMemo memo.resetStats x.cfg x.program x.cert
    assertTrue (memoWarm.misses == 0 && memoWarm.hits > 0)
      s!"{name}: expected warm replay 0 misses / >0 hits, got hits={memoWarm.hits} misses={memoWarm.misses}"
    match mono, warmRes with
    | .ok a1, .ok a4 =>
        assertTrue (a1.bytes == a4.bytes) s!"{name}: warm runSplitMemo bytes differ"
    | _, _ => throw (IO.userError s!"SplitTests FAIL: {name}: warm replay failed")
    -- Tampered negative certificates on real Src.Program:
    -- (1) truncated alloc
    let cBadAlloc : Cert := { x.cert with alloc := x.cert.alloc.take (x.cert.alloc.length - 1) }
    match Recheck.run x.cfg x.program cBadAlloc, Recheck.Split.runSplit x.cfg x.program cBadAlloc with
    | .error e1, .error e2 =>
        assertTrue (e1 == e2) s!"{name}: tampered alloc error mismatch"
    | _, _ => throw (IO.userError s!"SplitTests FAIL: {name}: tampered alloc accepted")
    -- (2) corrupted frame layout
    let cBadFrames : Cert :=
      { x.cert with frames := x.cert.frames.map fun fl => { fl with size := fl.size + 1 } }
    match Recheck.run x.cfg x.program cBadFrames, Recheck.Split.runSplit x.cfg x.program cBadFrames with
    | .error e1, .error e2 =>
        assertTrue (e1 == e2) s!"{name}: tampered frames error mismatch"
    | _, _ => throw (IO.userError s!"SplitTests FAIL: {name}: tampered frames accepted")
    -- (3) corrupted order
    let cBadOrder : Cert := { x.cert with order := [] }
    match Recheck.run x.cfg x.program cBadOrder, Recheck.Split.runSplit x.cfg x.program cBadOrder with
    | .error e1, .error e2 =>
        assertTrue (e1 == e2) s!"{name}: tampered order error mismatch"
    | _, _ => throw (IO.userError s!"SplitTests FAIL: {name}: tampered order accepted")
    checked := checked + 1
  IO.println s!"  end-to-end Src.Program fixtures: {checked}/{checked} positive + 3x tampered negative PASS"

/-- Evaluate a pure thunk strictly between two monotonic timestamps (preventing
LCNF floating/hoisting across `IO.monoNanosNow`). -/
@[noinline]
private def timePure {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let ref ← IO.mkRef f
  let t0 ← IO.monoNanosNow
  let g ← ref.get
  let r := g ()
  let outRef ← IO.mkRef r
  let _ ← outRef.get
  let t1 ← IO.monoNanosNow
  pure (r, t1 - t0)

private def fmtRatio (num den : Nat) : String :=
  let pct := (num * 100) / max den 1
  let whole := pct / 100
  let frac := pct % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr}x"

/-- Measure incremental back-half recheck speedup on an 80-function program when
1 function changes (79 cache hits, 1 miss). -/
private def testIncrementalSpeedup : IO Unit := do
  let nHelpers := 79
  let nTotal := nHelpers + 1
  let reps : FunId → Option (List Xv.Stacking.ArgRep) :=
    fun g => if g == nHelpers then some [.word] else none
  let prog := mkMultiProg nHelpers [] 24
  let some (alloc1, frames1, order1) := produceBackCert prog {} reps
    | throw (IO.userError "SplitTests FAIL: failed to produce 80-function certificate")
  -- Cold pass: populate FuncMemo (0 hits, 80 misses)
  let ((coldRes, memo1), coldNs) ← timePure fun () =>
    backHalfSplitMemo FuncMemo.empty prog alloc1 frames1 order1 reps {} Split.ofBackendClean
  assertTrue coldRes.isOk "80-function cold backHalfSplitMemo failed"
  assertTrue (memo1.hits == 0 && memo1.misses == nTotal)
    s!"expected cold 0 hits / {nTotal} misses, got {memo1.hits}/{memo1.misses}"
  -- Edit ONLY function 40
  let editedFunc := mkHelperFunc 40 777777 24
  let progEdited : Lir.Program := { prog with funcs := prog.funcs.set! 40 editedFunc }
  let some (alloc2, frames2, order2) := produceBackCert progEdited {} reps
    | throw (IO.userError "SplitTests FAIL: failed to produce edited 80-function certificate")
  -- Measure cold uncached recheck on edited program vs warm incremental memoized recheck
  let (uncachedRes, uncachedNs) ← timePure fun () =>
    backHalfSplit progEdited alloc2 frames2 order2 reps {} Split.ofBackendClean
  let ((incRes, memo2), incNs) ← timePure fun () =>
    backHalfSplitMemo memo1.resetStats progEdited alloc2 frames2 order2 reps {} Split.ofBackendClean
  assertTrue (incRes.isOk && sameBackResult incRes uncachedRes)
    "80-function incremental result differs from uncached split"
  assertTrue (memo2.hits == nHelpers && memo2.misses == 1)
    s!"expected incremental {nHelpers} hits / 1 miss, got {memo2.hits}/{memo2.misses}"
  -- Also time per-function check phase (`checkAllUnits` vs `checkAllUnitsMemo`) directly
  let inputs2 := zipFuncInputs progEdited.funcs.toList alloc2 frames2
  let (unitsUncached, unitsUncachedNs) ← timePure fun () =>
    checkAllUnits {} inputs2
  let ((unitsInc, memo3), unitsIncNs) ← timePure fun () =>
    checkAllUnitsMemo memo1.resetStats {} inputs2
  assertTrue (unitsUncached.length == nTotal && unitsInc.length == nTotal)
    "unit count mismatch"
  assertTrue (memo3.hits == nHelpers && memo3.misses == 1)
    s!"expected units {nHelpers} hits / 1 miss, got {memo3.hits}/{memo3.misses}"
  assertTrue (unitsIncNs < unitsUncachedNs)
    s!"expected per-function incremental speedup, got inc={unitsIncNs}ns >= uncached={unitsUncachedNs}ns"
  assertTrue (incNs < uncachedNs)
    s!"expected full back-half incremental speedup, got inc={incNs}ns >= uncached={uncachedNs}ns"
  IO.println s!"  80-fn incremental (79 hits / 1 miss): cold={coldNs / 1000000}ms, uncached={uncachedNs / 1000000}ms, warm={incNs / 1000000}ms ({fmtRatio uncachedNs incNs} full back-half speedup; {fmtRatio unitsUncachedNs unitsIncNs} per-function check speedup)"

def main : IO Unit := do
  IO.println "SplitTests: running end-to-end & incremental cache tests..."
  testEndToEndFixtures
  testIncrementalSpeedup
  IO.println "SplitTests: ALL PASSED"


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Recheck.SplitTests"
  r.check "L185" (_guard_1 ())
  r.check "L202" (_guard_2 ())
  r.check "L223" (_guard_3 ())
  r.check "L236" (_guard_4 ())
  r.check "L253" (_guard_5 ())
  r.check "L272" (_guard_6 ())
  r.check "L287" (_guard_7 ())
  r.check "L298" (_guard_8 ())
  r.check "L322" (_guard_9 ())
  r.check "L346" (_guard_10 ())
  r.finish

end IxCCTests.Recheck.SplitTests
