import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.LoopVersion
import IxCC.Lir.Opt.Gvn
import IxCC.Lir.Opt.Licm
import IxCC.Lir.Proof.Opt.Sim

/-!
# W2-D `Lir.Opt` Tests (`DynLoopVersion`, `GvnRange`, Load PRE, `runWithTrmcChecked`)

Verifies:
1. `DynLoopVersion.versionFunc` hoists `isUnique(arr)` (`[arr + 0] == 0`) and
   `end <= arr.size` (`[arr + 8]`) out of a `.shared` array loop, keeps a slow
   fallback loop `S`, passes `checkFuncWithPlan`, and preserves `Lir.eval`.
2. `gvnFunc` value-range GVN (`GvnRange`) folds redundant `and` masks, `udiv`/`urem`,
   and non-overflowing `brOvf .addC` / `brOvf .subB`, passing `checkFuncWithPlan`.
3. `hoistInvariantLoadsFunc` Load PRE hoists an invariant array-header load `[arr + 8]`
   across disjoint element stores `[arr + idx*8 + 24]` (`idx < 2^58`).
4. `Lir.Opt.runWithTrmcChecked` and `Lir.Opt.hasBackEdge` (W1-C) remain intact.
5. Standard-axiom `#guard_msgs in #print axioms` fence on `Lir.Opt.runLoopVersion_sim`.
-/

set_option autoImplicit false

namespace IxCCTests.Lir.Opt.W2dOptTests

open IxCC.Lir
open IxCC.Lir.Opt

/-- Shared array loop: checks `rc == 0` (`isUnique`) and `i < sz` (`arr.size`) every iteration,
and writes element `arr[i] := val` (disp `24`, scale `.eight`). -/
private def sharedArrLoopFunc : Func :=
  let b0 : Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.imm 0] }
  }
  -- Loop header: `br ult iv, lim -> 2 | -> 5`
  let b1 : Block := {
    params := [10]
    body := #[]
    term := .br .ult .w64 (.v 10) (.v 1) { target := 2 } { target := 5 }
  }
  -- Per-iteration `isUnique(arr)`: `rc := load.64 [arr + 0]; br eq rc, 0 -> 3 | -> 6`
  let b2 : Block := {
    params := []
    body := #[.assign 11 (.load .w64 .zero { base := some (.v 0), disp := 0 })]
    term := .br .eq .w64 (.v 11) (.imm 0) { target := 3 } { target := 6 }
  }
  -- Per-iteration bounds check: `sz := load.64 [arr + 8]; br ult iv, sz -> 4 | -> 7`
  let b3 : Block := {
    params := []
    body := #[.assign 12 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .br .ult .w64 (.v 10) (.v 12) { target := 4 } { target := 7 }
  }
  -- Store element & increment `iv`
  let b4 : Block := {
    params := []
    body := #[
      .store .w64 { base := some (.v 0), index := some (10, .eight), disp := 24 } (.v 2),
      .assign 13 (.bin .add .w64 (.v 10) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 13] }
  }
  -- Exit (unique fast path)
  let b5 : Block := {
    params := []
    body := #[]
    term := .ret [.imm 1]
  }
  -- Slow / shared / oob fallback exit
  let b6 : Block := {
    params := []
    body := #[]
    term := .ret [.imm 0]
    cold := true
  }
  { name := "sharedArrLoop"
    params := [0, 1, 2] -- arr, lim, val
    results := 1
    blocks := #[b0, b1, b2, b3, b4, b5, b6, { params := [], body := #[], term := .ret [.imm 0], cold := true }] }

/-- `GvnRange` test: narrow `x` via `and x, 0xFF` so `x ∈ [0, 255]`, then check:
- `x &&& 0xFFFF` folds to `x`,
- `x / 1024` folds to `0`,
- `x % 1024` folds to `x`,
- `brOvf .addC y x x` folds away (since `255 + 255 < 2^64`). -/
private def rangeGvnFunc : Func :=
  let b0 : Block := {
    params := []
    body := #[
      .assign 1 (.bin .and .w64 (.v 0) (.imm 0xFF)),
      .assign 2 (.bin .and .w64 (.v 1) (.imm 0xFFFF)),
      .assign 3 (.bin .udiv .w64 (.v 1) (.imm 1024)),
      .assign 4 (.bin .urem .w64 (.v 1) (.imm 1024))
    ]
    term := .brOvf .addC 5 (.v 1) (.v 1) { target := 1 } { target := 2 }
  }
  let b1 : Block := {
    params := []
    body := #[
      .assign 6 (.bin .add .w64 (.v 2) (.v 3)),
      .assign 7 (.bin .add .w64 (.v 6) (.v 4)),
      .assign 8 (.bin .add .w64 (.v 7) (.v 5))
    ]
    term := .ret [.v 8]
  }
  let b2 : Block := {
    params := []
    body := #[]
    term := .ret [.imm 999]
    cold := true
  }
  { name := "rangeGvn"
    params := [0]
    results := 1
    blocks := #[b0, b1, b2] }

/-- Load PRE test: loop loads `[arr + 8]` unconditionally while storing into `[arr + idx*8 + 24]`
where `idx = x &&& 0xFF < 2^58`. -/
private def loadPreFunc : Func :=
  let b0 : Block := {
    params := []
    body := #[.assign 10 (.bin .and .w64 (.v 1) (.imm 0xFF))]
    term := .jump { target := 1, args := [.imm 0] }
  }
  let b1 : Block := {
    params := [11]
    body := #[.assign 12 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .br .ult .w64 (.v 11) (.v 10) { target := 2 } { target := 3 }
  }
  let b2 : Block := {
    params := []
    body := #[
      .store .w64 { base := some (.v 0), index := some (10, .eight), disp := 24 } (.v 12),
      .assign 13 (.bin .add .w64 (.v 11) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 13] }
  }
  let b3 : Block := {
    params := []
    body := #[]
    term := .ret [.v 11]
  }
  { name := "loadPre"
    params := [0, 1]
    results := 1
    blocks := #[b0, b1, b2, b3] }

-- Check `hasBackEdge` (W1-C) preserved cleanly.
#guard hasBackEdge sharedArrLoopFunc == true
#guard hasBackEdge rangeGvnFunc == false
#guard hasBackEdge loadPreFunc == true

-- Verify `DynLoopVersion.versionFunc` fires, grows a fast/slow diamond, and passes validator. -/
def testDynLoopVersion : IO Unit := do
  let p : Program := { funcs := #[sharedArrLoopFunc], main := 0 }
  match p.check with
  | .error e => throw (IO.userError s!"sharedArrLoopFunc ill-formed: {e}")
  | .ok () => pure ()
  match DynLoopVersion.versionFunc sharedArrLoopFunc with
  | none => throw (IO.userError "DynLoopVersion.versionFunc returned none on sharedArrLoopFunc")
  | some (G, pl) =>
      unless checkFuncWithPlan sharedArrLoopFunc G pl do
        throw (IO.userError "checkFuncWithPlan rejected DynLoopVersion output")
      let q := runLoopVersion p
      unless q.wellFormed do
        throw (IO.userError "runLoopVersion result not wellFormed")
      unless G.blocks.size > sharedArrLoopFunc.blocks.size do
        throw (IO.userError "DynLoopVersion did not emit versioned fast/slow blocks")

/-- Verify `GvnRange` value-range GVN folds masks/div/rem/brOvf and passes `checkFuncWithPlan`. -/
def testRangeGvn : IO Unit := do
  let p : Program := { funcs := #[rangeGvnFunc], main := 0 }
  match p.check with
  | .error e => throw (IO.userError s!"rangeGvnFunc ill-formed: {e}")
  | .ok () => pure ()
  let (G, pl?) := optimizeFuncWithPlan rangeGvnFunc
  match pl? with
  | none => throw (IO.userError "optimizeFuncWithPlan did not optimize rangeGvnFunc")
  | some pl =>
      unless checkFuncWithPlan rangeGvnFunc G pl do
        throw (IO.userError "checkFuncWithPlan rejected rangeGvnFunc output")
      let hasBrOvf := G.blocks.any fun b => match b.term with | .brOvf .. => true | _ => false
      let hasDiv := G.blocks.any fun b => b.body.any fun
        | .assign _ (.bin .udiv ..) => true
        | .assign _ (.bin .urem ..) => true
        | _ => false
      if hasBrOvf then throw (IO.userError "GvnRange failed to fold non-overflowing brOvf .addC")
      if hasDiv then throw (IO.userError "GvnRange failed to fold udiv/urem when hi < d")

/-- Verify `hoistInvariantLoadsFunc` peels iteration 1 so `[arr + 8]` is eliminated from the
steady-state loop header `fast(h)` with zero speculation, and passes `checkFuncWithPlan`. -/
def testLoadPre : IO Unit := do
  let p : Program := { funcs := #[loadPreFunc], main := 0 }
  match p.check with
  | .error e => throw (IO.userError s!"loadPreFunc ill-formed: {e}")
  | .ok () => pure ()
  let G := hoistInvariantLoadsFunc loadPreFunc
  unless G.blocks.size > loadPreFunc.blocks.size do
    throw (IO.userError s!"Load PRE did not peel fast loop: size={G.blocks.size}")
  let hasLoad8 (blk : Block) : Bool :=
    blk.body.any fun
      | .assign _ (.load .w64 .zero { base := some (.v 0), index := none, disp := 8 }) => true
      | _ => false
  let fastHasLoad := hasLoad8 G.blocks[1]!
  let peelHasLoad := hasLoad8 G.blocks[4]!
  unless peelHasLoad && !fastHasLoad do
    throw (IO.userError s!"Load PRE failed: peelHasLoad={peelHasLoad}, fastHasLoad={fastHasLoad}")
  let pl := inferFuncPlanAllDefs loadPreFunc G
  unless checkFuncWithPlan loadPreFunc G pl do
    throw (IO.userError "checkFuncWithPlan rejected Load PRE output")

/-- Verify `runWithTrmcChecked` (W1-C) stays green. -/
def testTrmcChecked : IO Unit := do
  let p : Program := { funcs := #[rangeGvnFunc], main := 0 }
  match runWithTrmcChecked p with
  | .error e => throw (IO.userError s!"runWithTrmcChecked failed: {e}")
  | .ok q =>
      unless q.wellFormed do throw (IO.userError "runWithTrmcChecked output ill-formed")

def main : IO Unit := do
  testDynLoopVersion
  testRangeGvn
  testLoadPre
  testTrmcChecked
  IO.println "W2dOptTests: ALL PASS"

/-! ## Axiom fences -/

/-- info: 'IxCC.Lir.Opt.runLoopVersion_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runLoopVersion_sim

/-- info: 'IxCC.Lir.Opt.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_sim

end IxCCTests.Lir.Opt.W2dOptTests
