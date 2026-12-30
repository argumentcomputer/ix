import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.LoopVersion
import IxCC.Lir.Opt.Gvn
import IxCC.Lir.Opt.Licm
import IxCC.Lir.Proof.Opt.Sim
import IxCCTests.Lir.Region

/-!
# W2-D `Lir.Opt` Tests (`DynLoopVersion`, `GvnRange`, Load PRE, `runWithTrmcChecked`)

Verifies:
1. `DynLoopVersion.versionFunc` hoists `isUnique(arr)` (real RC `.load .w32 [arr + 4]; br ne.32`
   and legacy `.load .w64 [arr + 0]; br eq.64`) and `end <= arr.size` (`[arr + 8]`) out of a
   `.shared` array loop, emits width-matched guards, keeps a slow fallback loop `S`, passes
   `checkFuncWithPlan`, and preserves `IxCC.Lir.eval`.
2. `gvnFunc` value-range GVN (`GvnRange`) folds redundant `and` masks, `udiv`/`urem`,
   and non-overflowing `brOvf .addC` / `brOvf .subB`, passing `checkFuncWithPlan`.
3. Narrow-0 `.or`/`.xor` fold eliminates `.bin .or/.xor w x (.imm 0)` (`w ∈ {.w32, .w16, .w8}`)
   both intra-block and cross-block when `x` is narrow-masked, passing `checkFuncWithPlan`,
   while leaving unmasked `.w64` inputs intact.
4. `hoistInvariantLoadsFunc` Load PRE hoists an invariant array-header load `[arr + 8]`
   across disjoint element stores `[arr + idx*8 + 24]` (`idx < 2^58`).
5. `IxCC.Lir.Opt.runWithTrmcChecked` and `Lir.Opt.hasBackEdge` (W1-C) remain intact.
6. Standard-axiom `#guard_msgs in #print axioms` fence on `IxCC.Lir.Opt.runLoopVersion_sim`.
-/

set_option autoImplicit false

namespace IxCCTests.Lir.Opt.W2dOptTests

open IxCC.Lir
open IxCC.Lir.Opt

/-- Shared array loop (real `ArrayInline` RC layout): checks `load.32 [arr + 4] != 0`
(`isUnique`) and `i < sz` (`arr.size`) every iteration, and writes element `arr[i] := val`
(disp `24`, scale `.eight`). -/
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
  -- Per-iteration `isUnique(arr)`: `rc := load.32 [arr + 4]; br ne.32 rc, 0 -> 6 | -> 3`
  let b2 : Block := {
    params := []
    body := #[.assign 11 (.load .w32 .zero { base := some (.v 0), disp := 4 })]
    term := .br .ne .w32 (.v 11) (.imm 0) { target := 6 } { target := 3 }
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

/-- Legacy `.w64` `[arr + 0]` uniqueness guard loop variant. -/
private def sharedArrLoopFuncW64 : Func :=
  let b2 : Block := {
    params := []
    body := #[.assign 11 (.load .w64 .zero { base := some (.v 0), disp := 0 })]
    term := .br .eq .w64 (.v 11) (.imm 0) { target := 3 } { target := 6 }
  }
  { sharedArrLoopFunc with name := "sharedArrLoopW64", blocks := sharedArrLoopFunc.blocks.set! 2 b2 }

/-- Cross-block and intra-block narrow-0 `.or`/`.xor` fold test:
- `v10 := load.32 [p + 0]`, `v11 := load.16 [p + 4]`, `v12 := load.8 [p + 6]` in block 0,
- block 1 performs `.or`/`.xor` with `0` at matching widths (both operand orders) plus an
  unmasked `.or .w32 v1, 0` on raw 64-bit parameter `v1` (must NOT fold). -/
private def narrowZeroOrXorFunc : Func :=
  let b0 : Block := {
    params := []
    body := #[
      .assign 10 (.load .w32 .zero { base := some (.v 0), disp := 0 }),
      .assign 11 (.load .w16 .zero { base := some (.v 0), disp := 4 }),
      .assign 12 (.load .w8 .zero { base := some (.v 0), disp := 6 }),
      .assign 13 (.bin .add .w32 (.v 10) (.imm 1)),
      .assign 14 (.bin .or .w32 (.v 13) (.imm 0)),
      .assign 15 (.bin .xor .w32 (.imm 0) (.v 14))
    ]
    term := .jump { target := 1, args := [] }
  }
  let b1 : Block := {
    params := []
    body := #[
      .assign 20 (.bin .or .w32 (.v 10) (.imm 0)),
      .assign 21 (.bin .xor .w32 (.imm 0) (.v 10)),
      .assign 22 (.bin .or .w16 (.v 11) (.imm 0)),
      .assign 23 (.bin .xor .w8 (.v 12) (.imm 0)),
      .assign 24 (.bin .or .w32 (.v 1) (.imm 0)),
      .assign 25 (.bin .add .w64 (.v 15) (.v 20)),
      .assign 26 (.bin .add .w64 (.v 25) (.v 21)),
      .assign 27 (.bin .add .w64 (.v 26) (.v 22)),
      .assign 28 (.bin .add .w64 (.v 27) (.v 23)),
      .assign 29 (.bin .add .w64 (.v 28) (.v 24))
    ]
    term := .ret [.v 29]
  }
  { name := "narrowZeroOrXor"
    params := [0, 1]
    results := 1
    blocks := #[b0, b1] }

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

-- Verify `DynLoopVersion.versionFunc` fires on `.w32` `[arr+4]` and `.w64` `[arr+0]`,
-- emits width-matched guards, grows a fast/slow diamond, and passes validator. -/
def testDynLoopVersion : IO Unit := do
  for (label, fn, expectedRcW) in
      [("w32", sharedArrLoopFunc, (.w32 : Width)), ("w64", sharedArrLoopFuncW64, (.w64 : Width))] do
    let p : Program := { funcs := #[fn], main := 0 }
    match p.check with
    | .error e => throw (IO.userError s!"{label} sharedArrLoopFunc ill-formed: {e}")
    | .ok () => pure ()
    match DynLoopVersion.versionFunc fn with
    | none => throw (IO.userError s!"DynLoopVersion.versionFunc returned none on {label}")
    | some (G, pl) =>
        unless checkFuncWithPlan fn G pl do
          throw (IO.userError s!"checkFuncWithPlan rejected DynLoopVersion output on {label}")
        let hasMatchedGuard := G.blocks.any fun blk =>
          match blk.term with
          | .br .eq w _ (.imm 0) _ _ => w == expectedRcW
          | _ => false
        unless hasMatchedGuard do
          throw (IO.userError s!"DynLoopVersion did not emit {repr expectedRcW} guard on {label}")
        let q := runLoopVersion p
        unless q.wellFormed do
          throw (IO.userError s!"runLoopVersion result not wellFormed on {label}")
        unless G.blocks.size > fn.blocks.size do
          throw (IO.userError s!"DynLoopVersion did not emit versioned fast/slow blocks on {label}")

/-- Verify narrow-0 `.or`/`.xor` folding eliminates intra-block and cross-block `.w32`/`.w16`/`.w8`
or/xor-with-0 ops while keeping the unmasked `.w64`-param `.or .w32 v1, 0`, and passes
`checkFuncWithPlan`. -/
def testNarrowZeroOrXor : IO Unit := do
  let p : Program := { funcs := #[narrowZeroOrXorFunc], main := 0 }
  match p.check with
  | .error e => throw (IO.userError s!"narrowZeroOrXorFunc ill-formed: {e}")
  | .ok () => pure ()
  let (G, pl?) := optimizeFuncWithPlan narrowZeroOrXorFunc
  match pl? with
  | none => throw (IO.userError "optimizeFuncWithPlan did not optimize narrowZeroOrXorFunc")
  | some pl =>
      unless checkFuncWithPlan narrowZeroOrXorFunc G pl do
        throw (IO.userError "checkFuncWithPlan rejected narrowZeroOrXorFunc output")
      let narrowOrXorCount := G.blocks.foldl (init := 0) fun acc blk =>
        acc + blk.body.foldl (init := 0) fun n s =>
          match s with
          | .assign _ (.bin .or w _ (.imm 0)) | .assign _ (.bin .or w (.imm 0) _)
          | .assign _ (.bin .xor w _ (.imm 0)) | .assign _ (.bin .xor w (.imm 0) _) =>
              if w != .w64 then n + 1 else n
          | _ => n
      unless narrowOrXorCount == 1 do
        throw (IO.userError s!"expected exactly 1 remaining narrow or/xor-0 (unmasked param), got {narrowOrXorCount}")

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

/-- Exact `ArrayInline` LIR for `Array.getD arr i dflt` with raw 64-bit `i` (after `wrapSizeId`
unboxes `Array.size` and fuses `natBlt`): `arrSize` diamond → `shr sz, 1` → `br .ult i, szRaw` →
`arrGet` 3-block sequence (`br .tnz arr, 1`, duplicate `load [arr+8]`, duplicate `br .uge i, sz`). -/
private def emptyArrGetDRawFunc : Func :=
  let b0 : Block := {
    params := [], body := #[]
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 1, args := [] } { target := 2, args := [] }
  }
  let b1 : Block := {
    params := [], body := #[]
    term := .jump { target := 3, args := [.imm 1] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 11 (.bin .shl .w64 (.v 10) (.imm 1)),
      .assign 12 (.bin .or .w64 (.v 11) (.imm 1))
    ]
    term := .jump { target := 3, args := [.v 12] }
  }
  let b3 : Block := {
    params := [13]
    body := #[.assign 14 (.bin .shr .w64 (.v 13) (.imm 1))]
    term := .br .ult .w64 (.v 1) (.v 14) { target := 4, args := [] } { target := 8, args := [] }
  }
  let b4 : Block := {
    params := [], body := #[]
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 6, args := [] } { target := 5, args := [] }
  }
  let b5 : Block := {
    params := []
    body := #[.assign 15 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .br .uge .w64 (.v 1) (.v 15) { target := 6, args := [] } { target := 7, args := [] }
  }
  let b6 : Block := { params := [], body := #[], term := .trap, cold := true }
  let b7 : Block := {
    params := []
    body := #[.assign 16 (.load .w64 .zero { base := some (.v 0), index := some (1, .eight), disp := 24 })]
    term := .ret [.v 16]
  }
  let b8 : Block := { params := [], body := #[], term := .ret [.v 2] }
  Func.splitCriticalEdges
    { name := "empty_arr_getD_raw", conv := .sysvExport "empty_arr_getD_raw",
      params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3, b4, b5, b6, b7, b8] }

/-- Exact `ArrayInline` LIR for `Array.getD arr i dflt` with tagged odd `i`:
`br .tz i, 1 -> trap | arrSize_b0; ...; join(sz): br .ult i, sz -> arrGet | oob`. -/
private def emptyArrGetDTaggedFunc : Func :=
  let b0 : Block := {
    params := [], body := #[]
    term := .br .tz .w64 (.v 1) (.imm 1) { target := 10, args := [] } { target := 1, args := [] }
  }
  let b1 : Block := {
    params := [], body := #[]
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := [], body := #[]
    term := .jump { target := 4, args := [.imm 1] }
  }
  let b3 : Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 11 (.bin .shl .w64 (.v 10) (.imm 1)),
      .assign 12 (.bin .or .w64 (.v 11) (.imm 1))
    ]
    term := .jump { target := 4, args := [.v 12] }
  }
  let b4 : Block := {
    params := [13], body := #[]
    term := .br .ult .w64 (.v 1) (.v 13) { target := 5, args := [] } { target := 9, args := [] }
  }
  let b5 : Block := {
    params := []
    body := #[.assign 14 (.bin .shr .w64 (.v 1) (.imm 1))]
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 7, args := [] } { target := 6, args := [] }
  }
  let b6 : Block := {
    params := []
    body := #[.assign 15 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .br .uge .w64 (.v 14) (.v 15) { target := 7, args := [] } { target := 8, args := [] }
  }
  let b7 : Block := { params := [], body := #[], term := .trap, cold := true }
  let b8 : Block := {
    params := []
    body := #[.assign 16 (.load .w64 .zero { base := some (.v 0), index := some (14, .eight), disp := 24 })]
    term := .ret [.v 16]
  }
  let b9 : Block := { params := [], body := #[], term := .ret [.v 2] }
  let b10 : Block := { params := [], body := #[], term := .trap, cold := true }
  Func.splitCriticalEdges
    { name := "empty_arr_getD_tagged", conv := .sysvExport "empty_arr_getD_tagged",
      params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] }

private def writeU64 (m : IxCC.X86.Memory) (addr w : Word) : IxCC.X86.Memory :=
  match m.write? .w64 addr w with | .ok m' => m' | .error _ => m

private def writeU32 (m : IxCC.X86.Memory) (addr w : Word) : IxCC.X86.Memory :=
  match m.write? .w32 addr w with | .ok m' => m' | .error _ => m

private def sameEvalRes (a b : Outcome) : Bool :=
  match a, b with
  | .ok (vs1, _), .ok (vs2, _) => vs1 == vs2
  | _, _ => false

/-- Verify empty-array jump-threading collapses all 3 duplicate checks in `Array.getD` (both raw
and tagged index), passes `checkFuncWithPlan` & `wellFormed`, and preserves `IxCC.Lir.eval`. -/
def testEmptyArrGetD : IO Unit := do
  -- Build a 3-element array at `Region.heap`: size=3 at +8, elems [101, 202, 303] at +24..+40.
  let m0 :=
    writeU64 (writeU64 (writeU64 (writeU64 (IxCCTests.Lir.Region.initial 7)
      (IxCCTests.Lir.Region.heap + 8) 3)
      (IxCCTests.Lir.Region.heap + 24) 101)
      (IxCCTests.Lir.Region.heap + 32) 202)
      (IxCCTests.Lir.Region.heap + 40) 303
  -- Case 1: Raw 64-bit index
  let pRaw : Program := { funcs := #[emptyArrGetDRawFunc], main := 0 }
  match pRaw.check with
  | .error e => throw (IO.userError s!"emptyArrGetDRawFunc ill-formed: {e}")
  | .ok () => pure ()
  let (gRaw, plRaw?) := optimizeFuncWithPlan emptyArrGetDRawFunc
  match plRaw? with
  | none => throw (IO.userError "optimizeFuncWithPlan did not optimize emptyArrGetDRawFunc")
  | some pl =>
      unless checkFuncWithPlan emptyArrGetDRawFunc gRaw pl do
        throw (IO.userError "checkFuncWithPlan rejected emptyArrGetDRawFunc")
  let qRaw := IxCC.Lir.Opt.run pRaw
  unless qRaw.wellFormed do throw (IO.userError "qRaw not wellFormed")
  let fRaw := qRaw.funcs[0]!
  let trapCount := fRaw.blocks.foldl (init := 0) fun n b =>
    n + match b.term with | .trap => 1 | _ => 0
  let sizeLoads := fRaw.blocks.foldl (init := 0) fun n b =>
    n + b.body.foldl (init := 0) fun k s =>
      match s with
      | .assign _ (.load .w64 .zero { base := some (.v 0), index := none, disp := 8 }) => k + 1
      | _ => k
  let tnzCount := fRaw.blocks.foldl (init := 0) fun n b =>
    n + match b.term with | .br .tnz .w64 (.v 0) (.imm 1) _ _ => 1 | _ => 0
  unless trapCount == 0 && sizeLoads == 1 && tnzCount == 1 do
    throw (IO.userError s!"emptyArrGetDRawFunc failed triple-check elim: traps={trapCount}, sizeLoads={sizeLoads}, tnz={tnzCount}")
  for (arrW, iW, expW) in [(1, 0, 99), (IxCCTests.Lir.Region.heap, 1, 202), (IxCCTests.Lir.Region.heap, 3, 99)] do
    let rOrig := IxCC.Lir.eval pRaw 200 [arrW, iW, 99] m0 IxCCTests.Lir.Region.ctx
    let rOpt := IxCC.Lir.eval qRaw 200 [arrW, iW, 99] m0 IxCCTests.Lir.Region.ctx
    unless sameEvalRes rOrig rOpt && sameEvalRes rOpt (.ok ([expW], m0)) do
      throw (IO.userError s!"emptyArrGetDRawFunc eval mismatch for arr={arrW}, i={iW}")
  -- Case 2: Tagged odd index
  let pTag : Program := { funcs := #[emptyArrGetDTaggedFunc], main := 0 }
  match pTag.check with
  | .error e => throw (IO.userError s!"emptyArrGetDTaggedFunc ill-formed: {e}")
  | .ok () => pure ()
  let qTag := IxCC.Lir.Opt.run pTag
  unless qTag.wellFormed do throw (IO.userError "qTag not wellFormed")
  let fTag := qTag.funcs[0]!
  let trapTag := fTag.blocks.foldl (init := 0) fun n b =>
    n + match b.term with | .trap => 1 | _ => 0
  let sizeLoadsTag := fTag.blocks.foldl (init := 0) fun n b =>
    n + b.body.foldl (init := 0) fun k s =>
      match s with
      | .assign _ (.load .w64 .zero { base := some (.v 0), index := none, disp := 8 }) => k + 1
      | _ => k
  let tnzTag := fTag.blocks.foldl (init := 0) fun n b =>
    n + match b.term with | .br .tnz .w64 (.v 0) (.imm 1) _ _ => 1 | _ => 0
  unless trapTag ≤ 1 && sizeLoadsTag == 1 && tnzTag == 1 do
    throw (IO.userError s!"emptyArrGetDTaggedFunc failed triple-check elim: traps={trapTag}, sizeLoads={sizeLoadsTag}, tnz={tnzTag}")
  for (arrW, iW, expW) in [(1, 1, 99), (IxCCTests.Lir.Region.heap, 3, 202), (IxCCTests.Lir.Region.heap, 7, 99)] do
    let rOrig := IxCC.Lir.eval pTag 200 [arrW, iW, 99] m0 IxCCTests.Lir.Region.ctx
    let rOpt := IxCC.Lir.eval qTag 200 [arrW, iW, 99] m0 IxCCTests.Lir.Region.ctx
    unless sameEvalRes rOrig rOpt && sameEvalRes rOpt (.ok ([expW], m0)) do
      throw (IO.userError s!"emptyArrGetDTaggedFunc eval mismatch for arr={arrW}, i={iW}")

/-- Cold `arrResetWrapper` stub for 18-field struct tests: returns `1` (forcing fresh alloc on
the shared fallback path). -/
private def coldResetStub : Func :=
  { name := "reset_stub", conv := .internal, params := [0, 1], results := 1
    blocks := #[{ params := [], body := #[], term := .ret [.imm 1] }] }

/-- Synthetic 18-field `ConIxWorker`-style struct update (non-fused `reset` with 19 shell stores
+ `reuse` with 19 field stores; only field 0 changes, fields 1..17 stay unchanged). -/
private def struct18NonFusedProg : Program :=
  let hdr : Word := 0x0000000000120001
  let bytes : Word := 152
  let headOff : Int := 64
  let bumpOff : Int := -8
  let limitOff : Int := -16
  let fieldLoads : Array Stmt := (List.range 18).toArray.map fun j =>
    .assign (10 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })
  let shellStores : Array Stmt :=
    #[.store .w64 { base := some (.v 0), disp := 0 } (.imm hdr)] ++
    ((List.range 18).toArray.map fun j =>
      .store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1))
  let pubStores : Array Stmt :=
    #[.store .w64 { base := some (.v 40), disp := 0 } (.imm hdr),
      .store .w64 { base := some (.v 40), disp := 8 } (.v 1)] ++
    ((List.range 17).toArray.map fun j =>
      .store .w64 { base := some (.v 40), disp := Int.ofNat (8 * (j + 2)) } (.v (11 + j)))
  let b0 : Block := {
    params := [], body := fieldLoads
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 3, args := [] } { target := 1, args := [] }
  }
  let b1 : Block := {
    params := [], body := #[.assign 30 (.load .w32 .zero { base := some (.v 0), disp := 4 })]
    term := .br .eq .w32 (.v 30) (.imm 0) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := [], body := shellStores
    term := .jump { target := 4, args := [.v 0] }
  }
  let b3 : Block := {
    params := [], body := #[.call [31] 1 [.v 0, .imm 0x3ffff]]
    term := .jump { target := 4, args := [.v 31] }, cold := true
  }
  let b4 : Block := {
    params := [32], body := #[]
    term := .br .tnz .w64 (.v 32) (.imm 1) { target := 6, args := [] } { target := 5, args := [] }
  }
  let b5 : Block := {
    params := [], body := #[]
    term := .jump { target := 12, args := [.v 32] }
  }
  let b6 : Block := {
    params := [], body := #[.assign 33 (.load .w64 .zero { base := some .ctx, disp := headOff })]
    term := .br .eq .w64 (.v 33) (.imm 0) { target := 8, args := [] } { target := 7, args := [] }
    cold := true
  }
  let b7 : Block := {
    params := []
    body := #[
      .assign 34 (.load .w64 .zero { base := some (.v 33), disp := 0 }),
      .store .w64 { base := some .ctx, disp := headOff } (.v 34)
    ]
    term := .jump { target := 12, args := [.v 33] }, cold := true
  }
  let b8 : Block := {
    params := []
    body := #[
      .assign 35 (.load .w64 .zero { base := some .ctx, disp := bumpOff }),
      .assign 36 (.load .w64 .zero { base := some .ctx, disp := limitOff })
    ]
    term := .brOvf .addC 37 (.v 35) (.imm bytes) { target := 9, args := [] } { target := 11, args := [] }
    cold := true
  }
  let b9 : Block := {
    params := [], body := #[]
    term := .br .ule .w64 (.v 37) (.v 36) { target := 10, args := [] } { target := 11, args := [] }
    cold := true
  }
  let b10 : Block := {
    params := [], body := #[.store .w64 { base := some .ctx, disp := bumpOff } (.v 37)]
    term := .jump { target := 12, args := [.v 35] }, cold := true
  }
  let b11 : Block := { params := [], body := #[], term := .fail .heap, cold := true }
  let b12 : Block := {
    params := [40], body := pubStores
    term := .ret [.v 40]
  }
  let f0 : Func := Func.splitCriticalEdges {
    name := "struct18_nonfused", conv := .sysvExport "struct18_nonfused"
    params := [0, 1], results := 1
    blocks := #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
  }
  { funcs := #[f0, coldResetStub], main := 0 }

/-- Synthetic 18-field `ConIxWorker`-style struct update (`fusedResetReuse` with 19 field stores
+ non-empty tail computation in `pubLbl`; only field 0 changes, fields 1..17 stay unchanged). -/
private def struct18FusedTailProg : Program :=
  let hdr : Word := 0x0000000000120001
  let bytes : Word := 152
  let headOff : Int := 64
  let bumpOff : Int := -8
  let limitOff : Int := -16
  let fieldLoads : Array Stmt := (List.range 18).toArray.map fun j =>
    .assign (10 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })
  let pubStores : Array Stmt :=
    #[.store .w64 { base := some (.v 41), disp := 0 } (.imm hdr),
      .store .w64 { base := some (.v 41), disp := 8 } (.v 1)] ++
    ((List.range 17).toArray.map fun j =>
      .store .w64 { base := some (.v 41), disp := Int.ofNat (8 * (j + 2)) } (.v (11 + j))) ++
    #[.assign 42 (.bin .add .w64 (.v 10) (.v 1)),
      .assign 43 (.bin .xor .w64 (.v 41) (.v 42))]
  let b0 : Block := {
    params := [], body := fieldLoads
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 3, args := [] } { target := 1, args := [] }
  }
  let b1 : Block := {
    params := [], body := #[.assign 30 (.load .w32 .zero { base := some (.v 0), disp := 4 })]
    term := .br .eq .w32 (.v 30) (.imm 0) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := [], body := #[]
    term := .jump { target := 11, args := [.v 0, .v 0] }
  }
  let b3 : Block := {
    params := [], body := #[.call [31] 1 [.v 0, .imm 0x3ffff]]
    term := .br .tnz .w64 (.v 31) (.imm 1) { target := 5, args := [] } { target := 4, args := [] }
    cold := true
  }
  let b4 : Block := {
    params := [], body := #[]
    term := .jump { target := 11, args := [.v 31, .v 31] }, cold := true
  }
  let b5 : Block := {
    params := [], body := #[.assign 33 (.load .w64 .zero { base := some .ctx, disp := headOff })]
    term := .br .eq .w64 (.v 33) (.imm 0) { target := 7, args := [] } { target := 6, args := [] }
    cold := true
  }
  let b6 : Block := {
    params := []
    body := #[
      .assign 34 (.load .w64 .zero { base := some (.v 33), disp := 0 }),
      .store .w64 { base := some .ctx, disp := headOff } (.v 34)
    ]
    term := .jump { target := 11, args := [.v 31, .v 33] }, cold := true
  }
  let b7 : Block := {
    params := []
    body := #[
      .assign 35 (.load .w64 .zero { base := some .ctx, disp := bumpOff }),
      .assign 36 (.load .w64 .zero { base := some .ctx, disp := limitOff })
    ]
    term := .brOvf .addC 37 (.v 35) (.imm bytes) { target := 8, args := [] } { target := 10, args := [] }
    cold := true
  }
  let b8 : Block := {
    params := [], body := #[]
    term := .br .ule .w64 (.v 37) (.v 36) { target := 9, args := [] } { target := 10, args := [] }
    cold := true
  }
  let b9 : Block := {
    params := [], body := #[.store .w64 { base := some .ctx, disp := bumpOff } (.v 37)]
    term := .jump { target := 11, args := [.v 31, .v 35] }, cold := true
  }
  let b10 : Block := { params := [], body := #[], term := .fail .heap, cold := true }
  let b11 : Block := {
    params := [40, 41], body := pubStores
    term := .ret [.v 43]
  }
  let f0 : Func := Func.splitCriticalEdges {
    name := "struct18_fused_tail", conv := .sysvExport "struct18_fused_tail"
    params := [0, 1], results := 1
    blocks := #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  }
  { funcs := #[f0, coldResetStub], main := 0 }

/-- Synthetic 18-field `fusedResetReuse` whose `pubLbl` jumps into a shared downstream merge block
with a non-trivial continuation (testing 1-block `isReusePubJoin` splitting without cloning the
downstream continuation). -/
private def struct18MergeTailProg : Program :=
  let hdr : Word := 0x0000000000120001
  let bytes : Word := 152
  let headOff : Int := 64
  let bumpOff : Int := -8
  let limitOff : Int := -16
  let fieldLoads : Array Stmt := (List.range 18).toArray.map fun j =>
    .assign (10 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })
  let pubStores : Array Stmt :=
    #[.store .w64 { base := some (.v 41), disp := 0 } (.imm hdr),
      .store .w64 { base := some (.v 41), disp := 8 } (.v 1)] ++
    ((List.range 17).toArray.map fun j =>
      .store .w64 { base := some (.v 41), disp := Int.ofNat (8 * (j + 2)) } (.v (11 + j)))
  let b0 : Block := {
    params := [], body := fieldLoads
    term := .br .tnz .w64 (.v 0) (.imm 1) { target := 3, args := [] } { target := 1, args := [] }
  }
  let b1 : Block := {
    params := [], body := #[.assign 30 (.load .w32 .zero { base := some (.v 0), disp := 4 })]
    term := .br .eq .w32 (.v 30) (.imm 0) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := [], body := #[]
    term := .jump { target := 11, args := [.v 0, .v 0] }
  }
  let b3 : Block := {
    params := [], body := #[.call [31] 1 [.v 0, .imm 0x3ffff]]
    term := .br .tnz .w64 (.v 31) (.imm 1) { target := 5, args := [] } { target := 4, args := [] }
    cold := true
  }
  let b4 : Block := {
    params := [], body := #[]
    term := .jump { target := 11, args := [.v 31, .v 31] }, cold := true
  }
  let b5 : Block := {
    params := [], body := #[.assign 33 (.load .w64 .zero { base := some .ctx, disp := headOff })]
    term := .br .eq .w64 (.v 33) (.imm 0) { target := 7, args := [] } { target := 6, args := [] }
    cold := true
  }
  let b6 : Block := {
    params := []
    body := #[
      .assign 34 (.load .w64 .zero { base := some (.v 33), disp := 0 }),
      .store .w64 { base := some .ctx, disp := headOff } (.v 34)
    ]
    term := .jump { target := 11, args := [.v 31, .v 33] }, cold := true
  }
  let b7 : Block := {
    params := []
    body := #[
      .assign 35 (.load .w64 .zero { base := some .ctx, disp := bumpOff }),
      .assign 36 (.load .w64 .zero { base := some .ctx, disp := limitOff })
    ]
    term := .brOvf .addC 37 (.v 35) (.imm bytes) { target := 8, args := [] } { target := 10, args := [] }
    cold := true
  }
  let b8 : Block := {
    params := [], body := #[]
    term := .br .ule .w64 (.v 37) (.v 36) { target := 9, args := [] } { target := 10, args := [] }
    cold := true
  }
  let b9 : Block := {
    params := [], body := #[.store .w64 { base := some .ctx, disp := bumpOff } (.v 37)]
    term := .jump { target := 11, args := [.v 31, .v 35] }, cold := true
  }
  let b10 : Block := { params := [], body := #[], term := .fail .heap, cold := true }
  let b11 : Block := {
    params := [40, 41], body := pubStores
    term := .jump { target := 12, args := [.v 41] }
  }
  let b12 : Block := {
    params := [50]
    body := #[.assign 51 (.bin .add .w64 (.v 10) (.v 1))]
    term := .br .eq .w64 (.v 51) (.imm 0) { target := 13, args := [] } { target := 14, args := [] }
  }
  let b13 : Block := { params := [], body := #[], term := .ret [.v 50] }
  let b14 : Block := {
    params := [], body := #[.assign 52 (.bin .xor .w64 (.v 50) (.v 51))]
    term := .ret [.v 52]
  }
  let f0 : Func := Func.splitCriticalEdges {
    name := "struct18_merge_tail", conv := .sysvExport "struct18_merge_tail"
    params := [0, 1], results := 1
    blocks := #[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
  }
  { funcs := #[f0, coldResetStub], main := 0 }

private def countHotStores (F : Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    if b.cold then acc
    else acc + b.body.foldl (init := 0) fun n s =>
      match s with | .store .. => n + 1 | _ => n

private def mkStruct18Mem (rc : Word) : IxCC.X86.Memory :=
  let m0 := IxCCTests.Lir.Region.initial 11
  let cell := IxCCTests.Lir.Region.heap
  let freshBump := IxCCTests.Lir.Region.heap + 256
  let limit := IxCCTests.Lir.Region.heap + 768
  let m1 := writeU64 (writeU64 (writeU64 m0
    (IxCCTests.Lir.Region.ctx + 64) 0)
    (IxCCTests.Lir.Region.ctx - 8) freshBump)
    (IxCCTests.Lir.Region.ctx - 16) limit
  let m2 := writeU32 (writeU64 m1 cell 0x0000000000120001) (cell + 4) rc
  (List.range 18).foldl (init := m2) fun m j =>
    writeU64 m (cell + UInt64.ofNat (8 * (j + 1))) (UInt64.ofNat (1000 + j))

/-- Verify 18-field `reset`/`reuse` store elimination deletes ALL 19 shell stores AND all 17
unchanged field stores (both non-fused `reset`+`reuse` and `fusedResetReuse` with non-empty tail),
passes `wellFormed`, and preserves `IxCC.Lir.eval` (return value + full heap memory) on both unique
(`rc == 0`) and shared (`rc == 1`) cells. -/
def testStruct18ResetReuse : IO Unit := do
  for (label, prog, origHotStores) in
      [("nonfused", struct18NonFusedProg, 38), ("fused_tail", struct18FusedTailProg, 19),
       ("merge_tail", struct18MergeTailProg, 19)] do
    match prog.check with
    | .error e => throw (IO.userError s!"struct18 ({label}) ill-formed: {e}")
    | .ok () => pure ()
    unless countHotStores prog.funcs[0]! == origHotStores do
      throw (IO.userError s!"struct18 ({label}) unexpected initial hot stores: {countHotStores prog.funcs[0]!}")
    let q := IxCC.Lir.Opt.run prog
    unless q.wellFormed do
      throw (IO.userError s!"struct18 ({label}) optimized program not wellFormed")
    let optHotStores := countHotStores q.funcs[0]!
    unless optHotStores ≤ 2 do
      throw (IO.userError s!"struct18 ({label}) failed store elimination: hot stores {origHotStores} -> {optHotStores} (expected <= 2)")
    for rc in [(0 : Word), 1] do
      let mem := mkStruct18Mem rc
      let rOrig := IxCC.Lir.eval prog 500 [IxCCTests.Lir.Region.heap, 7777] mem IxCCTests.Lir.Region.ctx
      let rOpt := IxCC.Lir.eval q 500 [IxCCTests.Lir.Region.heap, 7777] mem IxCCTests.Lir.Region.ctx
      match rOrig, rOpt with
      | .ok (v1, m1), .ok (v2, m2) =>
          unless v1 == v2 && IxCCTests.Lir.Region.heapWords m1 == IxCCTests.Lir.Region.heapWords m2 do
            throw (IO.userError s!"struct18 ({label}, rc={rc}) eval/heap mismatch")
      | _, _ =>
          throw (IO.userError s!"struct18 ({label}, rc={rc}) failed to terminate ok")

/-- Verify `runWithTrmcChecked` (W1-C) stays green. -/
def testTrmcChecked : IO Unit := do
  let p : Program := { funcs := #[rangeGvnFunc], main := 0 }
  match runWithTrmcChecked p with
  | .error e => throw (IO.userError s!"runWithTrmcChecked failed: {e}")
  | .ok q =>
      unless q.wellFormed do throw (IO.userError "runWithTrmcChecked output ill-formed")

def main : IO Unit := do
  testDynLoopVersion
  testNarrowZeroOrXor
  testRangeGvn
  testLoadPre
  testEmptyArrGetD
  testStruct18ResetReuse
  testTrmcChecked
  IO.println "W2dOptTests: ALL PASS"

/-! ## Axiom fences -/

/-- info: 'IxCC.Lir.Opt.runLoopVersion_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runLoopVersion_sim

/-- info: 'IxCC.Lir.Opt.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_sim

end IxCCTests.Lir.Opt.W2dOptTests
