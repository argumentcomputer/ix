import IxCC.Lir.Opt.Inline
import IxCC.Lir.Opt.Driver
import IxCC.Lir.Proof.Opt.Sim
import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.GraphColor
import IxCC.Xv.Alloc.LinearScan
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Store-Helper Inlining & Low-GPR Coloring Bias Tests (`IxCCTests.Lir.InlineStoreTests`)

End-to-end `#guard` suites exercising:
1. Compile-time axiom fences on `Lir.Opt.inlineHelpersLoop_*`, `inlineTailLoop_*`, and `run_*`.
2. Hot-loop inlining of small non-RC-store array-updating helpers (`Lir.Opt.Inline.findHelperCallSite`),
   exposing inlined stores to downstream `Gvn` store-to-load forwarding with exact `Lir.eval` parity.
3. Entry-wrapper `.tail` inlining of small store-bearing loop helpers (`findTailHelperSite`).
4. Negative size-budget & non-loop controls confirming oversized or cold/non-loop store helpers are
   not inlined, and read-only leaf loops inlined at hot sites of callers past the general
   200-block budget, up to `maxLoopLeafCallerBlocks`.
5. `Xv.Alloc.GraphColor` low-GPR coloring bias (`rax..rdi`, `rbx`, and `rbp` when `allowRbp`) over
   extended REX registers (`r8..r14`): passes `Xv.Validate`, uses zero `r8..r14` registers on 6-vreg,
   7-vreg (`allowRbp`), and 2-cross-call (`allowRbp`) functions, and produces strictly smaller encoded
   x86-64 `.text` bytes than legacy `r8..r14` preference order!
-/

set_option compiler.extract_closed false

namespace IxCCTests.Lir.InlineStoreTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Alloc IxCCTests.Lir

/-! ## 0. Axiom Fences (`Lir.Opt` Unchanged TCB) -/

/-- info: 'IxCC.Lir.Opt.inlineTailLoop_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.inlineTailLoop_wellFormed

/-- info: 'IxCC.Lir.Opt.inlineTailLoop_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.inlineTailLoop_sim

/-- info: 'IxCC.Lir.Opt.inlineHelpersLoop_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.inlineHelpersLoop_wellFormed

/-- info: 'IxCC.Lir.Opt.inlineHelpersLoop_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.inlineHelpersLoop_sim

/-- info: 'IxCC.Lir.Opt.run_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_wellFormed

/-- info: 'IxCC.Lir.Opt.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_sim

/-! ## 1. Memory, IR Inspection, and Backend Encoding Helpers -/

private def memFromU32s (words : List UInt32) : X86.Memory :=
  let m := Region.initial 8
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w32 (Region.heap + UInt64.ofNat (i * 4)) w.toUInt64 with
    | .ok acc' => acc'
    | .error _ => acc

private def readU32s (m : X86.Memory) (base : Word) (n : Nat) : List UInt32 :=
  (List.range n).map fun i =>
    match m.read? .w32 (base + UInt64.ofNat (i * 4)) with
    | .ok w => w.toUInt32
    | .error _ => 0

private def sameDoneMem (base : Word) (n : Nat) : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, m1), .ok (v2, m2) => v1 == v2 && readU32s m1 base n == readU32s m2 base n
  | _, _ => false

private def sameDone (a b : Lir.Outcome) : Bool :=
  match a, b with
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

private def countCalls (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    acc + b.body.foldl (init := 0) fun n s =>
      match s with | .call .. => n + 1 | _ => n

private def countTails (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    acc + match b.term with | .tail .. => 1 | _ => 0

private def countLoads (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    acc + b.body.foldl (init := 0) fun n s =>
      match s with | .assign _ (.load ..) => n + 1 | _ => n

/-- Whether `r` is a low legacy x86-64 GPR (encodings `0..7`, requiring no REX.R/REX.B prefix). -/
private def isLowLegacyGpr : X86.GPR → Bool
  | .rax | .rcx | .rdx | .rbx | .rsp | .rbp | .rsi | .rdi => true
  | .r8 | .r9 | .r10 | .r11 | .r12 | .r13 | .r14 | .r15 => false

private def regsInLoc : Xv.Loc → List X86.GPR
  | .reg r => [r]
  | _ => []

private def regsInEdit : Alloc.Edit → List X86.GPR
  | .move d s => regsInLoc d ++ regsInLoc s

private def usedRegsOfOutput (o : Alloc.Output) : List X86.GPR :=
  o.blocks.flatMap fun b =>
    (b.locs.flatMap (·.flatMap regsInLoc)) ++
    (b.termLocs.flatMap regsInLoc) ++
    (b.edits.flatMap fun (_, e) => regsInEdit e) ++
    (b.cert.flatMap fun (l, _) => regsInLoc l)

/-- Run a chosen per-function allocator (`GraphColor` or `LinearScan`), validate with
`Xv.Validate.run`, lower via `Stacking.run` + `checkK`, and encode to x86-64 machine bytes. -/
private def lowerAndEncodeWith (env : Xl.Env) (allocFn : Xl.Env → Xv.Func VReg → Except String Alloc.Output)
    (vp : Xv.VProgram) (nParams : List Nat) :
    Option (List Alloc.Output × Xv.LProgram × Nat) := do
  let outs ← (vp.funcs.toList.mapM (allocFn env)).toOption
  let lp ← (Validate.run env vp outs).toOption
  let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
    (nParams[g]?).map fun k => List.replicate k .word
  let st ← (Stacking.run lp (Stacking.produce lp) reps env).toOption
  let checked ← st.program.checkK.toOption
  let enc ← (X86.Encode.encode checked).toOption
  return (outs, lp, enc.text.size)

/-! ## 2. Hot-Loop Inlining of Small Non-RC-Store Array Helper + GVN Forwarding -/

/-- Small 1-block array-mutating helper (`f1(ptr, k)`): loads 4 `w32` elements at
`[ptr + 0, +4, +8, +12]`, performs ARX mixing, stores all 4 updated words back (non-RC stores
at disp 0, 8, 12), and returns the updated word 0. -/
private def smallArrayMixHelper : Lir.Func :=
  let body : Array Lir.Stmt := #[
    .assign 10 (.load .w32 .zero { base := some (.v 0), disp := 0 }),
    .assign 11 (.load .w32 .zero { base := some (.v 0), disp := 4 }),
    .assign 12 (.load .w32 .zero { base := some (.v 0), disp := 8 }),
    .assign 13 (.load .w32 .zero { base := some (.v 0), disp := 12 }),
    -- a1 = a + b + k
    .assign 14 (.bin .add .w32 (.v 10) (.v 11)),
    .assign 15 (.bin .add .w32 (.v 14) (.v 1)),
    -- d1 = (d ^ a1) <<< 7
    .assign 16 (.bin .xor .w32 (.v 13) (.v 15)),
    .assign 17 (.bin .shl .w32 (.v 16) (.imm 7)),
    .assign 18 (.bin .shr .w32 (.v 16) (.imm 25)),
    .assign 19 (.bin .or .w32 (.v 17) (.v 18)),
    -- c1 = c + d1; b1 = (b ^ c1) <<< 11
    .assign 20 (.bin .add .w32 (.v 12) (.v 19)),
    .assign 21 (.bin .xor .w32 (.v 11) (.v 20)),
    .assign 22 (.bin .shl .w32 (.v 21) (.imm 11)),
    .assign 23 (.bin .shr .w32 (.v 21) (.imm 21)),
    .assign 24 (.bin .or .w32 (.v 22) (.v 23)),
    -- Store all 4 updated words back (non-RC stores at disp 0, 8, 12)
    .store .w32 { base := some (.v 0), disp := 0 } (.v 15),
    .store .w32 { base := some (.v 0), disp := 4 } (.v 24),
    .store .w32 { base := some (.v 0), disp := 8 } (.v 20),
    .store .w32 { base := some (.v 0), disp := 12 } (.v 19)
  ]
  { name := "mix4", conv := .internal, params := [0, 1], results := 1,
    blocks := #[{ params := [], body, term := .ret [.v 15] }] }

/-- Hot loop caller calling `smallArrayMixHelper` every iteration, then immediately reading
`[ptr + 0]` so downstream `Gvn` can forward the inlined store directly to the load! -/
private def storeHelperLoopProg : Lir.Program :=
  let b0 : Lir.Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 0, .imm 0] } }
  let b1 : Lir.Block := {
    params := [2, 3]
    body := #[]
    term := .br .ult .w64 (.v 2) (.v 1) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Lir.Block := {
    params := []
    body := #[
      .call [10] 1 [.v 0, .v 2],
      -- Redundant load of `[ptr + 0]` immediately after helper's store to `[ptr + 0]`.
      .assign 11 (.load .w32 .zero { base := some (.v 0), disp := 0 }),
      .assign 12 (.bin .add .w32 (.v 3) (.v 10)),
      .assign 13 (.bin .xor .w32 (.v 12) (.v 11)),
      .assign 14 (.bin .add .w64 (.v 2) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 14, .v 13] }
  }
  let b3 : Lir.Block := { params := [], body := #[], term := .ret [.v 3] }
  let mainF : Lir.Func := {
    name := "loop_caller", conv := .sysvExport "loop_caller",
    params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3]
  }
  { funcs := #[mainF, smallArrayMixHelper], main := 0 }

private def sampleMem4 : X86.Memory :=
  memFromU32s [0x11223344, 0x55667788, 0x99aabbcc, 0xddeeff01]

-- Test 1: Hot-loop non-RC-store helper IS inlined by `findHelperCallSite` / `inlineHelpersLoop` / `Lir.Opt.run`,
-- exposes the inlined store `[ptr + 0]` to `Gvn` store-to-load forwarding, and preserves `Lir.eval` bit-for-bit.
private def _guard_1 (_ : Unit) : Bool :=
  let p0 := storeHelperLoopProg
  let siteOk := (Lir.Opt.findHelperCallSite p0 0).isSome
  let rawGvnOk :=
    match Lir.Opt.inlineCallSite p0 0 2 0 with
    | some pRaw =>
        let pGvn := Lir.Opt.runLocal pRaw
        countLoads pRaw.funcs[0]! == 5 && countLoads pGvn.funcs[0]! < countLoads pRaw.funcs[0]!
    | none => false
  let pInl := Lir.Opt.inlineHelpersLoop .leaf 4 p0
  let pRun := Lir.Opt.run p0
  let origEval := Lir.eval p0 500 [Region.heap, 6] sampleMem4 Region.ctx
  let inlEval := Lir.eval pInl 500 [Region.heap, 6] sampleMem4 Region.ctx
  let runEval := Lir.eval pRun 500 [Region.heap, 6] sampleMem4 Region.ctx
  p0.wellFormed &&
  siteOk &&
  rawGvnOk &&
  pInl.wellFormed &&
  countCalls pInl.funcs[0]! == 0 &&
  countLoads pInl.funcs[0]! == 4 &&
  pRun.wellFormed &&
  countCalls pRun.funcs[0]! == 0 &&
  sameDoneMem Region.heap 4 inlEval origEval &&
  sameDoneMem Region.heap 4 runEval origEval

/-! ## 3. Entry-Wrapper `.tail` Inlining of Small Store-Bearing Loop Helper -/

private def tailStoreWrapperProg : Lir.Program :=
  -- f0(ptr, rounds): tail f1(ptr, 0, rounds)
  let wrapper : Lir.Func := {
    name := "entry_wrap", conv := .sysvExport "entry_wrap",
    params := [0, 1], results := 1,
    blocks := #[{ params := [], body := #[], term := .tail 1 [.v 0, .imm 0, .v 1] }]
  }
  -- f1(ptr, i, rounds): loop updating [ptr + 0] and [ptr + 8]
  let b0 : Lir.Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.v 1] }
  }
  let b1 : Lir.Block := {
    params := [3]
    body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w32 .zero { base := some (.v 0), disp := 0 }),
      .assign 11 (.load .w32 .zero { base := some (.v 0), disp := 8 }),
      .assign 12 (.bin .add .w32 (.v 10) (.v 11)),
      .assign 13 (.bin .xor .w32 (.v 11) (.v 12)),
      .store .w32 { base := some (.v 0), disp := 0 } (.v 12),
      .store .w32 { base := some (.v 0), disp := 8 } (.v 13),
      .assign 14 (.bin .add .w64 (.v 3) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 14] }
  }
  let b3 : Lir.Block := {
    params := []
    body := #[.assign 20 (.load .w32 .zero { base := some (.v 0), disp := 0 })]
    term := .ret [.v 20]
  }
  let helper : Lir.Func := {
    name := "store_loop", conv := .internal, params := [0, 1, 2], results := 1,
    blocks := #[b0, b1, b2, b3]
  }
  { funcs := #[wrapper, helper], main := 0 }

-- Test 2: Entry wrapper `.tail` into small store-bearing helper IS inlined and preserves `Lir.eval`.
private def _guard_2 (_ : Unit) : Bool :=
  let p0 := tailStoreWrapperProg
  let pTail := Lir.Opt.inlineTailLoop .leaf 4 p0
  let origEval := Lir.eval p0 500 [Region.heap, 5] sampleMem4 Region.ctx
  let tailEval := Lir.eval pTail 500 [Region.heap, 5] sampleMem4 Region.ctx
  p0.wellFormed &&
  Lir.Opt.findTailHelperSite p0 0 == some 0 &&
  pTail.wellFormed &&
  countTails pTail.funcs[0]! == 0 &&
  sameDoneMem Region.heap 4 tailEval origEval

/-! ### Copy gate (`Lir.Opt.CopyDeny`)

Function 1 of both programs plays an asserted definition's function and function 0 a caller
whose assertions do not subsume it (`Recheck.DefAsserts.lirCopyDeny`): its code may not be
copied there, so neither site is taken and `Lir.Opt.run` keeps the call. A deny entry for
another caller leaves the site alone. -/

private def denyInto (callee caller : Nat) : Lir.Opt.CopyDeny :=
  (.leaf : Src.NatMap Src.NatSet).insert callee (Src.NatSet.insert .leaf caller)

private def _guard_3 (_ : Unit) : Bool :=
  let p0 := storeHelperLoopProg
  let D := denyInto 1 0
  let pRun := Lir.Opt.run p0 D
  let origEval := Lir.eval p0 500 [Region.heap, 6] sampleMem4 Region.ctx
  let runEval := Lir.eval pRun 500 [Region.heap, 6] sampleMem4 Region.ctx
  (Lir.Opt.findHelperCallSite p0 0 D).isNone &&
  (Lir.Opt.findHelperCallSite p0 0 (denyInto 1 2)).isSome &&
  Lir.Opt.inlineHelpersLoop D 4 p0 == p0 &&
  pRun.wellFormed &&
  countCalls pRun.funcs[0]! == 1 &&
  sameDoneMem Region.heap 4 runEval origEval

private def _guard_4 (_ : Unit) : Bool :=
  let p0 := tailStoreWrapperProg
  let D := denyInto 1 0
  let pRun := Lir.Opt.run p0 D
  (Lir.Opt.findTailHelperSite p0 0 D).isNone &&
  Lir.Opt.findTailHelperSite p0 0 (denyInto 1 2) == some 0 &&
  Lir.Opt.inlineTailLoop D 4 p0 == p0 &&
  pRun.wellFormed &&
  countTails pRun.funcs[0]! == 1

/-! ## 4. Size-Budget & Non-Loop Negative Controls -/

/-- Build a 1-block store helper with `nExtra` arithmetic statements plus load + non-RC store. -/
private def mkSizedStoreHelper (name : String) (nExtra : Nat) : Lir.Func :=
  let init : Lir.Stmt := .assign 10 (.load .w32 .zero { base := some (.v 0), disp := 0 })
  let steps : List Lir.Stmt :=
    (List.range nExtra).map fun i =>
      .assign (11 + i) (.bin .xor .w32 (.v (10 + i)) (.imm (UInt64.ofNat (i + 1))))
  let fin : Lir.Stmt := .store .w32 { base := some (.v 0), disp := 0 } (.v (10 + nExtra))
  { name, conv := .internal, params := [0, 1], results := 1,
    blocks := #[{ params := [], body := (#[init] ++ steps.toArray ++ #[fin]),
                  term := .ret [.v (10 + nExtra)] }] }

-- Test 3a: Oversized store helper (56 stmts > 48 cap) in a hot loop MUST NOT be inlined.
private def _guard_5 (_ : Unit) : Bool :=
  let bigHelper := mkSizedStoreHelper "big_store_helper" 54
  let pBig : Lir.Program := { funcs := #[storeHelperLoopProg.funcs[0]!, bigHelper], main := 0 }
  pBig.wellFormed &&
  (Lir.Opt.findHelperCallSite pBig 0).isNone &&
  Lir.Opt.inlineHelpersLoop .leaf 4 pBig == pBig

-- Test 3b: Small non-RC-store helper called OUTSIDE any loop MUST NOT be inlined.
private def _guard_6 (_ : Unit) : Bool :=
  let callerNoLoop : Lir.Func := {
    name := "straight_caller", conv := .sysvExport "straight_caller",
    params := [0, 1], results := 1,
    blocks := #[{ params := [], body := #[.call [10] 1 [.v 0, .v 1]], term := .ret [.v 10] }]
  }
  let pNoLoop : Lir.Program := { funcs := #[callerNoLoop, smallArrayMixHelper], main := 0 }
  pNoLoop.wellFormed &&
  (Lir.Opt.findHelperCallSite pNoLoop 0).isNone &&
  Lir.Opt.inlineHelpersLoop .leaf 4 pNoLoop == pNoLoop

-- Test 3c: Oversized store tail-helper (72 stmts > 64 wrapper cap) MUST NOT be tail-inlined.
private def _guard_7 (_ : Unit) : Bool :=
  let bigTailHelper := mkSizedStoreHelper "big_tail_store" 70
  let wrap : Lir.Func := {
    name := "big_tail_wrap", conv := .sysvExport "big_tail_wrap",
    params := [0, 1], results := 1,
    blocks := #[{ params := [], body := #[], term := .tail 1 [.v 0, .v 1] }]
  }
  let pBigTail : Lir.Program := { funcs := #[wrap, bigTailHelper], main := 0 }
  pBigTail.wellFormed &&
  (Lir.Opt.findTailHelperSite pBigTail 0).isNone &&
  Lir.Opt.inlineTailLoop .leaf 4 pBigTail == pBigTail

/-! ### Read-only leaf loops at hot sites of large callers -/

/-- `search(ptr, i, n, pivot)`: the first index `j ≥ i` with `j = n` or `[ptr + 4j] ≥ pivot`
(a load-only loop, no store and no call). -/
private def searchLeaf : Lir.Func :=
  let b0 : Lir.Block := { params := [], body := #[], term := .jump { target := 1, args := [.v 1] } }
  let b1 : Lir.Block := {
    params := [4], body := #[]
    term := .br .ult .w64 (.v 4) (.v 2) { target := 2, args := [] } { target := 5, args := [] } }
  let b2 : Lir.Block := {
    params := []
    body := #[.assign 5 (.load .w32 .zero { base := some (.v 0), index := some (4, .four), disp := 0 })]
    term := .br .ult .w64 (.v 5) (.v 3) { target := 4, args := [] } { target := 6, args := [] } }
  let b3 : Lir.Block := { params := [6], body := #[], term := .ret [.v 6] }
  let b4 : Lir.Block := {
    params := [], body := #[.assign 7 (.bin .add .w64 (.v 4) (.imm 1))]
    term := .jump { target := 1, args := [.v 7] } }
  let b5 : Lir.Block := { params := [], body := #[], term := .jump { target := 3, args := [.v 4] } }
  let b6 : Lir.Block := { params := [], body := #[], term := .jump { target := 3, args := [.v 4] } }
  { name := "search", conv := .internal, params := [0, 1, 2, 3], results := 1,
    blocks := #[b0, b1, b2, b3, b4, b5, b6] }

/-- `searchLeaf` without its back edge: one probe, no loop. -/
private def probeLeaf : Lir.Func :=
  { searchLeaf with
    name := "probe"
    blocks := searchLeaf.blocks.set! 4
      { params := [], body := #[.assign 7 (.bin .add .w64 (.v 4) (.imm 1))]
        term := .ret [.v 7] } }

/-- `f0(ptr, n, pivot)`: `pad` straight-line blocks, then a loop over `i < n` calling `f1`
(`ptr, i, n, pivot`) and summing the results. -/
private def bigLoopCaller (pad : Nat) (callee : Lir.Func) : Lir.Program :=
  let padBlks : List Lir.Block := (List.range pad).map fun k =>
    { params := [], body := #[], term := .jump { target := k + 1, args := [] } }
  let entry : Lir.Block :=
    { params := [], body := #[], term := .jump { target := pad + 1, args := [.imm 0, .imm 0] } }
  let hdr : Lir.Block := {
    params := [3, 4], body := #[]
    term := .br .ult .w64 (.v 3) (.v 1) { target := pad + 2, args := [] }
      { target := pad + 3, args := [] } }
  let body : Lir.Block := {
    params := []
    body := #[.call [10] 1 [.v 0, .v 3, .v 1, .v 2],
      .assign 11 (.bin .add .w64 (.v 4) (.v 10)),
      .assign 12 (.bin .add .w64 (.v 3) (.imm 1))]
    term := .jump { target := pad + 1, args := [.v 12, .v 11] } }
  let exit : Lir.Block := { params := [], body := #[], term := .ret [.v 4] }
  let caller : Lir.Func :=
    { name := "big_caller", conv := .sysvExport "big_caller", params := [0, 1, 2], results := 1,
      blocks := (padBlks ++ [entry, hdr, body, exit]).toArray }
  { funcs := #[caller, callee], main := 0 }

private def sampleMem8 : X86.Memory :=
  memFromU32s [5, 9, 2, 40, 7, 1, 33, 12]

-- Test 3d: a read-only leaf loop at a hot site IS inlined into a caller past the general
-- 200-block budget, and `Lir.Opt.run` keeps `Lir.eval`.
private def _guard_8 (_ : Unit) : Bool :=
  let p0 := bigLoopCaller 210 searchLeaf
  let pInl := Lir.Opt.inlineHelpersLoop .leaf 4 p0
  let pRun := Lir.Opt.run p0
  let orig := Lir.eval p0 4000 [Region.heap, 8, 10] sampleMem8 Region.ctx
  p0.wellFormed &&
  (Lir.Opt.findHelperCallSite p0 0).isSome &&
  pInl.wellFormed && countCalls pInl.funcs[0]! == 0 &&
  pRun.wellFormed && countCalls pRun.funcs[0]! == 0 &&
  sameDone (Lir.eval pInl 40000 [Region.heap, 8, 10] sampleMem8 Region.ctx) orig &&
  sameDone (Lir.eval pRun 40000 [Region.heap, 8, 10] sampleMem8 Region.ctx) orig

-- Test 3e: the same callee is NOT inlined once the caller would pass `maxLoopLeafCallerBlocks`.
private def _guard_9 (_ : Unit) : Bool :=
  let p0 := bigLoopCaller Lir.Opt.maxLoopLeafCallerBlocks searchLeaf
  p0.wellFormed && (Lir.Opt.findHelperCallSite p0 0).isNone

-- Test 3f: a loop-free read-only callee keeps the 200-block caller budget.
private def _guard_10 (_ : Unit) : Bool :=
  let p0 := bigLoopCaller 210 probeLeaf
  p0.wellFormed && (Lir.Opt.findHelperCallSite p0 0).isNone

/-! ## 5. `GraphColor` Low-GPR Coloring Bias & Strict x86-64 Code-Size Win -/

/-- Multi-vreg 32-bit mixing kernel with exact peak liveness `k` (`k = 6` or `7`):
each instruction updates one state register in-place from another (`v[i] op= v[(i+step)%k]`),
so at every program point at most `k` `w32` values are simultaneously live.
Every 32-bit op touching an extended GPR (`r8..r14`) costs an extra 1-byte REX prefix, whereas
low legacy GPRs (`rax, rcx, rdx, rbx, rsi, rdi` + `rbp`) encode with zero REX prefix! -/
private def mkMultiVreg32Prog (name : String) (k rounds : Nat) : Lir.Program := Id.run do
  let mut stmts : Array Lir.Stmt := #[]
  let mut cur : Array VReg := #[]
  let mut nextV : VReg := 10
  for i in [:k] do
    stmts := stmts.push (.assign nextV (.bin .add .w32 (.v 0) (.imm (UInt64.ofNat (0x101 * (i + 1))))))
    cur := cur.push nextV
    nextV := nextV + 1
  for _ in [:rounds] do
    for i in [:k] do
      let a := cur[i]!
      let b := cur[(i + 1) % k]!
      stmts := stmts.push (.assign nextV (.bin .add .w32 (.v a) (.v b)))
      cur := cur.set! i nextV
      nextV := nextV + 1
    for i in [:k] do
      let a := cur[i]!
      let b := cur[(i + 2) % k]!
      stmts := stmts.push (.assign nextV (.bin .xor .w32 (.v a) (.v b)))
      cur := cur.set! i nextV
      nextV := nextV + 1
    for i in [:k] do
      let a := cur[i]!
      let b := cur[(i + 3) % k]!
      stmts := stmts.push (.assign nextV (.bin .add .w32 (.v a) (.v b)))
      cur := cur.set! i nextV
      nextV := nextV + 1
  let mut acc := cur[0]!
  for i in [1 : k] do
    stmts := stmts.push (.assign nextV (.bin .xor .w32 (.v acc) (.v cur[i]!)))
    acc := nextV
    nextV := nextV + 1
  return { funcs := #[{ name, conv := .sysvExport name, params := [0], results := 1,
                        blocks := #[{ params := [], body := stmts, term := .ret [.v acc] }] }],
           main := 0 }

-- Test 4a: 6-vreg 32-bit function (`allowRbp = false`):
-- `GraphColor` assigns ONLY low legacy GPRs (`rax..rdi`, `rbx`; ZERO `r8..r14`),
-- passes `Xv.Validate`, produces strictly smaller encoded x86 bytes than `LinearScan`
-- (which picks `r8` before `rbx`), and matches `Lir.eval` bit-for-bit!
private def _guard_11 (_ : Unit) : Bool :=
  let lp := mkMultiVreg32Prog "mix6_w32" 6 4
  match Xv.Select.select lp with
  | .error _ => false
  | .ok vp =>
      match lowerAndEncodeWith {} GraphColor.run vp [1],
            lowerAndEncodeWith {} LinearScan.run vp [1] with
      | some (gcOuts, gcLp, gcBytes), some (lsOuts, _, lsBytes) =>
          let gcRegs := usedRegsOfOutput gcOuts[0]!
          let lsRegs := usedRegsOfOutput lsOuts[0]!
          let allLowGc := gcRegs.all isLowLegacyGpr
          let lsUsedExt := lsRegs.any (!isLowLegacyGpr ·)
          allLowGc &&
          lsUsedExt &&
          gcBytes < lsBytes &&
          sameDone (Xl.eval gcLp {} 500 [42] (Region.initial 1) Region.ctx)
                   (Lir.eval lp 500 [42] (Region.initial 1) Region.ctx)
      | _, _ => false

-- Test 4b: 7-vreg 32-bit function with `{ allowRbp := true }`:
-- `GraphColor` assigns ONLY low legacy GPRs (`rax..rdi`, `rbx`, `rbp`; ZERO `r8..r14`),
-- passes `Xv.Validate`, produces strictly smaller encoded x86 bytes than `LinearScan`,
-- and matches `Lir.eval` bit-for-bit!
private def _guard_12 (_ : Unit) : Bool :=
  let env : Xl.Env := { allowRbp := true }
  let lp := mkMultiVreg32Prog "mix7_w32" 7 4
  match Xv.Select.select lp with
  | .error _ => false
  | .ok vp =>
      match lowerAndEncodeWith env GraphColor.run vp [1],
            lowerAndEncodeWith env LinearScan.run vp [1] with
      | some (gcOuts, gcLp, gcBytes), some (lsOuts, _, lsBytes) =>
          let gcRegs := usedRegsOfOutput gcOuts[0]!
          let lsRegs := usedRegsOfOutput lsOuts[0]!
          let allLowGc := gcRegs.all isLowLegacyGpr
          let lsUsedExt := lsRegs.any (!isLowLegacyGpr ·)
          allLowGc &&
          lsUsedExt &&
          gcBytes < lsBytes &&
          sameDone (Xl.eval gcLp env 500 [99] (Region.initial 1) Region.ctx)
                   (Lir.eval lp 500 [99] (Region.initial 1) Region.ctx)
      | _, _ => false

-- Test 4c: 2-cross-call-value function with `{ allowRbp := true }`:
-- `GraphColor` prefers low callee-saved `rbx, rbp` over extended `r12..r14` (ZERO `r8..r14`),
-- passes `Xv.Validate`, produces strictly smaller encoded x86 bytes than `LinearScan`
-- (which picks `r12` before `rbp`), and matches `Lir.eval` bit-for-bit!
private def _guard_13 (_ : Unit) : Bool :=
  let env : Xl.Env := { allowRbp := true }
  let callee : Lir.Func := {
    name := "bump", conv := .internal, params := [0], results := 1,
    blocks := #[{ params := [],
                  body := #[.assign 1 (.bin .add .w32 (.v 0) (.imm 7))],
                  term := .ret [.v 1] }]
  }
  let caller : Lir.Func := {
    name := "cross2", conv := .sysvExport "cross2", params := [0, 1], results := 1,
    blocks := #[{
      params := []
      body := #[
        .call [10] 1 [.v 0],
        .assign 11 (.bin .add .w32 (.v 10) (.v 0)),
        .assign 12 (.bin .xor .w32 (.v 11) (.v 1)),
        .call [13] 1 [.v 12],
        .assign 14 (.bin .add .w32 (.v 13) (.v 0)),
        .assign 15 (.bin .add .w32 (.v 14) (.v 1))
      ]
      term := .ret [.v 15]
    }]
  }
  let lp : Lir.Program := { funcs := #[caller, callee], main := 0 }
  match Xv.Select.select lp with
  | .error _ => false
  | .ok vp =>
      match lowerAndEncodeWith env GraphColor.run vp [2, 1],
            lowerAndEncodeWith env LinearScan.run vp [2, 1] with
      | some (gcOuts, gcLp, gcBytes), some (lsOuts, _, lsBytes) =>
          let gcRegs := usedRegsOfOutput gcOuts[0]!
          let lsRegs := usedRegsOfOutput lsOuts[0]!
          let allLowGc := gcRegs.all isLowLegacyGpr
          let lsUsedExt := lsRegs.any (!isLowLegacyGpr ·)
          allLowGc &&
          lsUsedExt &&
          gcBytes < lsBytes &&
          sameDone (Xl.eval gcLp env 500 [13, 29] (Region.initial 1) Region.ctx)
                   (Lir.eval lp 500 [13, 29] (Region.initial 1) Region.ctx)
      | _, _ => false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Lir.InlineStoreTests"
  r.check "L191" (_guard_1 ())
  r.check "L261" (_guard_2 ())
  r.check "L282" (_guard_3 ())
  r.check "L295" (_guard_4 ())
  r.check "L319" (_guard_5 ())
  r.check "L327" (_guard_6 ())
  r.check "L339" (_guard_7 ())
  r.check "L409" (_guard_8 ())
  r.check "L422" (_guard_9 ())
  r.check "L427" (_guard_10 ())
  r.check "L478" (_guard_11 ())
  r.check "L501" (_guard_12 ())
  r.check "L525" (_guard_13 ())
  r.finish

end IxCCTests.Lir.InlineStoreTests
