import IxCC.Backend
import IxCC.Lir.WellFormed
import IxCC.Lir.SplitEdges

/-!
# Deterministic Parallel Back-End Tests & Multi-Core Benchmark

Verifies and benchmarks the deterministic parallel `IxCC` back-end passes:
1. Compile-time kernel theorem checks confirming every parallel pass has a
   kernel-proved propositional equality to its sequential counterpart.
2. Bit-exact equivalence (`workers = 1` vs `4` vs `8` vs sequential) across
   `Xv.Select`, `Xv.Alloc`, `Xv.Stacking`, `Backend.lay`, `Backend.layWith`,
   `Backend.finish`, `Backend.emit`, and end-to-end `Backend.compile` under
   `isa = none`, `isa = some .base`, and `isa = some .modern`.
3. Allocator chaos & `LinearScan` validation stress on high-pressure functions,
   including a giant 160-block / 1,600+ vreg single-function stress test that
   exercises the `Liveness`, `Interference`, `GraphColor`, and `LinearScan`
   asymptotic optimizations.
4. Real multi-core wall-time benchmark (`1T` vs `4T` vs `8T`) across a
   1,200-function LIR program covering every parallel stage individually and
   end-to-end.
-/

set_option autoImplicit false

namespace IxCCTests.ParBackend

open IxCC IxCC.Lir IxCC.Xv IxCC.Backend

/-! ## 1. Compile-Time Kernel Theorem Type Checks -/

section TheoremChecks

#check @Select.selectForPar_eq_selectFor
#check @Select.runForPar_eq_runFor
#check @Select.runForPar_fst_eq_runFor
#check @Select.runForPar_workers_indep

#check @Alloc.applyProgramPar_eq_applyProgram
#check @Alloc.allocFunc_valid
#check @Alloc.runProducerPar_eq_runProducer
#check @Alloc.runProducer_eq_run
#check @Alloc.runProducerPar_eq_run
#check @Alloc.runPar_eq_run

#check @Stacking.producePar_eq_produce
#check @Stacking.runPar_eq_run

#check @Backend.Par.tunnelPar_eq
#check @Backend.Par.orderProducePar_eq
#check @Backend.Par.orderCheckPar_eq
#check @Backend.Par.linearizePar_eq
#check @Backend.Par.layoutRunPar_eq
#check @Backend.Par.checkKPar_eq
#check @Backend.Par.encodeCompactPar_eq
#check @Backend.Par.checkWithPar_eq
#check @Backend.Par.streamEncodePar_eq

#check @Backend.layPar_eq_lay
#check @Backend.layWithPar_eq_layWith
#check @Backend.shareCheckedPar_eq
#check @Backend.finishPar_eq_finish
#check @Backend.emitPar_eq_emit
#check @Backend.compilePar_eq_compile

end TheoremChecks

/-! ## 2. Realistic Valid-SSA LIR Workload Generator -/

private def v (x : VReg) : Lir.Arg := .v x
private def imm (k : Word) : Lir.Arg := .imm k
private def edge (t : Label) (args : List Lir.Arg := []) : Lir.Edge := ⟨t, args⟩

private def testProvenance : X86.ELF.Provenance :=
  .ixir1Policy (IxCC.Ixon.Address.replicate 0x5A) 1 1

private def mkConfig (isa : Option Select.IsaTarget) : Backend.Config :=
  { provenance := testProvenance, isa }

/-- Build a small/medium leaf function (2 params, 1 result) with branching,
rotates, widening multiplies (`mulWide64`), carry chains (`addCarry64`),
conditional selects, optional child calls (for 100%-reachable call trees),
and a cold overflow block. -/
private def mkLeafFunc (idx : Nat) (conv : Lir.Conv := .internal)
    (childA? : Option FunId := none) (childB? : Option FunId := none) : Lir.Func :=
  let salt := UInt64.ofNat (idx * 0x9E3779B9 + 17)
  let sh := UInt64.ofNat ((idx % 13) + 1)
  let b0 : Lir.Block :=
    { params := []
      body := #[
        .assign 2 (.bin .xor .w64 (v 0) (imm salt)),
        .assign 3 (.bin .add .w64 (v 1) (imm (salt ^^^ 0x5555))),
        .limb 4 5 (.mulWide64 (v 2) (v 3)),
        .assign 6 (.bin .ror .w64 (v 4) (imm sh)),
        .assign 7 (.bin .shl .w64 (v 5) (imm 3)),
        .assign 8 (.bin .xor .w64 (v 6) (v 7)),
        .assign 9 (.select .ult .w64 (v 0) (v 1) (v 8) (v 4)),
        .assign 10 (.test .eq .w64 (v 9) (imm 0))
      ]
      term := .br .ult .w64 (v 0) (v 1) (edge 1 [v 9, v 10]) (edge 2 [v 8, v 5]) }
  let callA : Array Stmt := match childA? with
    | some g => #[.call [27] g [v 11, v 12], .assign 17 (.bin .xor .w64 (v 15) (v 27))]
    | none => #[.assign 17 (.bin .xor .w64 (v 15) (v 16))]
  let b1 : Lir.Block :=
    { params := [11, 12]
      body := #[
        .limb 13 14 (.addCarry64 (v 11) (v 0) (v 12)),
        .limb 15 16 (.addCarry64 (v 13) (v 1) (v 14))
      ] ++ callA
      term := .brOvf .addC 18 (v 17) (imm (UInt64.ofNat (idx + 1))) (edge 3 [v 18]) (edge 4 []) }
  let callB : Array Stmt := match childB? with
    | some g => #[.call [28] g [v 21, v 22], .assign 24 (.bin .add .w64 (v 23) (v 28))]
    | none => #[.assign 24 (.bin .add .w64 (v 23) (v 22))]
  let b2 : Lir.Block :=
    { params := [19, 20]
      body := #[
        .limb 21 22 (.subBorrow64 (v 19) (v 20) (imm 0)),
        .assign 23 (.bin .rol .w64 (v 21) (imm ((sh % 7) + 1)))
      ] ++ callB
      term := .jump (edge 3 [v 24]) }
  let b3 : Lir.Block :=
    { params := [25]
      body := #[.assign 26 (.bin .xor .w64 (v 25) (imm (UInt64.ofNat idx)))]
      term := .ret [v 26] }
  let b4 : Lir.Block :=
    { params := [], body := #[], term := .fail .natOverflow, cold := true }
  { name := s!"leaf_{idx}", params := [0, 1], results := 1,
    blocks := #[b0, b1, b2, b3, b4], conv }

/-- Build a medium function (2 params, 1 result) with `stages` loop/diamond
segments, live-across values, calls to two callee functions (`calleeA`, `calleeB`),
widening multiplies, carry chains, and a cold failure block. -/
private def mkMediumFunc (idx : Nat) (stages : Nat) (calleeA calleeB : FunId)
    (conv : Lir.Conv := .internal) : Lir.Func := Id.run do
  let mut blocks : Array Lir.Block := #[]
  let mut nextV : VReg := 2
  -- Entry block (label 0): initialize 6 live-across seed values
  let mut entryStmts : Array Stmt := #[]
  let mut seeds : Array VReg := #[]
  for k in [:6] do
    let r := nextV; nextV := nextV + 1
    let c := UInt64.ofNat ((idx + 1) * (k + 3) * 131 + k)
    entryStmts := entryStmts.push (.assign r (.bin .xor .w64 (v (k % 2)) (imm c)))
    seeds := seeds.push r
  let coldLabel : Label := 1 + stages * 3 + 1
  blocks := blocks.push
    { params := [], body := entryStmts, term := .jump (edge 1 [v seeds[0]!, v seeds[1]!, v 0]) }
  -- `stages` loop-header + body + merge blocks
  for s in [:stages] do
    let hdrLabel := 1 + s * 3
    let bodyLabel := hdrLabel + 1
    let mergeLabel := hdrLabel + 2
    let nextTarget := if s + 1 < stages then mergeLabel + 1 else coldLabel - 1
    let pAcc := nextV; let pCarry := nextV + 1; let pCnt := nextV + 2
    nextV := nextV + 3
    let c1 := nextV; let c2 := nextV + 1; nextV := nextV + 2
    let hdrBody : Array Stmt := #[
      .assign c1 (.bin .and .w64 (v pCnt) (imm 15)),
      .assign c2 (.bin .add .w64 (v pAcc) (v seeds[s % seeds.size]!))
    ]
    blocks := blocks.push
      { params := [pAcc, pCarry, pCnt]
        body := hdrBody
        term := .br .eq .w64 (v c1) (imm 0) (edge mergeLabel [v c2, v pCarry]) (edge bodyLabel []) }
    -- Loop body with call, mulWide, addCarry, shifts, and back-edge to hdrLabel
    let rCall := nextV; let rLo := nextV + 1; let rHi := nextV + 2
    let rSum := nextV + 3; let rCout := nextV + 4; let rRot := nextV + 5
    let rMix := nextV + 6; let rCnt' := nextV + 7
    nextV := nextV + 8
    let callee := if s % 2 == 0 then calleeA else calleeB
    let bodyStmts : Array Stmt := #[
      .call [rCall] callee [v c2, v pCarry],
      .limb rLo rHi (.mulWide64 (v rCall) (v seeds[(s + 2) % seeds.size]!)),
      .limb rSum rCout (.addCarry64 (v rLo) (v pAcc) (v pCarry)),
      .assign rRot (.bin .ror .w64 (v rHi) (imm (UInt64.ofNat ((s % 11) + 1)))),
      .assign rMix (.bin .xor .w64 (v rSum) (v rRot)),
      .assign rCnt' (.bin .sub .w64 (v pCnt) (imm 1))
    ]
    blocks := blocks.push
      { params := []
        body := bodyStmts
        term := .br .ult .w64 (v rCnt') (imm 1024)
          (edge hdrLabel [v rMix, v rCout, v rCnt'])
          (edge mergeLabel [v rMix, v rCout]) }
    -- Merge block with overflow guard
    let mAcc := nextV; let mCarry := nextV + 1; let mOvf := nextV + 2
    nextV := nextV + 3
    let mSel := nextV; nextV := nextV + 1
    let mergeStmts : Array Stmt := #[
      .assign mSel (.select .ugt .w64 (v mAcc) (v seeds[(s + 4) % seeds.size]!) (v mAcc) (v mCarry))
    ]
    let okEdge :=
      if s + 1 < stages then edge nextTarget [v mOvf, v mCarry, v 1]
      else edge nextTarget [v mOvf, v mCarry]
    blocks := blocks.push
      { params := [mAcc, mCarry]
        body := mergeStmts
        term := .brOvf .addC mOvf (v mSel) (v seeds[(s + 5) % seeds.size]!) okEdge (edge coldLabel []) }
  -- Final return block
  let fAcc := nextV; let fCarry := nextV + 1; let fOut := nextV + 2
  nextV := nextV + 3
  let mut foldStmts : Array Stmt := #[.assign fOut (.bin .xor .w64 (v fAcc) (v fCarry))]
  let mut cur := fOut
  for r in seeds do
    let nxt := nextV; nextV := nextV + 1
    foldStmts := foldStmts.push (.assign nxt (.bin .add .w64 (v cur) (v r)))
    cur := nxt
  blocks := blocks.push { params := [fAcc, fCarry], body := foldStmts, term := .ret [v cur] }
  -- Cold failure block
  blocks := blocks.push { params := [], body := #[], term := .fail .natOverflow, cold := true }
  { name := s!"med_{idx}", params := [0, 1], results := 1, blocks, conv }

/-- Build a heavy high-register-pressure function (`nLive` simultaneously live
values carried across `nBlocks` stages of loops, diamond branches, multi-limb
carry chains, and calls) to heavily stress LPT scheduling, graph coloring
(`SelectSpill` / `Freeze` min-heaps, `partnerColorMask`, `extraFullAdjList`
spill-slot reuse), and linear scan. -/
private def mkHeavyFunc (idx : Nat) (nLive : Nat) (nStages : Nat) (calleeA calleeB : FunId)
    (conv : Lir.Conv := .internal) : Lir.Func := Id.run do
  let nLive := max nLive 4
  let mut blocks : Array Lir.Block := #[]
  let mut nextV : VReg := 2
  -- Entry block creates `nLive` simultaneously live registers that all survive to the epilogue!
  let mut entryStmts : Array Stmt := #[]
  let mut livePool : Array VReg := #[]
  for k in [:nLive] do
    let r := nextV; nextV := nextV + 1
    let src := if k == 0 then v 0 else if k == 1 then v 1 else v livePool[k - 2]!
    let kImm := UInt64.ofNat ((idx + 7) * (k + 11) * 2654435761)
    let op := match k % 4 with
      | 0 => BinOp.add
      | 1 => BinOp.xor
      | 2 => BinOp.sub
      | _ => BinOp.mul
    entryStmts := entryStmts.push (.assign r (.bin op .w64 src (imm kImm)))
    livePool := livePool.push r
  let exitLabel : Label := 1 + nStages * 3
  let coldLabel : Label := exitLabel + 1
  blocks := blocks.push
    { params := []
      body := entryStmts
      term := .jump (edge 1 [v livePool[0]!, v livePool[1]!, v 0]) }
  for s in [:nStages] do
    let lHdr := 1 + s * 3
    let lThen := lHdr + 1
    let lJoin := lHdr + 2
    let nextLabel := if s + 1 < nStages then lJoin + 1 else exitLabel
    let pA := nextV; let pB := nextV + 1; let pI := nextV + 2
    nextV := nextV + 3
    let r0 := livePool[(s * 3) % nLive]!
    let r1 := livePool[(s * 3 + 1) % nLive]!
    let r2 := livePool[(s * 3 + 2) % nLive]!
    let r3 := livePool[(s * 3 + 3) % nLive]!
    -- Header block: high live pressure + limb chain + branch
    let t1 := nextV; let t2 := nextV + 1; let t3 := nextV + 2; let t4 := nextV + 3
    let t5 := nextV + 4; let t6 := nextV + 5
    nextV := nextV + 6
    let hdrStmts : Array Stmt := #[
      .limb t1 t2 (.mulWide64 (v pA) (v r0)),
      .limb t3 t4 (.addCarry64 (v t1) (v r1) (v pB)),
      .assign t5 (.bin .ror .w64 (v t2) (imm (UInt64.ofNat ((s % 19) + 1)))),
      .assign t6 (.bin .xor .w64 (v t3) (v t5))
    ]
    blocks := blocks.push
      { params := [pA, pB, pI]
        body := hdrStmts
        term := .br .ult .w64 (v pI) (imm 4)
          (edge lThen [])
          (edge lJoin [v t6, v t4, v pI]) }
    -- Then block: calls across all `nLive` live values + extra ALU pressure + loop backedge
    let mut thenStmts : Array Stmt := #[]
    let rc := nextV; nextV := nextV + 1
    let callee := if s % 2 == 0 then calleeA else calleeB
    thenStmts := thenStmts.push (.call [rc] callee [v t6, v r2])
    let mut acc := rc
    -- Create 6 short overlapping temporaries to spike interference graph degree
    let mut temps : Array VReg := #[]
    for j in [:6] do
      let u := nextV; nextV := nextV + 1
      let partner := livePool[(s + j * 5) % nLive]!
      thenStmts := thenStmts.push (.assign u (.bin .xor .w64 (v acc) (v partner)))
      temps := temps.push u
      acc := u
    for j in [:6] do
      let u := nextV; nextV := nextV + 1
      thenStmts := thenStmts.push (.assign u (.bin .add .w64 (v acc) (v temps[j]!)))
      acc := u
    let pI' := nextV; nextV := nextV + 1
    thenStmts := thenStmts.push (.assign pI' (.bin .add .w64 (v pI) (imm 1)))
    blocks := blocks.push
      { params := []
        body := thenStmts
        term := .br .eq .w64 (v pI') (imm 2)
          (edge lHdr [v acc, v t4, v pI'])
          (edge lJoin [v acc, v r3, v pI']) }
    -- Join block: select + brOvf
    let jA := nextV; let jB := nextV + 1; let jI := nextV + 2
    let jSel := nextV + 3; let jOvf := nextV + 4
    nextV := nextV + 5
    let joinStmts : Array Stmt := #[
      .assign jSel (.select .ult .w64 (v jA) (v jB) (v jA) (v r0))
    ]
    let okEdge :=
      if s + 1 < nStages then edge nextLabel [v jOvf, v jB, v jI]
      else edge nextLabel [v jOvf, v jB]
    blocks := blocks.push
      { params := [jA, jB, jI]
        body := joinStmts
        term := .brOvf .addC jOvf (v jSel) (v r1) okEdge (edge coldLabel []) }
  -- Exit block folds ALL `nLive` values so every single one is live across the entire function!
  let eA := nextV; let eB := nextV + 1; let mut cur := nextV + 2
  nextV := nextV + 3
  let mut exitStmts : Array Stmt := #[.assign cur (.bin .xor .w64 (v eA) (v eB))]
  for r in livePool do
    let nxt := nextV; nextV := nextV + 1
    exitStmts := exitStmts.push (.assign nxt (.bin .add .w64 (v cur) (v r)))
    cur := nxt
  blocks := blocks.push { params := [eA, eB], body := exitStmts, term := .ret [v cur] }
  -- Cold failure block
  blocks := blocks.push { params := [], body := #[], term := .fail .natOverflow, cold := true }
  { name := s!"heavy_{idx}", params := [0, 1], results := 1, blocks, conv }

/-- Build a heterogeneous 100%-reachable multi-function `Lir.Program` with
`nHeavy` heavy functions, `nMed` medium functions, and `nSmall` leaf functions,
connected as a binary call tree rooted at `main` (function 0) so every single
function survives layout reachability and flows through `Backend.lay` and
`Backend.finish`. -/
def mkWorkload (nHeavy nMed nSmall : Nat) : Lir.Program := Id.run do
  let total := 1 + nHeavy + nMed + nSmall
  let mut funcs : Array Lir.Func := Array.mkEmpty total
  let childL (fn : FunId) : FunId := if 2 * fn + 1 < total then 2 * fn + 1 else total - 1
  let childR (fn : FunId) : FunId := if 2 * fn + 2 < total then 2 * fn + 2 else childL fn
  -- Function 0 (`main`): SysV export calling its binary-tree children (1 and 2)
  let mainFunc : Lir.Func :=
    if total == 1 then
      mkLeafFunc 0 (.sysvExport "ixcc_par_bench_main")
    else
      { name := "main"
        params := [0, 1]
        results := 1
        conv := .sysvExport "ixcc_par_bench_main"
        blocks := #[
          { params := []
            body := #[
              .call [2] (childL 0) [v 0, v 1],
              .call [3] (childR 0) [v 2, v 1],
              .assign 4 (.bin .xor .w64 (v 2) (v 3))
            ]
            term := .ret [v 4] }
        ] }
  funcs := funcs.push mainFunc
  -- Heavy functions (high register pressure, many blocks, placed early in tree)
  for i in [:nHeavy] do
    let fn := 1 + i
    let conv := if i < 2 then Lir.Conv.sysvExport s!"ixcc_par_heavy_{i}" else .internal
    let nLive := 20 + (i % 4) * 4
    let nStages := 14 + (i % 3) * 4
    funcs := funcs.push (mkHeavyFunc i nLive nStages (childL fn) (childR fn) conv)
  -- Medium functions
  for i in [:nMed] do
    let fn := 1 + nHeavy + i
    let conv := if i < 2 then Lir.Conv.sysvExport s!"ixcc_par_med_{i}" else .internal
    let stages := 4 + (i % 4)
    funcs := funcs.push (mkMediumFunc i stages (childL fn) (childR fn) conv)
  -- Small leaf functions (calling their binary-tree children if any)
  for i in [:nSmall] do
    let fn := 1 + nHeavy + nMed + i
    let cA? := if 2 * fn + 1 < total then some (2 * fn + 1) else none
    let cB? := if 2 * fn + 2 < total then some (2 * fn + 2) else none
    funcs := funcs.push (mkLeafFunc i .internal cA? cB?)
  { funcs := funcs.map Lir.Func.splitCriticalEdges, main := 0 }

/-- Giant single-function stress program (~160 blocks, 32 simultaneously live
vregs across every block, 50 loop/diamond stages, ~1,800 vregs) to benchmark
and validate the super-linear fixes in `Liveness`, `Interference`, `GraphColor`,
and `LinearScan`. -/
def mkGiantStressProgram : Lir.Program :=
  let leaf := mkLeafFunc 999 .internal
  let giant := mkHeavyFunc 0 32 52 1 1 (.sysvExport "ixcc_par_giant_stress")
  { funcs := #[giant, leaf].map Lir.Func.splitCriticalEdges, main := 0 }

/-! ## 3. Bit-Exact Correctness & Chaos Validation Suite -/

private def require (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure () else throw (IO.userError s!"FAIL: {msg}")

private def checkBitExactOn (label : String) (p : Lir.Program) (isa : Option Select.IsaTarget) : IO Unit := do
  match Lir.Program.check p with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"{label}: generated LIR program not wellFormed: {e}")
  let cfg := mkConfig isa
  -- 1. Select: runFor vs runForPar (1, 4, 8) and selectFor vs selectForPar (1, 4, 8)
  let (xvSeq, firedSeq) ← match Select.runFor isa p with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Select.runFor failed: {e.form}: {e.reason}")
  let xvSelSeq ← match Select.selectFor isa p with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Select.selectFor failed: {e.form}: {e.reason}")
  require (xvSeq == xvSelSeq) s!"{label}: Select.runFor.1 != Select.selectFor"
  for w in [1, 4, 8] do
    let (xvPar, firedPar) ← match Select.runForPar w isa p with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Select.runForPar {w} failed: {e.form}: {e.reason}")
    require (xvPar == xvSeq) s!"{label}: Select.runForPar {w} VProgram mismatch"
    require (firedPar.toList == firedSeq.toList) s!"{label}: Select.runForPar {w} fired stats mismatch"
    let xvSelPar ← match Select.selectForPar w isa p with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Select.selectForPar {w} failed: {e.form}: {e.reason}")
    require (xvSelPar == xvSeq) s!"{label}: Select.selectForPar {w} mismatch"

  -- 2. Alloc: run vs runProducer vs runProducerPar (1, 4, 8)
  let allocSeq ← match Alloc.run cfg.env xvSeq with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Alloc.run failed: {e}")
  let allocProd ← match Alloc.runProducer cfg.env xvSeq with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Alloc.runProducer failed: {e}")
  require (allocProd.program == allocSeq.program) s!"{label}: Alloc.runProducer != Alloc.run"
  for w in [1, 4, 8] do
    let allocPar ← match Alloc.runProducerPar w cfg.env xvSeq with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Alloc.runProducerPar {w} failed: {e}")
    require (allocPar.program == allocSeq.program) s!"{label}: Alloc.runProducerPar {w} program mismatch"
    require (allocPar.outs.length == allocSeq.outs.length) s!"{label}: Alloc.runProducerPar {w} outs length mismatch"

  -- 3. Stacking: produce / run vs producePar / runPar (1, 4, 8)
  let xl := allocSeq.program
  let layoutsSeq := Stacking.produce xl
  let stackedSeq ← match Stacking.run xl layoutsSeq cfg.reps cfg.env with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Stacking.run failed: {e}")
  for w in [1, 4, 8] do
    let layoutsPar := Stacking.producePar w xl
    require (layoutsPar == layoutsSeq) s!"{label}: Stacking.producePar {w} mismatch"
    let stackedPar ← match Stacking.runPar w xl layoutsPar cfg.reps cfg.env with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Stacking.runPar {w} failed: {e}")
    require (stackedPar.program == stackedSeq.program) s!"{label}: Stacking.runPar {w} program mismatch"
    require (stackedPar.exports == stackedSeq.exports) s!"{label}: Stacking.runPar {w} exports mismatch"

  -- 4. Backend: lay, layWith, finish, compile vs Par (1, 4, 8)
  let (_, progLaySeq, expsLaySeq) ← match Backend.lay xl cfg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Backend.lay failed: {e}")
  let (stSeq, progSeq, expsSeq, planSeq) ← match Backend.layWith xl cfg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Backend.layWith failed: {e}")
  let artSeq ← match Backend.finish xl.main stSeq progSeq expsSeq cfg.provenance (some planSeq) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Backend.finish failed: {e}")
  let compSeq ← match Backend.compile p cfg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{label}: Backend.compile failed: {e}")
  require (compSeq.object.data == artSeq.object.data) s!"{label}: Backend.compile != finish"

  for w in [1, 4, 8] do
    let (_, progLayPar, expsLayPar) ← match Backend.layPar w xl cfg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Backend.layPar {w} failed: {e}")
    require (progLayPar == progLaySeq && expsLayPar == expsLaySeq) s!"{label}: Backend.layPar {w} mismatch"
    let (stPar, progPar, expsPar, planPar) ← match Backend.layWithPar w xl cfg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Backend.layWithPar {w} failed: {e}")
    require (progPar == progSeq && expsPar == expsSeq && planPar == planSeq)
      s!"{label}: Backend.layWithPar {w} mismatch"
    let artPar ← match Backend.finishPar w xl.main stPar progPar expsPar cfg.provenance (some planPar) with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Backend.finishPar {w} failed: {e}")
    require (artPar.object.data == artSeq.object.data)
      s!"{label}: Backend.finishPar {w} ELF bytes mismatch"
    let compPar ← match Backend.compilePar w p cfg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"{label}: Backend.compilePar {w} failed: {e}")
    require (compPar.object.data == compSeq.object.data)
      s!"{label}: Backend.compilePar {w} ELF bytes mismatch"

  IO.println s!"[PASS] {label}: bit-exact across seq / 1T / 4T / 8T ({p.funcs.size} funcs, {compSeq.object.size} ELF bytes)"

private def checkAllocatorChaosAndGiant : IO Unit := do
  let smallProg := mkWorkload 4 12 24
  let xvSmall ← match Select.selectFor (some .modern) smallProg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"chaos select failed: {e.form}: {e.reason}")
  let chaosConfigs : List (String × Alloc.Chaos) := [
    ("shuffle", { seed := 101, shuffle := true }),
    ("randomVictim", { seed := 202, shuffle := true, randomVictim := 4 }),
    ("extraSpill", { seed := 303, extraSpill := 5, ignoreHint := 3 }),
    ("homeUse", { seed := 404, homeUse := 4, homeDef := 4 })
  ]
  for (name, chaos) in chaosConfigs do
    let rSeq ← match Alloc.run {} xvSmall chaos with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"chaos {name} Alloc.run failed: {e}")
    let rPar ← match Alloc.runProducerPar 8 {} xvSmall chaos with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"chaos {name} Alloc.runProducerPar 8 failed: {e}")
    require (rPar.program == rSeq.program) s!"chaos {name}: par != seq"
  -- Giant single-function stress test (GraphColor + LinearScan + full Backend.compilePar)
  let giant := mkGiantStressProgram
  match Lir.Program.check giant with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"giant stress program not wellFormed: {e}")
  let xvGiant ← match Select.selectFor (some .modern) giant with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"giant select failed: {e.form}: {e.reason}")
  let t0 ← IO.monoNanosNow
  let gcRes ← match Alloc.runProducerPar 1 {} xvGiant with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"giant GraphColor Alloc failed: {e}")
  let t1 ← IO.monoNanosNow
  let lsRes ← match Alloc.runLinearScan {} xvGiant with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"giant LinearScan Alloc failed: {e}")
  let t2 ← IO.monoNanosNow
  let giantBlocks := giant.funcs[0]!.blocks.size
  let gcMs := (t1 - t0) / 1000000
  let lsMs := (t2 - t1) / 1000000
  let gcAccepted := gcRes.outcomes.all fun | .scan => true | _ => false
  let lsAccepted := lsRes.outcomes.all fun | .scan => true | _ => false
  require gcAccepted "giant stress function fell back out of GraphColor/LinearScan"
  require lsAccepted "giant stress function fell back out of LinearScan"
  let art1 ← match Backend.compilePar 1 giant (mkConfig (some .modern)) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"giant compilePar 1 failed: {e}")
  let art8 ← match Backend.compilePar 8 giant (mkConfig (some .modern)) with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"giant compilePar 8 failed: {e}")
  require (art1.object.data == art8.object.data) "giant compilePar 1 != 8"
  IO.println s!"[PASS] Allocator chaos (4 configs) + giant stress ({giantBlocks} blocks, 32 live): GraphColor={gcMs}ms, LinearScan={lsMs}ms, ELF={art1.object.size}B"

/-! ## 4. Multi-Core Wall-Time Benchmark (`1T` vs `4T` vs `8T`) -/

private def fmtMs (ns : Nat) : String :=
  let tenths := (ns + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10}ms"

private def fmtSpeedup (ns1 nsW : Nat) : String :=
  let denom := max nsW 1
  let hundredths := (ns1 * 100 + denom / 2) / denom
  let whole := hundredths / 100
  let frac := hundredths % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr}x"

private def timeIO {α : Type} (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← act
  let t1 ← IO.monoNanosNow
  pure (a, t1 - t0)

private def benchStage {α : Type} (name : String) (f : Nat → IO α) (eq : α → α → Bool) :
    IO (α × Nat × Nat × Nat) := do
  let (r1, t1) ← timeIO (f 1)
  let (r4, t4) ← timeIO (f 4)
  let (r8, t8) ← timeIO (f 8)
  require (eq r1 r4) s!"benchmark {name}: 1T != 4T"
  require (eq r1 r8) s!"benchmark {name}: 1T != 8T"
  IO.println s!"  {name}: 1T={fmtMs t1} | 4T={fmtMs t4} ({fmtSpeedup t1 t4}) | 8T={fmtMs t8} ({fmtSpeedup t1 t8})"
  pure (r1, t1, t4, t8)

def runBenchmark (nHeavy nMed nSmall : Nat) : IO Unit := do
  let prog := mkWorkload nHeavy nMed nSmall
  let totalBlocks := prog.funcs.foldl (fun acc f => acc + f.blocks.size) 0
  let totalStmts := prog.funcs.foldl (fun acc f =>
    acc + f.blocks.foldl (fun bacc b => bacc + b.body.size) 0) 0
  IO.println s!"=== Parallel Back-End Benchmark ({prog.funcs.size} funcs, {totalBlocks} LIR blocks, {totalStmts} LIR stmts) ==="
  let cfg := mkConfig (some .modern)

  let (xv, tSel1, tSel4, tSel8) ← benchStage "Xv.Select.selectForPar"
    (fun w => match Select.selectForPar w cfg.isa prog with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"selectForPar {w}: {e.form}: {e.reason}"))
    (fun a b => a == b)

  let (_, _, _, _) ← benchStage "Xv.Select.runForPar   "
    (fun w => match Select.runForPar w cfg.isa prog with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"runForPar {w}: {e.form}: {e.reason}"))
    (fun a b => a.1 == b.1 && a.2.toList == b.2.toList)

  let (allocRes, tAlloc1, tAlloc4, tAlloc8) ← benchStage "Xv.Alloc.runProducerPar"
    (fun w => match Alloc.runProducerPar w cfg.env xv with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"runProducerPar {w}: {e}"))
    (fun a b => a.program == b.program)
  let xl := allocRes.program

  let (layouts, tProd1, tProd4, tProd8) ← benchStage "Xv.Stacking.producePar"
    (fun w => pure (Stacking.producePar w xl))
    (fun a b => a == b)

  let (stacked, tStack1, tStack4, tStack8) ← benchStage "Xv.Stacking.runPar    "
    (fun w => match Stacking.runPar w xl layouts cfg.reps cfg.env with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"Stacking.runPar {w}: {e}"))
    (fun a b => a.program == b.program && a.exports == b.exports)

  let (layRes, tLay1, tLay4, tLay8) ← benchStage "Backend.layPar        "
    (fun w => match Backend.layPar w xl cfg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"layPar {w}: {e}"))
    (fun a b => a.2.1 == b.2.1 && a.2.2 == b.2.2)

  -- Sub-pass breakdown of `Backend.layPar` (tunnel, orderProduce, layoutRun)
  let (tunnelled, _, _, _) ← benchStage "  └─ Par.tunnelPar    "
    (fun w => pure (Backend.Par.tunnelPar w stacked.program))
    (· == ·)
  let (ord, _, _, _) ← benchStage "  └─ Par.orderProduce "
    (fun w => pure (Backend.Par.orderProducePar w tunnelled stacked.shape))
    (· == ·)
  let (_, _, _, _) ← benchStage "  └─ Par.layoutRunPar "
    (fun w => match Backend.Par.layoutRunPar w tunnelled stacked.shape ord with
      | .ok r => pure r.1
      | .error e => throw (IO.userError s!"layoutRunPar {w}: {e}"))
    (· == ·)

  let ((st, x86Prog, exps, plan), _, _, _) ← benchStage "Backend.layWithPar    "
    (fun w => match Backend.layWithPar w xl cfg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"layWithPar {w}: {e}"))
    (fun a b => a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2)

  let (art, tFin1, tFin4, tFin8) ← benchStage "Backend.finishPar     "
    (fun w => match Backend.finishPar w xl.main st x86Prog exps cfg.provenance (some plan) with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"finishPar {w}: {e}"))
    (fun a b => a.object.data == b.object.data)

  -- Sub-pass breakdown of `Backend.finishPar` (checkK, encodeCompact, checkWith)
  let checked ← match Backend.Par.checkKPar 8 art.program with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"checkKPar: {reprStr e}")
  let (_, _, _, _) ← benchStage "  └─ Par.checkKPar    "
    (fun w => match Backend.Par.checkKPar w art.program with
      | .ok c => pure c.program.blocks.size
      | .error e => throw (IO.userError s!"checkKPar {w}: {reprStr e}"))
    (· == ·)
  let (encOut, _, _, _) ← benchStage "  └─ Par.encodeCompact"
    (fun w => match Backend.Par.encodeCompactPar w checked art.plan with
      | .ok o => pure o
      | .error e => throw (IO.userError s!"encodeCompactPar {w}: {reprStr e}"))
    (fun a b => a.text.data == b.text.data && a.blockOffsets == b.blockOffsets)
  let (_, _, _, _) ← benchStage "  └─ Par.checkWithPar "
    (fun w => pure (Backend.Par.checkWithPar w art.program art.plan encOut))
    (· == ·)

  -- Full end-to-end compilePar
  let (compArt, tAll1, tAll4, tAll8) ← benchStage "Backend.compilePar ALL"
    (fun w => match Backend.compilePar w prog cfg with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"compilePar {w}: {e}"))
    (fun a b => a.object.data == b.object.data)

  let _ := (stacked, layRes, tProd1, tProd4, tProd8)
  let sum1 := tSel1 + tAlloc1 + tStack1 + tLay1 + tFin1
  let sum4 := tSel4 + tAlloc4 + tStack4 + tLay4 + tFin4
  let sum8 := tSel8 + tAlloc8 + tStack8 + tLay8 + tFin8
  IO.println s!"  Sum of stages: 1T={fmtMs sum1} | 4T={fmtMs sum4} ({fmtSpeedup sum1 sum4}) | 8T={fmtMs sum8} ({fmtSpeedup sum1 sum8})"
  IO.println s!"  End-to-end ELF: {compArt.object.size} bytes, {compArt.program.blocks.size} x86 blocks, 1T={fmtMs tAll1} -> 4T={fmtMs tAll4} ({fmtSpeedup tAll1 tAll4}) -> 8T={fmtMs tAll8} ({fmtSpeedup tAll1 tAll8})"

def runAll : IO Unit := do
  let smallProg := mkWorkload 4 16 44
  checkBitExactOn "isa=none (65 funcs)" smallProg none
  checkBitExactOn "isa=base (65 funcs)" smallProg (some .base)
  checkBitExactOn "isa=modern (65 funcs)" smallProg (some .modern)
  checkAllocatorChaosAndGiant
  -- Large multi-thousand-function workload: 24 heavy + 240 medium + 1200 leaf = 1,465 funcs
  runBenchmark 24 240 1200

end IxCCTests.ParBackend

def main : IO UInt32 := do
  try
    IxCCTests.ParBackend.runAll
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
