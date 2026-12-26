import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.LoopXmm
import IxCC.Xv.Select.Proof.LoopXmm
import IxCC.Xv.WellFormed
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Certified Cross-Block `XMM` Loop Promotion Tests (`IxCCTests.Xv.LoopXmmTests`)

End-to-end `#guard` suites exercising `Xv.Select.LoopXmm` across:
1. Compile-time axiom fences on `optFunc_spec`, `optFunc_sim`, `optProgram_eval_eq`, `optProgram_sim`.
2. ChaCha20-style 4-row, 10-iteration loop (`xmm0..xmm3` promoted): dynamic `vload128 + vstore128`
   drops `80 → 8`, `Xv.Program.check` passes, full `Alloc → Validate → Stacking → checkK → X86.Encode`
   succeeds, and `Xv.eval == Lir.eval` is bit-exact across all 64 state bytes.
3. AES-style 1-row, 9-iteration top-tested `while` loop (`xmm0` promoted, guarded mode):
   dynamic `vload128 + vstore128` drops `18 → 2`, full backend lowering + encoding succeeds,
   `Xv.eval == Lir.eval` is bit-exact for `N = 9`, AND zero-trip `N = 0` on an unmapped pointer
   `0xdead0000` succeeds with `.ok` (zero speculative memory accesses).
4. Negative rejection controls: `.call` in loop, aliasing store to unknown base, overlapping
   same-base store (`[base + 8]`), `.vec16` in loop, and loop-mutated `base` register.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.LoopXmmTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCC.Xv.Select.LoopXmm IxCCTests.Lir

/-! ## 0. Axiom Fences -/

/-- info: 'IxCC.Xv.Select.Proof.LoopXmm.optFunc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.LoopXmm.optFunc_spec

/-- info: 'IxCC.Xv.Select.Proof.LoopXmm.optFunc_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.LoopXmm.optFunc_sim

/-- info: 'IxCC.Xv.Select.Proof.LoopXmm.optProgram_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.LoopXmm.optProgram_eval_eq

/-- info: 'IxCC.Xv.Select.Proof.LoopXmm.optProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.LoopXmm.optProgram_sim

/-! ## 1. Pipeline, Memory, and Dynamic SIMD-Memory-Op Instrumentation Helpers -/

private def lowerAndCheck (p : VProgram) (nParams : Nat) : Bool :=
  p.wellFormed &&
  match Alloc.run {} p with
  | .error _ => false
  | .ok res =>
      match Validate.run {} p res.outs with
      | .error _ => false
      | .ok lp =>
          let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
            if g == p.main then some (List.replicate nParams .word) else none
          match Stacking.run lp (Stacking.produce lp) reps {} with
          | .error _ => false
          | .ok st =>
              match st.program.checkK with
              | .error _ => false
              | .ok checked =>
                  match X86.Encode.encode checked with
                  | .error _ => false
                  | .ok enc => enc.text.size > 0

/-- Count dynamically executed `.vec (.vload128 ..)` and `.vec (.vstore128 ..)`
instructions during an `Xv` execution trace. -/
private def countDynVecMemLoop (p : VProgram) : Nat → Xv.State → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, s, loads, stores =>
      let (dL, dS) :=
        match s.stack with
        | fr :: _ =>
            match p.funcs[fr.fn]? with
            | some f =>
                match f.blocks[fr.label]? with
                | some blk =>
                    if h : fr.pos < blk.body.size then
                      match blk.body[fr.pos]'h with
                      | .vec (.vload128 _ _) => (1, 0)
                      | .vec (.vstore128 _ _) => (0, 1)
                      | _ => (0, 0)
                    else (0, 0)
                | none => (0, 0)
            | none => (0, 0)
        | [] => (0, 0)
      match Xv.step p s with
      | .next s' _ => countDynVecMemLoop p fuel s' (loads + dL) (stores + dS)
      | .done _ => some (loads, stores)
      | .fail _ | .trap | .stuck => none

private def countDynVecMem (p : VProgram) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Option (Nat × Nat) :=
  match Xv.State.initial p args mem ctx with
  | some s0 => countDynVecMemLoop p 5000 s0 0 0
  | none => none

private def memFromU32s (words : List UInt32) : X86.Memory :=
  let m := Region.initial 12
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

private def isOkOutcome : Lir.Outcome → Bool
  | .ok _ => true
  | _ => false

/-- Remap `XMM` registers inside a `VecInst` (used to reserve `xmm0..xmm3` or `xmm0` for
promoted rows when testing exact physical register assignment). -/
private def mapVecInstXmm (f : X86.XMM → X86.XMM) : VecInst VReg → VecInst VReg
  | .vload128 d a => .vload128 (f d) a
  | .vstore128 a s => .vstore128 a (f s)
  | .vmov d s => .vmov (f d) (f s)
  | .vzero d => .vzero (f d)
  | .vbin op d s => .vbin op (f d) (f s)
  | .vshift op d imm => .vshift op (f d) imm
  | .vpshufd d s imm => .vpshufd (f d) (f s) imm
  | .vmovdFromGpr d src => .vmovdFromGpr (f d) src
  | .vmovdToGpr dst s => .vmovdToGpr dst (f s)
  | .vmovqFromGpr d src => .vmovqFromGpr (f d) src
  | .vmovqToGpr dst s => .vmovqToGpr dst (f s)
  | .vpmovmskb dst s => .vpmovmskb dst (f s)

private def shiftFuncXmms (k : Nat) (fn : Func VReg) : Func VReg :=
  let shift (x : X86.XMM) : X86.XMM :=
    if x == .xmm15 then .xmm15
    else allocXmms.getD ((X86.xmmIndex x + k) % 15) x
  { fn with
    blocks := fn.blocks.map fun b =>
      { b with
        body := b.body.map fun
          | .vec vi => .vec (mapVecInstXmm shift vi)
          | i => i } }

private def shiftProgXmms (k : Nat) (p : VProgram) : VProgram :=
  { p with funcs := p.funcs.map (shiftFuncXmms k) }

/-! ## 2. ChaCha20-Style 4-Row, 10-Iteration Loop (`80 → 8`, `xmm0..xmm3` Promoted) -/

/-- Four 16-byte rows (`[base + 0, +16, +32, +48]`) updated in-place across 10 iterations
of ARX quarter-round mixing (`a += b; d ^= a; d <<<= 16; c += d; b ^= c; b <<<= 12`). -/
private def chacha4RowLir : Lir.Program :=
  -- params: 0 = statePtr, 1 = rounds
  let loadRow (rowIdx baseV : Nat) : List Lir.Stmt :=
    (List.range 4).map fun (lane : Nat) =>
      .assign (baseV + lane)
        (.load .w32 .zero { base := some (.v 0), disp := Int.ofNat (rowIdx * 16 + lane * 4) })
  let storeRow (rowIdx baseV : Nat) : List Lir.Stmt :=
    (List.range 4).map fun (lane : Nat) =>
      .store .w32 { base := some (.v 0), disp := Int.ofNat (rowIdx * 16 + lane * 4) } (.v (baseV + lane))
  let bin4 (op : Lir.BinOp) (dst a b : Nat) : List Lir.Stmt :=
    (List.range 4).map fun (lane : Nat) =>
      .assign (dst + lane) (.bin op .w32 (.v (a + lane)) (.v (b + lane)))
  let rotl4 (dst tmpL tmpR src : Nat) (k : Nat) : List Lir.Stmt :=
    (List.range 4).flatMap fun (lane : Nat) =>
      [ .assign (tmpL + lane) (.bin .shl .w32 (.v (src + lane)) (.imm (UInt64.ofNat k))),
        .assign (tmpR + lane) (.bin .shr .w32 (.v (src + lane)) (.imm (UInt64.ofNat (32 - k)))),
        .assign (dst + lane) (.bin .or .w32 (.v (tmpL + lane)) (.v (tmpR + lane))) ]
  -- Load rows 0..3 into v10..v13, v20..v23, v30..v33, v40..v43
  let roundStmts : List Lir.Stmt :=
    loadRow 0 10 ++ loadRow 1 20 ++ loadRow 2 30 ++ loadRow 3 40 ++
    -- a1 = a + b
    bin4 .add 50 10 20 ++
    -- d1 = (d ^ a1) <<< 16
    bin4 .xor 60 40 50 ++
    rotl4 70 74 78 60 16 ++
    -- c1 = c + d1
    bin4 .add 80 30 70 ++
    -- b1 = (b ^ c1) <<< 12
    bin4 .xor 90 20 80 ++
    rotl4 100 104 108 90 12 ++
    -- Store all 4 updated rows back to [base + 0, +16, +32, +48]
    storeRow 0 50 ++ storeRow 1 100 ++ storeRow 2 80 ++ storeRow 3 70 ++
    [ .assign 200 (.bin .add .w64 (.v 2) (.imm 1)) ]
  let b0 : Lir.Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.imm 0] }
  }
  -- Direct-mode counted loop: executes `rounds` iterations (`rounds >= 1`).
  let b1 : Lir.Block := {
    params := [2]
    body := roundStmts.toArray
    term := .br .ult .w64 (.v 200) (.v 1) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Lir.Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.v 200] }
  }
  let b3 : Lir.Block := {
    params := []
    body := #[]
    term := .ret [.v 200]
  }
  { funcs := #[{ name := "chacha_loop", conv := .sysvExport "chacha_loop",
                 params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

private def sampleState16 : X86.Memory :=
  memFromU32s [
    0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
    0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
    0x00000001, 0x09000000, 0x4a000000, 0x00000000
  ]

-- Select and run all pre-`LoopXmm` passes (`zero16 → SinkJump → RegSimd → RegSimdMulti → RegSimdU8 → RegSimdU64`).
private def selectPreLoopXmm (p : Lir.Program) : Except Select.Error VProgram := do
  let (funcs, _) ← (Select.selectFuncs false p.funcs.toList.zipIdx).run {}
  let funcs' := funcs.map fun vf =>
    RegSimdU64.optFunc (RegSimdU8.optFunc (RegSimdMulti.optFunc (RegSimd.optFunc (SinkJump.optFunc (Vec16.optFuncLinear vf)))))
  return { funcs := funcs'.toArray, main := p.main }

-- Test 2a: Pre-`LoopXmm` → `LoopXmm.optProgram` on 4-row 10-iteration loop, plus live `Select.select`:
-- verifies `80 → 8` dynamic vload128+vstore128 ops, `validateLoopXmm`, full backend lowering + encode,
-- and bit-exact `Xv.eval == Lir.eval` across all 16 `u32` state words.
private def _guard_1 (_ : Unit) : Bool :=
  match selectPreLoopXmm chacha4RowLir, Select.select chacha4RowLir with
  | .ok vp0, .ok vpLive =>
      let vpOpt := LoopXmm.optProgram vp0
      let planOk :=
        match vp0.funcs[0]? >>= LoopXmm.findPlan? with
        | some plan =>
            LoopXmm.validateLoopXmm vp0.funcs[0]! plan &&
            plan.rows.length == 4 &&
            !plan.guarded
        | none => false
      let dynBefore := countDynVecMem vp0 [Region.heap, 10] sampleState16 Region.ctx
      let dynAfter := countDynVecMem vpOpt [Region.heap, 10] sampleState16 Region.ctx
      let dynLive := countDynVecMem vpLive [Region.heap, 10] sampleState16 Region.ctx
      planOk &&
      dynBefore == some (40, 40) &&
      dynAfter == some (4, 4) &&
      dynLive == some (4, 4) &&
      lowerAndCheck vpOpt 2 &&
      lowerAndCheck vpLive 2 &&
      sameDoneMem Region.heap 16
        (Xv.eval vpOpt 500 [Region.heap, 10] sampleState16 Region.ctx)
        (Lir.eval chacha4RowLir 500 [Region.heap, 10] sampleState16 Region.ctx) &&
      sameDoneMem Region.heap 16
        (Xv.eval vpLive 500 [Region.heap, 10] sampleState16 Region.ctx)
        (Lir.eval chacha4RowLir 500 [Region.heap, 10] sampleState16 Region.ctx)
  | _, _ => false

-- Test 2b: Same 4-row 10-iteration loop with body scratch shifted off `xmm0..xmm3`:
-- verifies `findPlan?` assigns dedicated physical registers `[xmm0, xmm1, xmm2, xmm3]`,
-- `80 → 8` dynamic memory ops, full backend lowering + encode, and bit-exact `Xv.eval == Lir.eval`.
private def _guard_2 (_ : Unit) : Bool :=
  match selectPreLoopXmm chacha4RowLir with
  | .error _ => false
  | .ok vpRaw =>
      let vp0 := shiftProgXmms 4 vpRaw
      let vpOpt := LoopXmm.optProgram vp0
      let planOk :=
        match vp0.funcs[0]? >>= LoopXmm.findPlan? with
        | some plan =>
            LoopXmm.validateLoopXmm vp0.funcs[0]! plan &&
            plan.rows.map (·.reg) == [.xmm0, .xmm1, .xmm2, .xmm3]
        | none => false
      let dynBefore := countDynVecMem vp0 [Region.heap, 10] sampleState16 Region.ctx
      let dynAfter := countDynVecMem vpOpt [Region.heap, 10] sampleState16 Region.ctx
      planOk &&
      dynBefore == some (40, 40) &&
      dynAfter == some (4, 4) &&
      lowerAndCheck vpOpt 2 &&
      sameDoneMem Region.heap 16
        (Xv.eval vpOpt 500 [Region.heap, 10] sampleState16 Region.ctx)
        (Lir.eval chacha4RowLir 500 [Region.heap, 10] sampleState16 Region.ctx)

/-! ## 3. AES-Style 1-Row, 9-Iteration Top-Tested `while` Loop (`18 → 2`, `xmm0`, `N = 0` Safe) -/

/-- Top-tested `while (i < n)` 1-row 16-byte loop (`[base + 0]`), guarded on entry so `n = 0`
never executes speculative memory accesses even on an unmapped pointer. -/
private def aes1RowWhileLir : Lir.Program :=
  -- params: 0 = statePtr, 1 = rounds
  -- b0: jump b1(0)
  -- b1(2 = i): br (i < rounds) b2 b3
  -- b2: load 4 u32 lanes at [statePtr + 0..12], mix with shl/xor/add, store back; i' = i + 1; jump b1(i')
  -- b3: ret i
  let loads : List Lir.Stmt :=
    (List.range 4).map fun (lane : Nat) =>
      .assign (10 + lane) (.load .w32 .zero { base := some (.v 0), disp := Int.ofNat (lane * 4) })
  let ops : List Lir.Stmt :=
    ((List.range 4).map fun (lane : Nat) =>
      .assign (20 + lane) (.bin .shl .w32 (.v (10 + lane)) (.imm 3))) ++
    ((List.range 4).map fun (lane : Nat) =>
      .assign (30 + lane) (.bin .xor .w32 (.v (10 + lane)) (.v (20 + lane)))) ++
    ((List.range 4).map fun (lane : Nat) =>
      .assign (40 + lane) (.bin .add .w32 (.v (30 + lane)) (.v (10 + lane))))
  let stores : List Lir.Stmt :=
    (List.range 4).map fun (lane : Nat) =>
      .store .w32 { base := some (.v 0), disp := Int.ofNat (lane * 4) } (.v (40 + lane))
  let bodyStmts : List Lir.Stmt :=
    loads ++ ops ++ stores ++
    [ .assign 50 (.bin .add .w64 (.v 2) (.imm 1)) ]
  let b0 : Lir.Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.imm 0] }
  }
  let b1 : Lir.Block := {
    params := [2]
    body := #[]
    term := .br .ult .w64 (.v 2) (.v 1) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Lir.Block := {
    params := []
    body := bodyStmts.toArray
    term := .jump { target := 1, args := [.v 50] }
  }
  let b3 : Lir.Block := {
    params := []
    body := #[]
    term := .ret [.v 1]
  }
  { funcs := #[{ name := "aes_while", conv := .sysvExport "aes_while",
                 params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

-- Test 3a: Guarded 1-row 9-iteration loop with `xmm0` promoted (`18 → 2`), full lowering + encode,
-- bit-exact `Xv.eval == Lir.eval` at `N = 9`, AND zero-trip `N = 0` on unmapped pointer `0xdead0000`
-- (both standalone pre-`LoopXmm` and live `Select.select`).
private def _guard_3 (_ : Unit) : Bool :=
  match selectPreLoopXmm aes1RowWhileLir, Select.select aes1RowWhileLir with
  | .ok vpRaw, .ok vpLive =>
      let vp0 := shiftProgXmms 1 vpRaw
      let vpOpt := LoopXmm.optProgram vp0
      let planOk :=
        match vp0.funcs[0]? >>= LoopXmm.findPlan? with
        | some plan =>
            LoopXmm.validateLoopXmm vp0.funcs[0]! plan &&
            plan.guarded &&
            plan.rows.map (·.reg) == [.xmm0]
        | none => false
      let dynBefore := countDynVecMem vp0 [Region.heap, 9] sampleState16 Region.ctx
      let dynAfter := countDynVecMem vpOpt [Region.heap, 9] sampleState16 Region.ctx
      let dynLive := countDynVecMem vpLive [Region.heap, 9] sampleState16 Region.ctx
      let unmappedPtr : Word := 0xdead0000
      let zeroTripOpt := Xv.eval vpOpt 500 [unmappedPtr, 0] sampleState16 Region.ctx
      let zeroTripLive := Xv.eval vpLive 500 [unmappedPtr, 0] sampleState16 Region.ctx
      let zeroTripLir := Lir.eval aes1RowWhileLir 500 [unmappedPtr, 0] sampleState16 Region.ctx
      let dynZeroTrip := countDynVecMem vpOpt [unmappedPtr, 0] sampleState16 Region.ctx
      let dynZeroTripLive := countDynVecMem vpLive [unmappedPtr, 0] sampleState16 Region.ctx
      planOk &&
      dynBefore == some (9, 9) &&
      dynAfter == some (1, 1) &&
      dynLive == some (1, 1) &&
      dynZeroTrip == some (0, 0) &&
      dynZeroTripLive == some (0, 0) &&
      lowerAndCheck vpOpt 2 &&
      lowerAndCheck vpLive 2 &&
      sameDoneMem Region.heap 4
        (Xv.eval vpOpt 500 [Region.heap, 9] sampleState16 Region.ctx)
        (Lir.eval aes1RowWhileLir 500 [Region.heap, 9] sampleState16 Region.ctx) &&
      sameDoneMem Region.heap 4
        (Xv.eval vpLive 500 [Region.heap, 9] sampleState16 Region.ctx)
        (Lir.eval aes1RowWhileLir 500 [Region.heap, 9] sampleState16 Region.ctx) &&
      isOkOutcome zeroTripOpt &&
      isOkOutcome zeroTripLive &&
      sameDoneMem Region.heap 4 zeroTripOpt zeroTripLir &&
      sameDoneMem Region.heap 4 zeroTripLive zeroTripLir
  | _, _ => false

/-! ## 4. Negative Rejection Controls (Call, Aliasing Store, Overlapping Store, `.vec16`, Mutated Base) -/

/-- Helper: inject one extra instruction into block `2` (the loop body of `aes1RowWhileLir`)
and assert `LoopXmm.findPlan? == none`, `optFunc f == f`, and `validateLoopXmm` rejects the
original valid plan on the mutated function. -/
private def checkRejectedWithInst (extra : Inst VReg) : Bool :=
  match selectPreLoopXmm aes1RowWhileLir with
  | .error _ => false
  | .ok vpRaw =>
      let vp0 := shiftProgXmms 1 vpRaw
      match vp0.funcs[0]? with
      | none => false
      | some f0 =>
          match LoopXmm.findPlan? f0 with
          | none => false
          | some goodPlan =>
              let fBad : Func VReg :=
                { f0 with
                  blocks := f0.blocks.modify 2 fun b => { b with body := b.body.push extra } }
              LoopXmm.findPlan? fBad == none &&
              !LoopXmm.validateLoopXmm fBad goodPlan &&
              LoopXmm.optFunc fBad == fBad

-- Negative 1: `.call` inside the loop must be rejected.
private def _guard_4 (_ : Unit) : Bool :=
  checkRejectedWithInst (.call 0 [] [])

-- Negative 2: Aliasing store through an unknown pointer (`base := some (.r 1)` ≠ `r 0`) must be rejected.
private def _guard_5 (_ : Unit) : Bool :=
  checkRejectedWithInst (.vec (.vstore128 { base := some (.r 1), disp := 0 } .xmm2))

-- Negative 3: Overlapping same-base store `[base + 8]` (overlaps `[base + 0, +16)`) must be rejected.
private def _guard_6 (_ : Unit) : Bool :=
  checkRejectedWithInst (.vec (.vstore128 { base := some (.r 0), disp := 8 } .xmm2))

-- Negative 4: `.vec16` inside the loop must be rejected.
private def _guard_7 (_ : Unit) : Bool :=
  checkRejectedWithInst (.vec16 .xor16 { base := some (.r 0), disp := 32 }
    (some { base := some (.r 0), disp := 32 }) (some { base := some (.r 0), disp := 48 }))

-- Negative 5: Loop mutating `base` register (`v0` redefined inside the loop body) must be rejected.
private def _guard_8 (_ : Unit) : Bool :=
  checkRejectedWithInst (.move 0 1)


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.LoopXmmTests"
  r.check "L229" (_guard_1 ())
  r.check "L260" (_guard_2 ())
  r.check "L334" (_guard_3 ())
  r.check "L399" (_guard_4 ())
  r.check "L402" (_guard_5 ())
  r.check "L405" (_guard_6 ())
  r.check "L408" (_guard_7 ())
  r.check "L412" (_guard_8 ())
  r.finish

end IxCCTests.Xv.LoopXmmTests
