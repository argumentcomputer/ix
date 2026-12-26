import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.RegSimdMulti
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Certified Multi-Base & Indexed 128-bit SSE2 SLP Tests (`IxCCTests.Xv.RegSimdMultiTests`)

End-to-end `#guard` controls exercising `RegSimdMulti.optProgram` across the full
backend (`Select → RegSimdMulti → Alloc → Validate → Stacking → checkK → X86.Encode`)
and verifying bit-exact `Xv.eval == Lir.eval` on both disjoint (fast SSE2) and
overlapping (guarded scalar fallback) memory layouts:
1. 3-point indexed overlapping `u32` stencil (`out[i+k] = src[i+k-1] + (src[i+k] <<< 1) + src[i+k+1]`).
2. 2-array indexed elementwise add (`dst[i+k] += src[i+k]`).
3. 2-array read-then-write XOR (`out[0..7] = src[0..7] ^^^ src[8..15]`) — zero-guard fast path.
4. Single-base indexed in-place map (`a[i+k] = (a[i+k] <<< 3) ^^^ a[i+k]`) — zero-guard fast path.
5. Multi-iteration guarded indexed loop with backward edge & shifted exit block.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.RegSimdMultiTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCCTests.Lir

private def lowerAndCheck (p : VProgram) (nParams : Nat) : Bool :=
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

private def countVecInsts (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc2 b =>
      b.body.toList.foldl (init := acc2) fun acc3 i =>
        match i with | .vec _ => acc3 + 1 | _ => acc3

private def totalBlocks (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f => acc + f.blocks.size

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

private def checkMultiEval (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (readBase : Word) (readCount : Nat) (checkVp : VProgram → Bool) : Bool :=
  match Select.select p with
  | .error _ => false
  | .ok vp =>
      checkVp vp &&
      lowerAndCheck vp args.length &&
      sameDoneMem readBase readCount
        (Xv.eval vp 500 args mem Region.ctx)
        (Lir.eval p 500 args mem Region.ctx)

/-! ## 1. 3-point indexed overlapping `u32` stencil (guarded) -/

private def stencil3Prog : Lir.Program :=
  -- params: 0 = dst, 1 = src, 2 = idx
  let mkLane (k : Nat) : List Lir.Stmt :=
    let baseV := 10 + k * 8
    let d0 : Int := 4 * k
    let d1 : Int := 4 * (k + 1)
    let d2 : Int := 4 * (k + 2)
    [ .assign (baseV + 0) (.load .w32 .zero { base := some (.v 1), index := some (2, .four), disp := d0 }),
      .assign (baseV + 1) (.load .w32 .zero { base := some (.v 1), index := some (2, .four), disp := d1 }),
      .assign (baseV + 2) (.bin .shl .w32 (.v (baseV + 1)) (.imm 1)),
      .assign (baseV + 3) (.bin .add .w32 (.v (baseV + 0)) (.v (baseV + 2))),
      .assign (baseV + 4) (.load .w32 .zero { base := some (.v 1), index := some (2, .four), disp := d2 }),
      .assign (baseV + 5) (.bin .add .w32 (.v (baseV + 3)) (.v (baseV + 4))),
      .store .w32 { base := some (.v 0), index := some (2, .four), disp := d0 } (.v (baseV + 5)) ]
  let b0 : Lir.Block := {
    params := []
    body := (mkLane 0 ++ mkLane 1 ++ mkLane 2 ++ mkLane 3).toArray
    term := .ret [.v 2]
  }
  { funcs := #[{ name := "stencil3", conv := .sysvExport "stencil3", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

private def sampleU32Mem : X86.Memory :=
  memFromU32s [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
               100, 200, 300, 400, 500, 600, 700, 800]

-- Disjoint dst and src (fast SSE2 path): 4 blocks (guard/fast/slow/join), 7 vec ops
private def _guard_1 (_ : Unit) : Bool :=
  checkMultiEval stencil3Prog [Region.heap + 64, Region.heap, 1] sampleU32Mem
    (Region.heap + 64) 8 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 7

-- Overlapping dst == src (guarded scalar fallback): exact sequential semantics!
private def _guard_2 (_ : Unit) : Bool :=
  checkMultiEval stencil3Prog [Region.heap, Region.heap, 1] sampleU32Mem
    Region.heap 12 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 7

-- Partial overlap dst == src + 4 (guarded scalar fallback): exact sequential semantics!
private def _guard_3 (_ : Unit) : Bool :=
  checkMultiEval stencil3Prog [Region.heap + 4, Region.heap, 1] sampleU32Mem
    Region.heap 12 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 7

/-! ## 2. 2-array indexed elementwise add (`dst[i+k] += src[i+k]`, guarded) -/

private def addInitProg : Lir.Program :=
  let mkLane (k : Nat) : List Lir.Stmt :=
    let baseV := 10 + k * 4
    let d : Int := 24 + 4 * k
    [ .assign (baseV + 0) (.load .w32 .zero { base := some (.v 0), index := some (2, .four), disp := d }),
      .assign (baseV + 1) (.load .w32 .zero { base := some (.v 1), index := some (2, .four), disp := d }),
      .assign (baseV + 2) (.bin .add .w32 (.v (baseV + 0)) (.v (baseV + 1))),
      .store .w32 { base := some (.v 0), index := some (2, .four), disp := d } (.v (baseV + 2)) ]
  let b0 : Lir.Block := {
    params := []
    body := (mkLane 0 ++ mkLane 1 ++ mkLane 2 ++ mkLane 3).toArray
    term := .ret [.v 0]
  }
  { funcs := #[{ name := "add_init", conv := .sysvExport "add_init", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

-- Disjoint
private def _guard_4 (_ : Unit) : Bool :=
  checkMultiEval addInitProg [Region.heap + 64, Region.heap, 0] sampleU32Mem
    (Region.heap + 64) 12 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 4

-- Overlapping (dst = src + 4)
private def _guard_5 (_ : Unit) : Bool :=
  checkMultiEval addInitProg [Region.heap + 4, Region.heap, 0] sampleU32Mem
    Region.heap 16 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 4

/-! ## 3. 2-array read-then-write XOR (zero-guard fast path!) -/

private def xorReadThenWriteProg : Lir.Program :=
  -- params: 0 = dst, 1 = src; reads all 8 words from src[0..7] before writing dst[0..3]
  let loads : List Lir.Stmt :=
    (List.range 4).flatMap fun (k : Nat) =>
      let d1 : Int := 4 * k
      let d2 : Int := 16 + 4 * k
      [ .assign (10 + k) (.load .w32 .zero { base := some (.v 1), disp := d1 }),
        .assign (20 + k) (.load .w32 .zero { base := some (.v 1), disp := d2 }),
        .assign (30 + k) (.bin .xor .w32 (.v (10 + k)) (.v (20 + k))) ]
  let stores : List Lir.Stmt :=
    (List.range 4).map fun (k : Nat) =>
      .store .w32 { base := some (.v 0), disp := (4 * k : Int) } (.v (30 + k))
  let b0 : Lir.Block := {
    params := []
    body := (loads ++ stores).toArray
    term := .ret [.v 0]
  }
  { funcs := #[{ name := "xor_rtw", conv := .sysvExport "xor_rtw", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

-- Zero guard (still 1 block!) even when dst overlaps src!
private def _guard_6 (_ : Unit) : Bool :=
  checkMultiEval xorReadThenWriteProg [Region.heap + 64, Region.heap] sampleU32Mem
    (Region.heap + 64) 8 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 4

private def _guard_7 (_ : Unit) : Bool :=
  checkMultiEval xorReadThenWriteProg [Region.heap + 4, Region.heap] sampleU32Mem
    Region.heap 10 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 4

/-! ## 4. Single-base indexed in-place map (zero-guard fast path!) -/

private def indexedInplaceProg : Lir.Program :=
  let mkLane (k : Nat) : List Lir.Stmt :=
    let baseV := 10 + k * 4
    let d : Int := 4 * k
    [ .assign (baseV + 0) (.load .w32 .zero { base := some (.v 0), index := some (1, .four), disp := d }),
      .assign (baseV + 1) (.bin .shl .w32 (.v (baseV + 0)) (.imm 3)),
      .assign (baseV + 2) (.bin .xor .w32 (.v (baseV + 0)) (.v (baseV + 1))),
      .store .w32 { base := some (.v 0), index := some (1, .four), disp := d } (.v (baseV + 2)) ]
  let b0 : Lir.Block := {
    params := []
    body := (mkLane 0 ++ mkLane 1 ++ mkLane 2 ++ mkLane 3).toArray
    term := .ret [.v 1]
  }
  { funcs := #[{ name := "idx_inplace", conv := .sysvExport "idx_inplace", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_8 (_ : Unit) : Bool :=
  checkMultiEval indexedInplaceProg [Region.heap, 2] sampleU32Mem
    Region.heap 10 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 5

/-! ## 5. Multi-iteration guarded indexed loop (backward edge + shifted exit) -/

private def stencilLoopProg : Lir.Program :=
  -- params: 0 = dst, 1 = src, 2 = n (multiple of 4)
  -- b0: jump b1(0)
  -- b1(3 = i): stencil 4 lanes at index i; i' := i + 4; br (i' < n) b1(i') b2(i')
  -- b2(4 = res): ret res
  let mkLane (k : Nat) : List Lir.Stmt :=
    let baseV := 10 + k * 8
    let d0 : Int := 4 * k
    let d1 : Int := 4 * (k + 1)
    let d2 : Int := 4 * (k + 2)
    [ .assign (baseV + 0) (.load .w32 .zero { base := some (.v 1), index := some (3, .four), disp := d0 }),
      .assign (baseV + 1) (.load .w32 .zero { base := some (.v 1), index := some (3, .four), disp := d1 }),
      .assign (baseV + 2) (.bin .shl .w32 (.v (baseV + 1)) (.imm 1)),
      .assign (baseV + 3) (.bin .add .w32 (.v (baseV + 0)) (.v (baseV + 2))),
      .assign (baseV + 4) (.load .w32 .zero { base := some (.v 1), index := some (3, .four), disp := d2 }),
      .assign (baseV + 5) (.bin .add .w32 (.v (baseV + 3)) (.v (baseV + 4))),
      .store .w32 { base := some (.v 0), index := some (3, .four), disp := d0 } (.v (baseV + 5)) ]
  let b0 : Lir.Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.imm 0] }
  }
  let b1 : Lir.Block := {
    params := [3]
    body := (mkLane 0 ++ mkLane 1 ++ mkLane 2 ++ mkLane 3 ++
      [Lir.Stmt.assign 50 (.bin .add .w64 (.v 3) (.imm 4))]).toArray
    term := .br .ult .w64 (.v 50) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Lir.Block := {
    params := []
    body := #[]
    term := .jump { target := 1, args := [.v 50] }
  }
  let b3 : Lir.Block := {
    params := []
    body := #[]
    term := .ret [.v 50]
  }
  { funcs := #[{ name := "stencil_loop", conv := .sysvExport "stencil_loop", params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

-- 3 iterations (n = 12), disjoint
private def _guard_9 (_ : Unit) : Bool :=
  checkMultiEval stencilLoopProg [Region.heap + 64, Region.heap, 12] sampleU32Mem
    (Region.heap + 64) 14 fun vp =>
    totalBlocks vp == 7 && countVecInsts vp == 7

-- 3 iterations (n = 12), overlapping (dst == src)
private def _guard_10 (_ : Unit) : Bool :=
  checkMultiEval stencilLoopProg [Region.heap, Region.heap, 12] sampleU32Mem
    Region.heap 14 fun vp =>
    totalBlocks vp == 7 && countVecInsts vp == 7


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.RegSimdMultiTests"
  r.check "L111" (_guard_1 ())
  r.check "L116" (_guard_2 ())
  r.check "L121" (_guard_3 ())
  r.check "L143" (_guard_4 ())
  r.check "L148" (_guard_5 ())
  r.check "L174" (_guard_6 ())
  r.check "L178" (_guard_7 ())
  r.check "L199" (_guard_8 ())
  r.check "L246" (_guard_9 ())
  r.check "L251" (_guard_10 ())
  r.finish

end IxCCTests.Xv.RegSimdMultiTests
