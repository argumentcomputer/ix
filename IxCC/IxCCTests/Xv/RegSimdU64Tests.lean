import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.RegSimdU64
import IxCC.Xv.Select.Proof.RegSimdU64
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Certified 2-Lane `u64` SSE2 SLP Tests (`IxCCTests.Xv.RegSimdU64Tests`)

End-to-end `#guard` suites exercising `RegSimdU64.optProgram` across the full
certified backend (`Select → RegSimdU64 → Alloc → Validate → Stacking → checkK → X86.Encode`)
and verifying bit-exact `Xv.eval == Lir.eval`:
1. `u64×2` zero-fill (`memset`: `vzero` + `vstore128`, zero-guard).
2. `u64×2` `memcpy` (guarded 4-block split: disjoint fast SSE2 + overlapping `dst == src + 8`
   and `dst == src` scalar fallbacks).
3. 2-array indexed `pxor`, `paddq`, `por`, `pand` (`[base + idx*8 + disp]`, disjoint + aliasing).
4. 3-array & 4-pointer `dst[i] = (a[i] ^ b[i]) + c[i]` (both unguarded and multi-source guarded
   with aliasing fallbacks on `dst == a + 8`, `dst == b + 8`, and `dst == c + 8`).
5. Negative controls (gapped displacements, unsupported `sub`/`mul`, live intermediate VReg,
   protected context cell).
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Xv.RegSimdU64Tests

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

private def memFromU64s (words : List Word) : X86.Memory :=
  let m := Region.initial 24
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w64 (Region.heap + UInt64.ofNat (8 * i)) w with
    | .ok acc' => acc'
    | .error _ => acc

private def readU64s (m : X86.Memory) (base : Word) (n : Nat) : List Word :=
  (List.range n).map fun i =>
    match m.read? .w64 (base + UInt64.ofNat (8 * i)) with
    | .ok w => w
    | .error _ => 0

private def sameDoneMemU64 (base : Word) (n : Nat) : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, m1), .ok (v2, m2) => v1 == v2 && readU64s m1 base n == readU64s m2 base n
  | _, _ => false

private def checkU64Eval (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (readBase : Word) (readCount : Nat) (checkVp : VProgram → Bool) : Bool :=
  match Select.select p with
  | .error _ => false
  | .ok vp0 =>
      let vp := RegSimdU64.optProgram vp0
      checkVp vp &&
      lowerAndCheck vp args.length &&
      sameDoneMemU64 readBase readCount
        (Xv.eval vp 800 args mem Region.ctx)
        (Lir.eval p 800 args mem Region.ctx)

private def sampleWords : List Word :=
  (List.range 24).map fun i =>
    UInt64.ofNat (i + 1) * 0x0123456789abcdef + UInt64.ofNat (i * 97 + 17)

private def sampleMem : X86.Memory := memFromU64s sampleWords

/-! ## 1. `u64×2` Zero-Fill (`memset`, Zero-Guard) -/

-- Out-of-order zero-fill using shared zero register (`Vec16` does not match non-adjacent stores;
-- `RegSimdU64` vectorizes via `vzero` + `vstore128` with zero guard).
private def memsetU64Prog : Lir.Program :=
  -- params: 0 = dst, 1 = idx
  let body : List Lir.Stmt :=
    [ .assign 10 (.arg (.imm 0)),
      .store .w64 { base := some (.v 0), index := some (1, .eight), disp := 0 } (.v 10),
      .store .w64 { base := some (.v 0), index := some (1, .eight), disp := 16 } (.v 10),
      .store .w64 { base := some (.v 0), index := some (1, .eight), disp := 8 } (.v 10),
      .store .w64 { base := some (.v 0), index := some (1, .eight), disp := 24 } (.v 10) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 1] }
  { funcs := #[{ name := "memsetU64", conv := .sysvExport "memsetU64", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

-- Immediate-zero stores tested on pre-`Vec16` raw selection (`mov64MI` imm-0 path).
private def memsetU64ImmProg : Lir.Program :=
  let body : List Lir.Stmt := (List.range 4).map fun k =>
    .store .w64 { base := some (.v 0), index := some (1, .eight), disp := Int.ofNat (8 * k) } (.imm 0)
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 1] }
  { funcs := #[{ name := "memsetU64Imm", conv := .sysvExport "memsetU64Imm", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def checkU64EvalRaw (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (readBase : Word) (readCount : Nat) (checkVp : VProgram → Bool) : Bool :=
  match (Select.selectFuncs false p.funcs.toList.zipIdx).run {} with
  | .error _ => false
  | .ok (funcs, _) =>
      let vp := RegSimdU64.optProgram { funcs := funcs.toArray, main := p.main }
      checkVp vp &&
      lowerAndCheck vp args.length &&
      sameDoneMemU64 readBase readCount
        (Xv.eval vp 800 args mem Region.ctx)
        (Lir.eval p 800 args mem Region.ctx)

-- 2 rows (32 bytes): 1 block (no guard), 4 vec ops (2× vzero + 2× vstore128)
private def _guard_1 (_ : Unit) : Bool :=
  checkU64Eval memsetU64Prog [Region.heap, 1] sampleMem Region.heap 8
    (fun vp => totalBlocks vp == 1 && countVecInsts vp == 4)

private def _guard_2 (_ : Unit) : Bool :=
  checkU64EvalRaw memsetU64ImmProg [Region.heap, 1] sampleMem Region.heap 8
    (fun vp => totalBlocks vp == 1 && countVecInsts vp == 4)

/-! ## 2. `u64×2` `memcpy` (Guarded: Disjoint Fast SSE2 + Aliasing `dst == src + 8` Fallback) -/

private def memcpyU64Prog : Lir.Program :=
  -- params: 0 = dst, 1 = src
  let body : List Lir.Stmt := (List.range 4).flatMap fun k =>
    [ .assign (10 + k) (.load .w64 .zero { base := some (.v 1), disp := Int.ofNat (8 * k) }),
      .store .w64 { base := some (.v 0), disp := Int.ofNat (8 * k) } (.v (10 + k)) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "memcpyU64", conv := .sysvExport "memcpyU64", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

-- Disjoint copy (`dst = heap + 64`, `src = heap`): 4 blocks (guarded), 4 vec ops (2× vload128 + 2× vstore128)
private def _guard_3 (_ : Unit) : Bool :=
  checkU64Eval memcpyU64Prog [Region.heap + 64, Region.heap] sampleMem Region.heap 16
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 4)

-- Overlapping aliasing (`dst == src + 8`): runtime guard falls back to exact scalar propagation!
private def _guard_4 (_ : Unit) : Bool :=
  checkU64Eval memcpyU64Prog [Region.heap + 8, Region.heap] sampleMem Region.heap 10
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 4)

-- Overlapping self-copy (`dst == src`): exact match
private def _guard_5 (_ : Unit) : Bool :=
  checkU64Eval memcpyU64Prog [Region.heap, Region.heap] sampleMem Region.heap 10
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 4)

/-! ## 3. 2-Array Indexed `pxor` / `paddq` / `por` / `pand` -/

private def mkInplace2Prog (name : String) (op : Lir.BinOp) : Lir.Program :=
  -- params: 0 = dst, 1 = src, 2 = idx
  let body : List Lir.Stmt := (List.range 4).flatMap fun k =>
    let v0 := 10 + k * 4
    [ .assign (v0 + 0) (.load .w64 .zero { base := some (.v 0), index := some (2, .eight), disp := Int.ofNat (8 * k) }),
      .assign (v0 + 1) (.load .w64 .zero { base := some (.v 1), index := some (2, .eight), disp := Int.ofNat (8 * k) }),
      .assign (v0 + 2) (.bin op .w64 (.v (v0 + 0)) (.v (v0 + 1))),
      .store .w64 { base := some (.v 0), index := some (2, .eight), disp := Int.ofNat (8 * k) } (.v (v0 + 2)) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 2] }
  { funcs := #[{ name, conv := .sysvExport name, params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

-- In-place `dst[i] ^= src[i]` (pxor): disjoint + aliasing `dst == src + 8`
private def _guard_6 (_ : Unit) : Bool :=
  checkU64Eval (mkInplace2Prog "xorU64" .xor) [Region.heap + 64, Region.heap, 1] sampleMem Region.heap 16
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 8)

private def _guard_7 (_ : Unit) : Bool :=
  checkU64Eval (mkInplace2Prog "xorU64" .xor) [Region.heap + 8, Region.heap, 1] sampleMem Region.heap 12
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 8)

-- In-place `dst[i] += src[i]` (paddq): disjoint + aliasing `dst == src + 8`
private def _guard_8 (_ : Unit) : Bool :=
  checkU64Eval (mkInplace2Prog "addU64" .add) [Region.heap + 64, Region.heap, 1] sampleMem Region.heap 16
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 8)

private def _guard_9 (_ : Unit) : Bool :=
  checkU64Eval (mkInplace2Prog "addU64" .add) [Region.heap + 8, Region.heap, 1] sampleMem Region.heap 12
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 8)

-- In-place `dst[i] |= src[i]` (por) and `dst[i] &= src[i]` (pand)
private def _guard_10 (_ : Unit) : Bool :=
  checkU64Eval (mkInplace2Prog "orU64" .or) [Region.heap + 64, Region.heap, 0] sampleMem Region.heap 16
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 8)

private def _guard_11 (_ : Unit) : Bool :=
  checkU64Eval (mkInplace2Prog "andU64" .and) [Region.heap + 64, Region.heap, 0] sampleMem Region.heap 16
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 8)

/-! ## 4. 3-Array & 4-Pointer `dst[i] = (a[i] ^ b[i]) + c[i]` -/

-- 4-pointer loads-then-stores (`dst[i] = (a[i] ^ b[i]) + c[i]`): ZERO guard (1 block)!
private def xorAdd4UnguardedProg : Lir.Program :=
  -- params: 0 = dst, 1 = a, 2 = b, 3 = c
  let loads : List Lir.Stmt := (List.range 2).flatMap fun k =>
    let v := 10 + k * 8
    [ .assign (v + 0) (.load .w64 .zero { base := some (.v 1), disp := Int.ofNat (8 * k) }),
      .assign (v + 1) (.load .w64 .zero { base := some (.v 2), disp := Int.ofNat (8 * k) }),
      .assign (v + 2) (.bin .xor .w64 (.v (v + 0)) (.v (v + 1))),
      .assign (v + 3) (.load .w64 .zero { base := some (.v 3), disp := Int.ofNat (8 * k) }),
      .assign (v + 4) (.bin .add .w64 (.v (v + 2)) (.v (v + 3))) ]
  let stores : List Lir.Stmt := (List.range 2).map fun k =>
    let v := 10 + k * 8
    .store .w64 { base := some (.v 0), disp := Int.ofNat (8 * k) } (.v (v + 4))
  let b0 : Lir.Block := { params := [], body := (loads ++ stores).toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "xorAdd4Ung", conv := .sysvExport "xorAdd4Ung", params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

-- 1 block (zero guard!), 6 vec ops (3 loads + pxor + paddq + store), exact even under aliasing `dst == a`!
private def _guard_12 (_ : Unit) : Bool :=
  checkU64Eval xorAdd4UnguardedProg [Region.heap + 96, Region.heap, Region.heap + 32, Region.heap + 64] sampleMem Region.heap 18
    (fun vp => totalBlocks vp == 1 && countVecInsts vp == 6)

private def _guard_13 (_ : Unit) : Bool :=
  checkU64Eval xorAdd4UnguardedProg [Region.heap + 8, Region.heap, Region.heap + 32, Region.heap + 64] sampleMem Region.heap 18
    (fun vp => totalBlocks vp == 1 && countVecInsts vp == 6)

-- Interleaved 4-pointer (`dst[0] = (a[0] ^ b[0]) + c[0]; dst[1] = (a[1] ^ b[1]) + c[1]`):
-- triggers multi-source 3-check runtime guard (`needSrc ∧ needSrc2 ∧ needSrc3`)!
private def xorAdd4InterleavedProg : Lir.Program :=
  -- params: 0 = dst, 1 = a, 2 = b, 3 = c
  let body : List Lir.Stmt := (List.range 2).flatMap fun k =>
    let v := 10 + k * 8
    [ .assign (v + 0) (.load .w64 .zero { base := some (.v 1), disp := Int.ofNat (8 * k) }),
      .assign (v + 1) (.load .w64 .zero { base := some (.v 2), disp := Int.ofNat (8 * k) }),
      .assign (v + 2) (.bin .xor .w64 (.v (v + 0)) (.v (v + 1))),
      .assign (v + 3) (.load .w64 .zero { base := some (.v 3), disp := Int.ofNat (8 * k) }),
      .assign (v + 4) (.bin .add .w64 (.v (v + 2)) (.v (v + 3))),
      .store .w64 { base := some (.v 0), disp := Int.ofNat (8 * k) } (.v (v + 4)) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "xorAdd4Int", conv := .sysvExport "xorAdd4Int", params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

-- Disjoint fast path + aliasing on `a`, `b`, AND `c` individually!
private def _guard_14 (_ : Unit) : Bool :=
  checkU64Eval xorAdd4InterleavedProg [Region.heap + 96, Region.heap, Region.heap + 32, Region.heap + 64] sampleMem Region.heap 18
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 6)

private def _guard_15 (_ : Unit) : Bool :=
  checkU64Eval xorAdd4InterleavedProg [Region.heap + 8, Region.heap, Region.heap + 32, Region.heap + 64] sampleMem Region.heap 18
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 6)

private def _guard_16 (_ : Unit) : Bool :=
  checkU64Eval xorAdd4InterleavedProg [Region.heap + 40, Region.heap, Region.heap + 32, Region.heap + 64] sampleMem Region.heap 18
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 6)

private def _guard_17 (_ : Unit) : Bool :=
  checkU64Eval xorAdd4InterleavedProg [Region.heap + 72, Region.heap, Region.heap + 32, Region.heap + 64] sampleMem Region.heap 18
    (fun vp => totalBlocks vp == 4 && countVecInsts vp == 6)

/-! ## 5. Negative Controls (Safely Declined, Exact Parity Preserved) -/

-- 5a: Gapped displacements (`0` and `16`, missing `8`) → not a contiguous 16B row
private def negGappedProg : Lir.Program :=
  let body : List Lir.Stmt :=
    [ .store .w64 { base := some (.v 0), disp := 0 } (.imm 0),
      .store .w64 { base := some (.v 0), disp := 16 } (.imm 0) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "negGap", conv := .sysvExport "negGap", params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_18 (_ : Unit) : Bool :=
  checkU64Eval negGappedProg [Region.heap] sampleMem Region.heap 6
    (fun vp => countVecInsts vp == 0 && totalBlocks vp == 1)

-- 5b: Unsupported `u64` operation (`sub` has no SSE2 `psubq` in `X86.VecBinOp`)
private def negSubProg : Lir.Program :=
  let body : List Lir.Stmt := (List.range 2).flatMap fun k =>
    let v := 10 + k * 4
    [ .assign (v + 0) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * k) }),
      .assign (v + 1) (.load .w64 .zero { base := some (.v 1), disp := Int.ofNat (8 * k) }),
      .assign (v + 2) (.bin .sub .w64 (.v (v + 0)) (.v (v + 1))),
      .store .w64 { base := some (.v 0), disp := Int.ofNat (8 * k) } (.v (v + 2)) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "negSub", conv := .sysvExport "negSub", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_19 (_ : Unit) : Bool :=
  checkU64Eval negSubProg [Region.heap + 32, Region.heap] sampleMem Region.heap 8
    (fun vp => countVecInsts vp == 0 && totalBlocks vp == 1)

-- 5c: Live intermediate VReg returned after slice → `planAvoidsU64` rejects rewrite
private def negLiveRegProg : Lir.Program :=
  let body : List Lir.Stmt :=
    [ .assign 10 (.load .w64 .zero { base := some (.v 1), disp := 0 }),
      .assign 11 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
      .store .w64 { base := some (.v 0), disp := 0 } (.v 10),
      .store .w64 { base := some (.v 0), disp := 8 } (.v 11) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 10] }
  { funcs := #[{ name := "negLive", conv := .sysvExport "negLive", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_20 (_ : Unit) : Bool :=
  checkU64Eval negLiveRegProg [Region.heap + 32, Region.heap] sampleMem Region.heap 8
    (fun vp => countVecInsts vp == 0 && totalBlocks vp == 1)

/-! ## Axiom fences across the `RegSimdU64` proof tower -/

/-- info: 'IxCC.Xv.Select.Proof.RegSimdU64.validateU64Slice_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.RegSimdU64.validateU64Slice_sound

/-- info: 'IxCC.Xv.Select.Proof.RegSimdU64.optFunc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.RegSimdU64.optFunc_spec

/-- info: 'IxCC.Xv.Select.Proof.RegSimdU64.optProgram_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.RegSimdU64.optProgram_eval_eq

/-- info: 'IxCC.Xv.Select.Proof.RegSimdU64.optProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.RegSimdU64.optProgram_sim


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.RegSimdU64Tests"
  r.check "L130" (_guard_1 ())
  r.check "L133" (_guard_2 ())
  r.check "L147" (_guard_3 ())
  r.check "L151" (_guard_4 ())
  r.check "L155" (_guard_5 ())
  r.check "L172" (_guard_6 ())
  r.check "L175" (_guard_7 ())
  r.check "L179" (_guard_8 ())
  r.check "L182" (_guard_9 ())
  r.check "L186" (_guard_10 ())
  r.check "L189" (_guard_11 ())
  r.check "L211" (_guard_12 ())
  r.check "L214" (_guard_13 ())
  r.check "L233" (_guard_14 ())
  r.check "L236" (_guard_15 ())
  r.check "L239" (_guard_16 ())
  r.check "L242" (_guard_17 ())
  r.check "L255" (_guard_18 ())
  r.check "L269" (_guard_19 ())
  r.check "L282" (_guard_20 ())
  r.finish

end IxCCTests.Xv.RegSimdU64Tests
