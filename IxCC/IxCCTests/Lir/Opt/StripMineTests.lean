import IxCC.Lir.Opt.Unroll
import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.RegSimdMulti
import IxCC.Xv.Select.Proof.Rules
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCC.Ring0
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# General 4× Array-Loop Strip-Mining + `RegSimdMulti` + `IsaTarget` Tests

End-to-end `#guard` tests exercising:
1. `Lir.Opt.stripMine4Program` on general 1-element/iteration indexed `u32` loops:
   - 2-array elementwise XOR/ADD (both raw `step = 1` and tagged fixnum `step = 2`),
   - 1D 3-point overlapping stencil `[i-1, i, i+1]` (raw `step = 1`, tagged `step = 2`,
     and saturating-decrement tagged `step = 2`),
   - single-array in-place indexed map (`a[i] := (a[i] <<< 3) ^^^ a[i]`).
   Verifies `Program.wellFormed`, live 128-bit SSE2 `xmm` vector emission via
   `Select.select` (`RegSimdMulti`), full backend lowering
   (`Alloc → Validate → Stacking → checkK → X86.Encode`), and bit-exact
   `Xv.eval == Lir.eval` across boundary trip counts (`0..15`) and both disjoint
   (vectorized fast path) and overlapping (guarded scalar fallback) memory layouts.
2. `IsaTarget` BMI2/ADX gate (`Select.Proof.selectWith .base` vs `.v3`):
   - `.v3` emits BMI2 `mulxVRM .w64` (zero `mulM`),
   - `.base` emits strictly portable x86-64-v1 `mulM .w64` (zero `mulxVRM`),
     satisfies `programAllowsIsa .base`, lowers through `Alloc → Validate → Stacking →
     checkK → X86.Encode` with Ring-0 `Program.isBase = true` and
     `Program.isRing0Scalar = true`, and matches `Lir.eval` bit-for-bit on
     `mulWide64` and `mulAddCarry64` (0-, 1-, and 2-addend, load-sunk, and boundary words).
-/

set_option compiler.extract_closed false

namespace IxCCTests.Lir.Opt.StripMineTests

open IxCC IxCC.Lir IxCC.Lir.Opt IxCC.Xv IxCC.Xv.Select IxCCTests.Lir

private def lowerAndCheck (p : VProgram) (nParams : Nat)
    (extraCheck : X86.Program → Bool := fun _ => true) : Bool :=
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
                  extraCheck st.program &&
                  match X86.Encode.encode checked with
                  | .error _ => false
                  | .ok enc => enc.text.size > 0

private def countVecInsts (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc2 b =>
      b.body.toList.foldl (init := acc2) fun acc3 i =>
        match i with | .vec _ => acc3 + 1 | _ => acc3

private def countOp (p : VProgram) (pred : X86.Op → Bool) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .op o _ _ => acc + (if pred o then 1 else 0)
        | .chain parts =>
            parts.foldl (init := acc) fun a (o, _, _) => a + (if pred o then 1 else 0)
        | _ => acc

private def memFromU32s (words : List UInt32) : X86.Memory :=
  let m := Region.initial 16
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w32 (Region.heap + UInt64.ofNat (i * 4)) w.toUInt64 with
    | .ok acc' => acc'
    | .error _ => acc

private def memFromWords (words : List Word) : X86.Memory :=
  let m := Region.initial 8
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w64 (Region.heap + UInt64.ofNat (i * 8)) w with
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

private def sameDoneVal : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

/-- Run `stripMine4Program → Select.select → full backend` and verify bit-exact parity
against the original unoptimized `Lir.Program` across all supplied argument/memory cases. -/
private def checkStripMineEndToEnd (p : Lir.Program) (minVec : Nat)
    (cases : List (List Word × X86.Memory × Word × Nat)) : Bool :=
  let q := stripMine4Program p
  p.wellFormed &&
  q.wellFormed &&
  q != p &&
  match Select.select q with
  | .error _ => false
  | .ok vp =>
      countVecInsts vp ≥ minVec &&
      (match cases.head? with
       | some (args0, _, _, _) => lowerAndCheck vp args0.length
       | none => true) &&
      cases.all fun (args, mem, readBase, readCount) =>
        sameDoneMem readBase readCount
          (Lir.eval q 2000 args mem Region.ctx)
          (Lir.eval p 2000 args mem Region.ctx) &&
        sameDoneMem readBase readCount
          (Xv.eval vp 2000 args mem Region.ctx)
          (Lir.eval p 2000 args mem Region.ctx)

private def sampleU32Mem : X86.Memory :=
  memFromU32s ((List.range 48).map fun i => UInt32.ofNat (i * 17 + 3))

/-! ## 1. 2-array elementwise XOR/ADD (`dst[i] := (dst[i] ^^^ src[i]) + 1`) -/

/-- Raw `step = 1` 2-array elementwise loop: params `(dst, src, lim)`. -/
private def elem2RawProg : Lir.Program :=
  let b0 : Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 0] } }
  let b1 : Block := {
    params := [3], body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 4 (.load .w32 .zero { base := some (.v 0), index := some (3, .four), disp := 24 }),
      .assign 5 (.load .w32 .zero { base := some (.v 1), index := some (3, .four), disp := 24 }),
      .assign 6 (.bin .xor .w32 (.v 4) (.v 5)),
      .assign 7 (.bin .add .w32 (.v 6) (.v 5)),
      .store .w32 { base := some (.v 0), index := some (3, .four), disp := 24 } (.v 7),
      .assign 8 (.bin .add .w64 (.v 3) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 8] }
  }
  let b3 : Block := { params := [], body := #[], term := .ret [.v 2] }
  { funcs := #[{ name := "elem2_raw", conv := .sysvExport "elem2_raw",
                 params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

-- Boundary lengths 0..13 (disjoint) + overlapping dst == src and dst == src + 4
private def _guard_1 (_ : Unit) : Bool :=
  checkStripMineEndToEnd elem2RawProg 4
    (((List.range 14).map fun n =>
        ([Region.heap + 80, Region.heap, UInt64.ofNat n], sampleU32Mem, Region.heap + 104, 14)) ++
     [ ([Region.heap, Region.heap, 11], sampleU32Mem, Region.heap + 24, 12),
       ([Region.heap + 4, Region.heap, 11], sampleU32Mem, Region.heap + 24, 13) ])

/-- Tagged fixnum `step = 2` 2-array elementwise loop: params `(dst, src, limTagged)`. -/
private def elem2TaggedProg : Lir.Program :=
  let b0 : Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 1] } }
  let b1 : Block := {
    params := [3], body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 4 (.bin .shr .w64 (.v 3) (.imm 1)),
      .assign 5 (.load .w32 .zero { base := some (.v 0), index := some (4, .four), disp := 24 }),
      .assign 6 (.load .w32 .zero { base := some (.v 1), index := some (4, .four), disp := 24 }),
      .assign 7 (.bin .xor .w32 (.v 5) (.v 6)),
      .store .w32 { base := some (.v 0), index := some (4, .four), disp := 24 } (.v 7),
      .assign 8 (.bin .add .w64 (.v 3) (.imm 2))
    ]
    term := .jump { target := 1, args := [.v 8] }
  }
  let b3 : Block := { params := [], body := #[], term := .ret [.v 2] }
  { funcs := #[{ name := "elem2_tagged", conv := .sysvExport "elem2_tagged",
                 params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

private def _guard_2 (_ : Unit) : Bool :=
  checkStripMineEndToEnd elem2TaggedProg 4
    (((List.range 12).map fun n =>
        ([Region.heap + 80, Region.heap, UInt64.ofNat (2 * n + 1)], sampleU32Mem, Region.heap + 104, 12)) ++
     [ ([Region.heap, Region.heap, 21], sampleU32Mem, Region.heap + 24, 12),
       ([Region.heap + 4, Region.heap, 21], sampleU32Mem, Region.heap + 24, 13) ])

/-! ## 2. 1D 3-point overlapping `u32` stencil (`dst[i] := src[i-1] + (src[i] <<< 1) + src[i+1]`) -/

/-- Raw `step = 1` 3-point stencil loop starting at `i = 1`, computing `ip1 := i + 1`
before the loads and reusing `ip1` on the back-edge. -/
private def stencil1DRawProg : Lir.Program :=
  let b0 : Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 1] } }
  let b1 : Block := {
    params := [3], body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 4 (.bin .sub .w64 (.v 3) (.imm 1)),
      .assign 5 (.bin .add .w64 (.v 3) (.imm 1)),
      .assign 6 (.load .w32 .zero { base := some (.v 1), index := some (4, .four), disp := 24 }),
      .assign 7 (.load .w32 .zero { base := some (.v 1), index := some (3, .four), disp := 24 }),
      .assign 8 (.bin .shl .w32 (.v 7) (.imm 1)),
      .assign 9 (.bin .add .w32 (.v 6) (.v 8)),
      .assign 10 (.load .w32 .zero { base := some (.v 1), index := some (5, .four), disp := 24 }),
      .assign 11 (.bin .add .w32 (.v 9) (.v 10)),
      .store .w32 { base := some (.v 0), index := some (3, .four), disp := 24 } (.v 11)
    ]
    term := .jump { target := 1, args := [.v 5] }
  }
  let b3 : Block := { params := [], body := #[], term := .ret [.v 2] }
  { funcs := #[{ name := "stencil1d_raw", conv := .sysvExport "stencil1d_raw",
                 params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

-- Expect 7 SSE2 xmm vector instructions (3× vload128, vpslld, 2× vpaddd, vstore128)
private def _guard_3 (_ : Unit) : Bool :=
  checkStripMineEndToEnd stencil1DRawProg 7
    (((List.range 13).map fun n =>
        ([Region.heap + 80, Region.heap, UInt64.ofNat (n + 1)], sampleU32Mem, Region.heap + 104, 14)) ++
     [ ([Region.heap, Region.heap, 11], sampleU32Mem, Region.heap + 24, 13),
       ([Region.heap + 4, Region.heap, 11], sampleU32Mem, Region.heap + 24, 14) ])

/-- Tagged fixnum `step = 2` 3-point stencil loop starting at `i = 1` (tagged `3`). -/
private def stencil1DTaggedProg : Lir.Program :=
  let b0 : Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 3] } }
  let b1 : Block := {
    params := [3], body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 4 (.bin .sub .w64 (.v 3) (.imm 2)),
      .assign 5 (.bin .shr .w64 (.v 4) (.imm 1)),
      .assign 6 (.bin .shr .w64 (.v 3) (.imm 1)),
      .assign 7 (.bin .add .w64 (.v 3) (.imm 2)),
      .assign 8 (.bin .shr .w64 (.v 7) (.imm 1)),
      .assign 9 (.load .w32 .zero { base := some (.v 1), index := some (5, .four), disp := 24 }),
      .assign 10 (.load .w32 .zero { base := some (.v 1), index := some (6, .four), disp := 24 }),
      .assign 11 (.bin .shl .w32 (.v 10) (.imm 1)),
      .assign 12 (.bin .add .w32 (.v 9) (.v 11)),
      .assign 13 (.load .w32 .zero { base := some (.v 1), index := some (8, .four), disp := 24 }),
      .assign 14 (.bin .add .w32 (.v 12) (.v 13)),
      .store .w32 { base := some (.v 0), index := some (6, .four), disp := 24 } (.v 14)
    ]
    term := .jump { target := 1, args := [.v 7] }
  }
  let b3 : Block := { params := [], body := #[], term := .ret [.v 2] }
  { funcs := #[{ name := "stencil1d_tagged", conv := .sysvExport "stencil1d_tagged",
                 params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

private def _guard_4 (_ : Unit) : Bool :=
  checkStripMineEndToEnd stencil1DTaggedProg 7
    (((List.range 12).map fun n =>
        ([Region.heap + 80, Region.heap, UInt64.ofNat (2 * (n + 1) + 1)], sampleU32Mem, Region.heap + 104, 14)) ++
     [ ([Region.heap, Region.heap, 23], sampleU32Mem, Region.heap + 24, 13),
       ([Region.heap + 4, Region.heap, 23], sampleU32Mem, Region.heap + 24, 14) ])

/-- Tagged fixnum `step = 2` 3-point stencil with saturating `Nat.sub` decrement
(`select ult iv 3 ? 1 : (iv - 3) + 1`), exercising the `minIv = 3` guard. -/
private def stencil1DTaggedSatProg : Lir.Program :=
  let b0 : Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 3] } }
  let b1 : Block := {
    params := [3], body := #[]
    term := .br .ult .w64 (.v 3) (.v 2) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 4 (.bin .sub .w64 (.v 3) (.imm 3)),
      .assign 5 (.bin .add .w64 (.v 4) (.imm 1)),
      .assign 6 (.select .ult .w64 (.v 3) (.imm 3) (.imm 1) (.v 5)),
      .assign 7 (.bin .shr .w64 (.v 6) (.imm 1)),
      .assign 8 (.bin .shr .w64 (.v 3) (.imm 1)),
      .assign 9 (.bin .add .w64 (.v 3) (.imm 2)),
      .assign 10 (.bin .shr .w64 (.v 9) (.imm 1)),
      .assign 11 (.load .w32 .zero { base := some (.v 1), index := some (7, .four), disp := 24 }),
      .assign 12 (.load .w32 .zero { base := some (.v 1), index := some (8, .four), disp := 24 }),
      .assign 13 (.bin .shl .w32 (.v 12) (.imm 1)),
      .assign 14 (.bin .add .w32 (.v 11) (.v 13)),
      .assign 15 (.load .w32 .zero { base := some (.v 1), index := some (10, .four), disp := 24 }),
      .assign 16 (.bin .add .w32 (.v 14) (.v 15)),
      .store .w32 { base := some (.v 0), index := some (8, .four), disp := 24 } (.v 16)
    ]
    term := .jump { target := 1, args := [.v 9] }
  }
  let b3 : Block := { params := [], body := #[], term := .ret [.v 2] }
  { funcs := #[{ name := "stencil1d_tagged_sat", conv := .sysvExport "stencil1d_tagged_sat",
                 params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

private def _guard_5 (_ : Unit) : Bool :=
  checkStripMineEndToEnd stencil1DTaggedSatProg 7
    (((List.range 12).map fun n =>
        ([Region.heap + 80, Region.heap, UInt64.ofNat (2 * (n + 1) + 1)], sampleU32Mem, Region.heap + 104, 14)) ++
     [ ([Region.heap, Region.heap, 23], sampleU32Mem, Region.heap + 24, 13),
       ([Region.heap + 4, Region.heap, 23], sampleU32Mem, Region.heap + 24, 14) ])

/-! ## 3. Single-array in-place indexed `u32` map (zero-guard `RegSimdMulti`) -/

private def inPlaceMapProg : Lir.Program :=
  let b0 : Block := { params := [], body := #[], term := .jump { target := 1, args := [.imm 0] } }
  let b1 : Block := {
    params := [2], body := #[]
    term := .br .ult .w64 (.v 2) (.v 1) { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block := {
    params := []
    body := #[
      .assign 3 (.load .w32 .zero { base := some (.v 0), index := some (2, .four), disp := 0 }),
      .assign 4 (.bin .shl .w32 (.v 3) (.imm 3)),
      .assign 5 (.bin .xor .w32 (.v 4) (.v 3)),
      .store .w32 { base := some (.v 0), index := some (2, .four), disp := 0 } (.v 5),
      .assign 6 (.bin .add .w64 (.v 2) (.imm 1))
    ]
    term := .jump { target := 1, args := [.v 6] }
  }
  let b3 : Block := { params := [], body := #[], term := .ret [.v 1] }
  { funcs := #[{ name := "inplace_map", conv := .sysvExport "inplace_map",
                 params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }], main := 0 }

private def _guard_6 (_ : Unit) : Bool :=
  checkStripMineEndToEnd inPlaceMapProg 4
    ((List.range 14).map fun n =>
      ([Region.heap, UInt64.ofNat n], sampleU32Mem, Region.heap, 14))

/-! ## 4. Certified `IsaTarget` BMI2/ADX Gate & Ring-0 Admission Tests -/

private def checkIsaPair (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (expectedMuls : Nat) : Bool :=
  match Select.Proof.selectWith .modern p, Select.Proof.selectWith .base p with
  | .ok vpModern, .ok vpBase =>
      -- `.modern` emits BMI2 `mulxVRM .w64` (zero legacy `mulM`)
      countOp vpModern (fun o => o == X86.Op.mulxVRM .w64) == expectedMuls &&
      countOp vpModern (fun o => o == X86.Op.mulM .w64) == 0 &&
      -- `.base` emits strictly portable `x86_64-base` `mulM .w64` (zero `mulxVRM`)
      countOp vpBase (fun o => o == X86.Op.mulxVRM .w64) == 0 &&
      countOp vpBase (fun o => o == X86.Op.mulM .w64) == expectedMuls &&
      progAllowsIsa .base vpBase &&
      -- `.modern` emits non-base BMI2; `.base` passes Ring-0 `allBaseIsa` + `isRing0Scalar` admission
      lowerAndCheck vpModern args.length (fun x86p => !x86p.allBaseIsa) &&
      lowerAndCheck vpBase args.length (fun x86p => x86p.allBaseIsa && x86p.isRing0Scalar) &&
      -- Bit-exact evaluation parity for both `.modern` and `.base`
      sameDoneVal (Xv.eval vpModern 100 args mem Region.ctx) (Lir.eval p 100 args mem Region.ctx) &&
      sameDoneVal (Xv.eval vpBase 100 args mem Region.ctx) (Lir.eval p 100 args mem Region.ctx)
  | _, _ => false

/-- Double `mulWide64` sharing factor `x` across two register-register wide multiplies. -/
private def mulWideRegProg : Lir.Program :=
  let b0 : Block := {
    params := []
    body := #[
      .limb 10 11 (.mulWide64 (.v 0) (.v 1)),
      .limb 12 13 (.mulWide64 (.v 0) (.v 2)),
      .assign 14 (.bin .xor .w64 (.v 10) (.v 11)),
      .assign 15 (.bin .xor .w64 (.v 12) (.v 13)),
      .assign 16 (.bin .add .w64 (.v 14) (.v 15))
    ]
    term := .ret [.v 16]
  }
  { funcs := #[{ name := "mulwide_reg", conv := .sysvExport "mulwide_reg",
                 params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_7 (_ : Unit) : Bool :=
  checkIsaPair mulWideRegProg
    [0xFFFFFFFFFFFFFFFB, 0x123456789ABCDEF1, 0xFEDCBA9876543217] (Region.initial 0) 2

/-- Load-sunk `mulWide64` (`a[0] * m`). -/
private def mulWideLoadSinkProg : Lir.Program :=
  let b0 : Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .limb 11 12 (.mulWide64 (.v 10) (.v 1)),
      .assign 13 (.bin .xor .w64 (.v 11) (.v 12))
    ]
    term := .ret [.v 13]
  }
  { funcs := #[{ name := "mulwide_sink", conv := .sysvExport "mulwide_sink",
                 params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_8 (_ : Unit) : Bool :=
  checkIsaPair mulWideLoadSinkProg
    [Region.heap, 0xFFFFFFFFFFFFFFFF]
    (memFromWords [0xFFFFFFFFFFFFFFFF]) 1

/-- `mulAddCarry64` exercising 2-addend, 1-addend, and 0-addend lowering with load sinking. -/
private def mulAddCarryProg : Lir.Program :=
  let b0 : Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .limb 11 12 (.mulAddCarry64 (.v 10) (.v 1) (.v 2) (.v 3)),
      .limb 13 14 (.mulAddCarry64 (.v 11) (.v 1) (.v 12) (.imm 0)),
      .limb 15 16 (.mulAddCarry64 (.v 13) (.v 14) (.imm 0) (.imm 0)),
      .assign 17 (.bin .xor .w64 (.v 15) (.v 16))
    ]
    term := .ret [.v 17]
  }
  { funcs := #[{ name := "muladdcarry_isa", conv := .sysvExport "muladdcarry_isa",
                 params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_9 (_ : Unit) : Bool :=
  checkIsaPair mulAddCarryProg
    [Region.heap, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]
    (memFromWords [0xFFFFFFFFFFFFFFFD]) 3


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Lir.Opt.StripMineTests"
  r.check "L156" (_guard_1 ())
  r.check "L185" (_guard_2 ())
  r.check "L221" (_guard_3 ())
  r.check "L256" (_guard_4 ())
  r.check "L294" (_guard_5 ())
  r.check "L323" (_guard_6 ())
  r.check "L364" (_guard_7 ())
  r.check "L381" (_guard_8 ())
  r.check "L401" (_guard_9 ())
  r.finish

end IxCCTests.Lir.Opt.StripMineTests
