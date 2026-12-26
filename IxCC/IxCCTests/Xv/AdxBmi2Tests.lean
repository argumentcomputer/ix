import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.Rules
import IxCC.Xv.Select.CarryChain
import IxCC.Xv.Select.RegSimd
import IxCC.Xv.Select.Schedule
import IxCC.Xv.Select.Proof.Rules
import IxCC.Xv.Select.Proof.CarryChainAdx
import IxCC.Xv.Select.Proof.RegSimd
import IxCC.Xv.Select.Proof.Schedule
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Wave-3 Perf Pass P3 Tests (`IxCCTests.Xv.AdxBmi2Tests`)

End-to-end positive, negative, fallback (`.base`), and axiom-fence `#guard`
controls covering all four verified P3 passes:
1. **BMI2 Shifts & Rotates** (`Rules.upgradeBmi2Program` / `selectStmtWith .modern`):
   - `rorxRMi` (32-bit & 64-bit, `.ror` & `.rol` complement) and `shlxVRM` / `shrxVRM` / `sarxVRM`
     emitted on `.modern` with 0 legacy `ror`/`rol`/`shl`/`shr`/`sar`, vs 100% `.base` fallback.
2. **ADX Dual-Carry Chains** (`CarryChain.optProgramWith .modern`):
   - Independent parallel 2-chain `addCarry64` blocks fuse into interleaved `test + adcx/adox`
     single `.chain` (both register-addend and `.zero`-seeded `adc 0` dual chains), with
     `.base` fallback keeping `progAllowsIsa .base = true`.
3. **SSSE3 `pshufb` Byte-Aligned 32-Bit Lane Rotates** (`RegSimd.optProgramWith .modern`):
   - Multi-round 4×32-bit ARX blocks emit `pshufb` (8/16/24-bit rotates) on `.modern` with strictly
     fewer vector instructions than `.base` (0 `pshufb` on `.base`), passing `validateVecSlice`
     and full backend lowering.
4. **Translation-Validated Local Intra-Block DAG Scheduler** (`Schedule.optProgram`):
   - Reorders independent loads/ALU ops across dependent chains, passes `Alloc → Validate →
     Stacking → checkK → X86.Encode`, and preserves bit-exact `Xv.eval == Lir.eval`.
5. **Axiom Fences**: `#guard_msgs in #print axioms` verifying all four capstone simulation
   theorems use only `[propext, Classical.choice, Quot.sound]`.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.AdxBmi2Tests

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

private def countOp (p : VProgram) (pred : X86.Op → Bool) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .op o _ _ => acc + (if pred o then 1 else 0)
        | .chain parts =>
            parts.foldl (init := acc) fun a (o, _, _) => a + (if pred o then 1 else 0)
        | _ => acc

private def countVec (p : VProgram) (pred : VecInst VReg → Bool) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .vec vi => acc + (if pred vi then 1 else 0)
        | _ => acc

private def totalVecInsts (p : VProgram) : Nat :=
  countVec p (fun _ => true)

private def memFromWords (words : List Word) : X86.Memory :=
  let m := Region.initial 16
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w64 (Region.heap + UInt64.ofNat (i * 8)) w with
    | .ok acc' => acc'
    | .error _ => acc

private def memFromU32s (ws : List UInt32) : X86.Memory :=
  let m := Region.initial 16
  ws.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w32 (Region.heap + UInt64.ofNat (i * 4)) w.toUInt64 with
    | .ok acc' => acc'
    | .error _ => acc

private def sameDone : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

/-! ## 1. BMI2 `rorx` & `shlx`/`shrx`/`sarx` + `.base` fallback -/

private def bmi2ShiftRotProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.bin .ror .w64 (.v 0) (.imm 13)),
      .assign 11 (.bin .rol .w64 (.v 10) (.imm 7)),
      .assign 12 (.bin .ror .w32 (.v 1) (.imm 16)),
      .assign 13 (.bin .rol .w32 (.v 12) (.imm 9)),
      .assign 14 (.bin .shl .w64 (.v 11) (.v 2)),
      .assign 15 (.bin .shr .w64 (.v 14) (.v 2)),
      .assign 16 (.bin .sar .w64 (.v 15) (.v 2)),
      .assign 17 (.bin .shl .w32 (.v 13) (.v 2)),
      .assign 18 (.bin .shr .w32 (.v 17) (.v 2)),
      .assign 19 (.bin .sar .w32 (.v 18) (.v 2)),
      .assign 20 (.bin .xor .w64 (.v 16) (.v 19))
    ]
    term := .ret [.v 20]
  }
  { funcs := #[{ name := "bmi2_sr", conv := .sysvExport "bmi2_sr", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

private def checkBmi2 : Bool :=
  match Select.select bmi2ShiftRotProg with
  | .error _ => false
  | .ok vpBase =>
      let vpV3 := upgradeBmi2Program vpBase
      let args : List Word := [0xFEDCBA9876543210, 0x89ABCDEF01234567, 5]
      let mem := Region.initial 0
      let ref := Lir.eval bmi2ShiftRotProg 200 args mem Region.ctx
      -- Base stays portable x86-64-v1
      progAllowsIsa .base vpBase &&
      countOp vpBase (fun o => o.mn == .rorx || o.mn == .shlx || o.mn == .shrx || o.mn == .sarx) == 0 &&
      -- v3 upgrades all 4 constant rotates to rorx and all 6 variable shifts to shlx/shrx/sarx
      progAllowsIsa .modern vpV3 &&
      countOp vpV3 (fun o => o.mn == .rorx) == 4 &&
      countOp vpV3 (fun o => o.mn == .shlx) == 2 &&
      countOp vpV3 (fun o => o.mn == .shrx) == 2 &&
      countOp vpV3 (fun o => o.mn == .sarx) == 2 &&
      -- Both lower cleanly through full backend & match Lir.eval bit-for-bit
      lowerAndCheck vpBase 3 &&
      lowerAndCheck vpV3 3 &&
      sameDone (Xv.eval vpBase 200 args mem Region.ctx) ref &&
      sameDone (Xv.eval vpV3 200 args mem Region.ctx) ref

private def _guard_1 (_ : Unit) : Bool :=
  checkBmi2 == true

/-! ## 2. ADX Dual-Carry Chains (`adcx` + `adox` interleaved) + `.base` fallback -/

/-- Dual 2-limb independent carry chains (`boundNeed = 1 + 4*2 + 1 = 10 ≤ 11`; chain 1 carries out
via `setb`, chain 2 wraps mod 2^128 without trailing `setb`), exercising `CarryChain.optProgramWith .modern`
vs `.base` fallback and full backend lowering. -/
private def dualCarryXvProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adcMR := CarryChain.adcMR64
  let setb  := X86.Op.setccM .unsignedLt
  let am64 (d : Int32) : Amode VReg := { base := some (.r 0), index := none, disp := d }
  let ld (dst : VReg) (d : Int32) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .RM } [dst] [.m (am64 d)]
  let p1 := [
    (addMR, [50], [.r 10, .r 20]),
    (adcMR, [51], [.r 11, .r 21]),
    (setb,  [61], [])
  ]
  let p2 := [
    (addMR, [70], [.r 30, .r 40]),
    (adcMR, [71], [.r 31, .r 41])
  ]
  let xorMR : X86.Op := { mn := .xor, w := .w64, form := .MR }
  let b0 : Block VReg := {
    params := []
    body := #[
      ld 10 0,  ld 11 8,
      ld 20 16, ld 21 24,
      ld 30 32, ld 31 40,
      ld 40 48, ld 41 56,
      .chain p1,
      .chain p2,
      .op xorMR [90] [.r 50, .r 51],
      .op xorMR [91] [.r 70, .r 71],
      .op xorMR [92] [.r 90, .r 91],
      .op addMR [93] [.r 92, .r 61]
    ]
    term := .ret [93]
  }
  { funcs := #[{ name := "dual_adx", conv := .sysvExport "dual_adx", params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def dualCarryMem : X86.Memory :=
  memFromWords [
    0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
    1, 0,
    0x8000000000000001, 0xFFFFFFFFFFFFFFFF,
    0x8000000000000001, 1
  ]

private def dualAdxV3 : VProgram := CarryChain.optProgramWith .modern dualCarryXvProg
private def dualAdxBase : VProgram := CarryChain.optProgramWith .base dualCarryXvProg

private def _guard_2 (_ : Unit) : Bool :=
  progAllowsIsa .base dualAdxBase == true
private def _guard_3 (_ : Unit) : Bool :=
  countOp dualAdxBase (fun o => o.mn == .adcx || o.mn == .adox) == 0
private def _guard_4 (_ : Unit) : Bool :=
  progAllowsIsa .modern dualAdxV3 == true
private def _guard_5 (_ : Unit) : Bool :=
  countOp dualAdxV3 (fun o => o.mn == .adcx) == 2
private def _guard_6 (_ : Unit) : Bool :=
  countOp dualAdxV3 (fun o => o.mn == .adox) == 2
private def _guard_7 (_ : Unit) : Bool :=
  lowerAndCheck dualAdxBase 1 == true
private def _guard_8 (_ : Unit) : Bool :=
  lowerAndCheck dualAdxV3 1 == true
private def _guard_9 (_ : Unit) : Bool :=
  sameDone (Xv.eval dualAdxBase 300 [Region.heap] dualCarryMem Region.ctx)
                  (Xv.eval dualCarryXvProg 300 [Region.heap] dualCarryMem Region.ctx) == true
private def _guard_10 (_ : Unit) : Bool :=
  sameDone (Xv.eval dualAdxV3 300 [Region.heap] dualCarryMem Region.ctx)
                  (Xv.eval dualCarryXvProg 300 [Region.heap] dualCarryMem Region.ctx) == true

-- Also test `.zero`-seeded `adc 0` dual-chain fusion + chain-swap when chain 2 carries `setb`
private def zeroSeededDualProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adc0  := CarryChain.adcMI8_64
  let setb  := X86.Op.setccM .unsignedLt
  let am64 (d : Int32) : Amode VReg := { base := some (.r 0), index := none, disp := d }
  let ld (dst : VReg) (d : Int32) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .RM } [dst] [.m (am64 d)]
  let p1 := [(addMR, [10], [.r 1, .r 2]), (adc0, [11], [.r 3, .i 0])]
  let p2 := [(addMR, [20], [.r 4, .r 5]), (adc0, [21], [.r 6, .i 0]), (setb, [22], [])]
  let b0 : Block VReg := {
    params := []
    body := #[
      ld 1 0, ld 2 8, ld 3 16, ld 4 24, ld 5 32, ld 6 40,
      .zero 99,
      .chain p1,
      .chain p2,
      .op addMR [30] [.r 10, .r 11],
      .op addMR [31] [.r 20, .r 21],
      .op addMR [32] [.r 30, .r 31],
      .op addMR [33] [.r 32, .r 22]
    ]
    term := .ret [33]
  }
  { funcs := #[{ name := "adx_zero_seed", conv := .sysvExport "adx_zero_seed",
                 params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def zeroSeededMem : X86.Memory :=
  memFromWords [0xFFFFFFFFFFFFFFFF, 7, 100, 0xFFFFFFFFFFFFFFFE, 9, 200]

private def zeroSeededV3 : VProgram := CarryChain.optAdxProgram zeroSeededDualProg

private def _guard_11 (_ : Unit) : Bool :=
  progAllowsIsa .modern zeroSeededV3 == true
private def _guard_12 (_ : Unit) : Bool :=
  countOp zeroSeededV3 (fun o => o.mn == .adcx) == 2
private def _guard_13 (_ : Unit) : Bool :=
  countOp zeroSeededV3 (fun o => o.mn == .adox) == 2
private def _guard_14 (_ : Unit) : Bool :=
  lowerAndCheck zeroSeededV3 1 == true
private def _guard_15 (_ : Unit) : Bool :=
  sameDone (Xv.eval zeroSeededV3 200 [Region.heap] zeroSeededMem Region.ctx)
                  (Xv.eval zeroSeededDualProg 200 [Region.heap] zeroSeededMem Region.ctx) == true

-- Negative control: two chains that BOTH have trailing `setb` must NOT fuse
private def dualSetbNegProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adcMR := CarryChain.adcMR64
  let setb  := X86.Op.setccM .unsignedLt
  let p1 := [(addMR, [10], [.r 0, .r 1]), (adcMR, [11], [.r 2, .r 3]), (setb, [12], [])]
  let p2 := [(addMR, [20], [.r 0, .r 2]), (adcMR, [21], [.r 1, .r 3]), (setb, [22], [])]
  let b0 : Block VReg := {
    params := []
    body := #[.chain p1, .chain p2, .op addMR [30] [.r 12, .r 22]]
    term := .ret [30]
  }
  { funcs := #[{ name := "adx_neg", conv := .sysvExport "adx_neg", params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_16 (_ : Unit) : Bool :=
  countOp (CarryChain.optAdxProgram dualSetbNegProg) (fun o => o.mn == .adcx || o.mn == .adox) == 0

/-- Windowed ADX dual-carry fusion: two independent 2-limb chains separated by
an independent `mulx`, an independent load (both hoisted), and a pure store of
chain 1's result (sunk), fusing into interleaved `adcx`/`adox`. -/
private def windowedAdxProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adcMR := CarryChain.adcMR64
  let setb := X86.Op.setccM .unsignedLt
  let mulx64 := X86.Op.mulxVRM .w64
  let am64 (d : Int32) : Amode VReg := { base := some (.r 0), index := none, disp := d }
  let ld (dst : VReg) (d : Int32) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .RM } [dst] [.m (am64 d)]
  let st (d : Int32) (src : VReg) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .MR } [] [.m (am64 d), .r src]
  let p1 := [
    (addMR, [50], [.r 10, .r 20]),
    (adcMR, [51], [.r 11, .r 21]),
    (setb, [61], [])
  ]
  let p2 := [
    (addMR, [70], [.r 30, .r 40]),
    (adcMR, [71], [.r 31, .r 41])
  ]
  let xorMR : X86.Op := { mn := .xor, w := .w64, form := .MR }
  let b0 : Block VReg := {
    params := []
    body := #[
      ld 10 0, ld 11 8,
      ld 20 16, ld 21 24,
      ld 30 32, ld 31 40,
      ld 40 48,
      .chain p1,
      .op mulx64 [80, 81] [.r 10, .r 30],
      ld 41 56,
      st 64 50,
      .chain p2,
      .op xorMR [90] [.r 50, .r 51],
      .op xorMR [91] [.r 70, .r 71],
      .op xorMR [92] [.r 80, .r 81],
      .op xorMR [93] [.r 90, .r 91],
      .op xorMR [94] [.r 93, .r 92],
      .op addMR [95] [.r 94, .r 61]
    ]
    term := .ret [95]
  }
  { funcs := #[{ name := "windowed_adx", conv := .sysvExport "windowed_adx",
                 params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def windowedAdxV3 : VProgram := CarryChain.optProgramWith .modern windowedAdxProg
private def windowedAdxBase : VProgram := CarryChain.optProgramWith .base windowedAdxProg

private def checkWindowedAdx : Bool :=
  let evOrig := Xv.eval windowedAdxProg 300 [Region.heap] dualCarryMem Region.ctx
  let evV3 := Xv.eval windowedAdxV3 300 [Region.heap] dualCarryMem Region.ctx
  let memOk := match evOrig, evV3 with
    | .ok (v0, m0), .ok (v1, m1) =>
        v0 == v1 && m0.read .w64 (Region.heap + 64) == m1.read .w64 (Region.heap + 64)
    | _, _ => false
  progAllowsIsa .modern windowedAdxV3 &&
  countOp windowedAdxBase (fun o => o.mn == .adcx || o.mn == .adox) == 0 &&
  countOp windowedAdxV3 (fun o => o.mn == .adcx) == 2 &&
  countOp windowedAdxV3 (fun o => o.mn == .adox) == 2 &&
  lowerAndCheck windowedAdxV3 1 &&
  memOk

private def _guard_17 (_ : Unit) : Bool :=
  checkWindowedAdx == true

/-- Windowed `.zero`-seeded ADX dual-carry fusion with intervening `mulx`, load,
and pure store, plus negative controls for hoist/sink/zero dependencies. -/
private def windowedZeroAdxProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adc0 := CarryChain.adcMI8_64
  let setb := X86.Op.setccM .unsignedLt
  let mulx64 := X86.Op.mulxVRM .w64
  let am64 (d : Int32) : Amode VReg := { base := some (.r 0), index := none, disp := d }
  let ld (dst : VReg) (d : Int32) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .RM } [dst] [.m (am64 d)]
  let st (d : Int32) (src : VReg) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .MR } [] [.m (am64 d), .r src]
  let p1 := [(addMR, [10], [.r 1, .r 2]), (adc0, [11], [.r 3, .i 0])]
  let p2 := [(addMR, [20], [.r 4, .r 5]), (adc0, [21], [.r 6, .i 0]), (setb, [22], [])]
  let b0 : Block VReg := {
    params := []
    body := #[
      ld 1 0, ld 2 8, ld 3 16, ld 4 24, ld 5 32,
      .zero 99,
      .chain p1,
      .op mulx64 [40, 41] [.r 1, .r 4],
      ld 6 40,
      st 48 10,
      .chain p2,
      .op addMR [30] [.r 10, .r 11],
      .op addMR [31] [.r 20, .r 21],
      .op addMR [32] [.r 30, .r 31],
      .op addMR [33] [.r 32, .r 40],
      .op addMR [34] [.r 33, .r 41],
      .op addMR [35] [.r 34, .r 22]
    ]
    term := .ret [35]
  }
  { funcs := #[{ name := "windowed_zero_adx", conv := .sysvExport "windowed_zero_adx",
                 params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def windowedZeroV3 : VProgram := CarryChain.optAdxProgram windowedZeroAdxProg

private def checkWindowedZeroAdx : Bool :=
  let evOrig := Xv.eval windowedZeroAdxProg 300 [Region.heap] zeroSeededMem Region.ctx
  let evV3 := Xv.eval windowedZeroV3 300 [Region.heap] zeroSeededMem Region.ctx
  let memOk := match evOrig, evV3 with
    | .ok (v0, m0), .ok (v1, m1) =>
        v0 == v1 && m0.read .w64 (Region.heap + 48) == m1.read .w64 (Region.heap + 48)
    | _, _ => false
  progAllowsIsa .modern windowedZeroV3 &&
  countOp windowedZeroV3 (fun o => o.mn == .adcx) == 2 &&
  countOp windowedZeroV3 (fun o => o.mn == .adox) == 2 &&
  lowerAndCheck windowedZeroV3 1 &&
  memOk

private def _guard_18 (_ : Unit) : Bool :=
  checkWindowedZeroAdx == true

-- Negative control: intervening op reading a def of chain 1 blocks hoisting/fusion
private def windowedDepNegProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adcMR := CarryChain.adcMR64
  let p1 := [(addMR, [10], [.r 0, .r 1]), (adcMR, [11], [.r 2, .r 3])]
  let p2 := [(addMR, [20], [.r 0, .r 2]), (adcMR, [21], [.r 1, .r 3])]
  let b0 : Block VReg := {
    params := []
    body := #[
      .chain p1,
      .op addMR [15] [.r 10, .r 11],
      .chain p2,
      .op addMR [30] [.r 15, .r 20],
      .op addMR [31] [.r 30, .r 21]
    ]
    term := .ret [31]
  }
  { funcs := #[{ name := "win_dep_neg", conv := .sysvExport "win_dep_neg",
                 params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

-- Negative control: intervening op overwriting `.zero z` blocks zero-seeded fusion
private def windowedZeroClobberNegProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adc0 := CarryChain.adcMI8_64
  let p1 := [(addMR, [10], [.r 0, .r 1]), (adc0, [11], [.r 2, .i 0])]
  let p2 := [(addMR, [20], [.r 1, .r 2]), (adc0, [21], [.r 3, .i 0])]
  let b0 : Block VReg := {
    params := []
    body := #[
      .zero 99,
      .chain p1,
      .op addMR [99] [.r 0, .r 3],
      .chain p2,
      .op addMR [30] [.r 10, .r 20],
      .op addMR [31] [.r 30, .r 99]
    ]
    term := .ret [31]
  }
  { funcs := #[{ name := "win_zclob_neg", conv := .sysvExport "win_zclob_neg",
                 params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_19 (_ : Unit) : Bool :=
  countOp (CarryChain.optAdxProgram windowedDepNegProg)
    (fun o => o.mn == .adcx || o.mn == .adox) == 0
private def _guard_20 (_ : Unit) : Bool :=
  countOp (CarryChain.optAdxProgram windowedZeroClobberNegProg)
    (fun o => o.mn == .adcx || o.mn == .adox) == 0

/-! ## 3. SSSE3 `pshufb` Byte-Aligned 32-Bit Lane Rotates + `.base` SSE2 fallback -/

private def am (base : VReg) (disp : Int32) : Amode VReg :=
  { base := some (.r base), index := none, disp := disp }

private def movRM32 (dst base : VReg) (disp : Int32) : Inst VReg :=
  .op { mn := .mov, w := .w32, form := .RM } [dst] [.m (am base disp)]

private def addMR32 (dst a b : VReg) : Inst VReg :=
  .op { mn := .add, w := .w32, form := .MR } [dst] [.r a, .r b]

private def xorMR32 (dst a b : VReg) : Inst VReg :=
  .op { mn := .xor, w := .w32, form := .MR } [dst] [.r a, .r b]

private def rorMI32 (dst a : VReg) (k : Word) : Inst VReg :=
  .op { mn := .ror, w := .w32, form := .MI } [dst] [.r a, .i k]

private def movMR32 (base : VReg) (disp : Int32) (src : VReg) : Inst VReg :=
  .op { mn := .mov, w := .w32, form := .MR } [] [.m (am base disp), .r src]

/-- Build an `nRounds`-round 4-lane ARX slice exercising 16-bit and 8-bit rotates
(`pshufb` profitable on `.modern`, 4-inst SSE2 shift/or fallback on `.base`). -/
private def mkPshufbBenchProg (nRounds : Nat) : VProgram :=
  let initLoads : List (Inst VReg) :=
    [movRM32 10 0 0, movRM32 11 0 4, movRM32 12 0 8, movRM32 13 0 12,
     movRM32 20 0 16, movRM32 21 0 20, movRM32 22 0 24, movRM32 23 0 28]
  let (rounds, a0, a1, a2, a3, b0, b1, b2, b3) :=
    (List.range nRounds).foldl
      (init := (initLoads, 10, 11, 12, 13, 20, 21, 22, 23))
      fun (acc, a0, a1, a2, a3, b0, b1, b2, b3) idx =>
        let base := 100 + idx * 32
        let s0 := base; let s1 := base + 1; let s2 := base + 2; let s3 := base + 3
        let x0 := base + 4; let x1 := base + 5; let x2 := base + 6; let x3 := base + 7
        let r0 := base + 8; let r1 := base + 9; let r2 := base + 10; let r3 := base + 11
        let t0 := base + 12; let t1 := base + 13; let t2 := base + 14; let t3 := base + 15
        let u0 := base + 16; let u1 := base + 17; let u2 := base + 18; let u3 := base + 19
        let q0 := base + 20; let q1 := base + 21; let q2 := base + 22; let q3 := base + 23
        let step : List (Inst VReg) := [
          addMR32 s0 a0 b0, addMR32 s1 a1 b1, addMR32 s2 a2 b2, addMR32 s3 a3 b3,
          xorMR32 x0 b0 s0, xorMR32 x1 b1 s1, xorMR32 x2 b2 s2, xorMR32 x3 b3 s3,
          rorMI32 r0 x0 16, rorMI32 r1 x1 16, rorMI32 r2 x2 16, rorMI32 r3 x3 16,
          addMR32 t0 s0 r0, addMR32 t1 s1 r1, addMR32 t2 s2 r2, addMR32 t3 s3 r3,
          xorMR32 u0 r0 t0, xorMR32 u1 r1 t1, xorMR32 u2 r2 t2, xorMR32 u3 r3 t3,
          rorMI32 q0 u0 8,  rorMI32 q1 u1 8,  rorMI32 q2 u2 8,  rorMI32 q3 u3 8
        ]
        (acc ++ step, t0, t1, t2, t3, q0, q1, q2, q3)
  let stores : List (Inst VReg) :=
    [movMR32 0 0 a0, movMR32 0 4 a1, movMR32 0 8 a2, movMR32 0 12 a3,
     movMR32 0 16 b0, movMR32 0 20 b1, movMR32 0 24 b2, movMR32 0 28 b3]
  let blk : Block VReg := { params := [], body := (rounds ++ stores).toArray, term := .ret [0] }
  { funcs := #[{ name := "pshufb_arx", conv := .sysvExport "pshufb_arx", params := [0], results := 1, blocks := #[blk] }], main := 0 }

private def pshufbMem : X86.Memory :=
  memFromU32s [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
               0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c]

private def sameMemory (m1 m2 : X86.Memory) (nWords : Nat) : Bool :=
  (List.range nWords).all fun i =>
    m1.read .w32 (Region.heap + UInt64.ofNat (i * 4)) ==
    m2.read .w32 (Region.heap + UInt64.ofNat (i * 4))

private def checkPshufb : Bool :=
  let orig := mkPshufbBenchProg 8
  let vpBase := RegSimd.optProgramWith .base orig
  let vpV3 := RegSimd.optProgramWith .modern orig
  let nBase := totalVecInsts vpBase
  let nV3 := totalVecInsts vpV3
  let nPshufbBase := countVec vpBase fun | .vbin .pshufb _ _ => true | _ => false
  let nPshufbV3 := countVec vpV3 fun | .vbin .pshufb _ _ => true | _ => false
  let evOrig := Xv.eval orig 1000 [Region.heap] pshufbMem Region.ctx
  let evBase := Xv.eval vpBase 1000 [Region.heap] pshufbMem Region.ctx
  let evV3 := Xv.eval vpV3 1000 [Region.heap] pshufbMem Region.ctx
  let memOk :=
    match evOrig, evBase, evV3 with
    | .ok (v0, m0), .ok (v1, m1), .ok (v2, m2) =>
        v0 == v1 && v0 == v2 && sameMemory m0 m1 8 && sameMemory m0 m2 8
    | _, _, _ => false
  nPshufbBase == 0 &&
  nPshufbV3 == 16 &&
  nV3 < nBase &&
  lowerAndCheck vpBase 1 &&
  lowerAndCheck vpV3 1 &&
  memOk

private def _guard_21 (_ : Unit) : Bool :=
  checkPshufb == true

/-- 10-round 24-bit rotate (`rol 8`) benchmark testing the `k = 24` `pshufb` mask. -/
private def mkPshufb24Prog (nRounds : Nat) : VProgram :=
  let initLoads : List (Inst VReg) :=
    [movRM32 10 0 0, movRM32 11 0 4, movRM32 12 0 8, movRM32 13 0 12,
     movRM32 20 0 16, movRM32 21 0 20, movRM32 22 0 24, movRM32 23 0 28]
  let (rounds, a0, a1, a2, a3, b0, b1, b2, b3) :=
    (List.range nRounds).foldl
      (init := (initLoads, 10, 11, 12, 13, 20, 21, 22, 23))
      fun (acc, a0, a1, a2, a3, b0, b1, b2, b3) idx =>
        let base := 100 + idx * 16
        let s0 := base; let s1 := base + 1; let s2 := base + 2; let s3 := base + 3
        let x0 := base + 4; let x1 := base + 5; let x2 := base + 6; let x3 := base + 7
        let r0 := base + 8; let r1 := base + 9; let r2 := base + 10; let r3 := base + 11
        let step : List (Inst VReg) := [
          addMR32 s0 a0 b0, addMR32 s1 a1 b1, addMR32 s2 a2 b2, addMR32 s3 a3 b3,
          xorMR32 x0 b0 s0, xorMR32 x1 b1 s1, xorMR32 x2 b2 s2, xorMR32 x3 b3 s3,
          rorMI32 r0 x0 24, rorMI32 r1 x1 24, rorMI32 r2 x2 24, rorMI32 r3 x3 24
        ]
        (acc ++ step, s0, s1, s2, s3, r0, r1, r2, r3)
  let stores : List (Inst VReg) :=
    [movMR32 0 0 a0, movMR32 0 4 a1, movMR32 0 8 a2, movMR32 0 12 a3,
     movMR32 0 16 b0, movMR32 0 20 b1, movMR32 0 24 b2, movMR32 0 28 b3]
  let blk : Block VReg := { params := [], body := (rounds ++ stores).toArray, term := .ret [0] }
  { funcs := #[{ name := "pshufb_24", conv := .sysvExport "pshufb_24", params := [0], results := 1, blocks := #[blk] }], main := 0 }

private def checkPshufb24 : Bool :=
  let orig := mkPshufb24Prog 10
  let vpBase := RegSimd.optProgramWith .base orig
  let vpV3 := RegSimd.optProgramWith .modern orig
  let nBase := totalVecInsts vpBase
  let nV3 := totalVecInsts vpV3
  let nPshufbV3 := countVec vpV3 fun | .vbin .pshufb _ _ => true | _ => false
  let evOrig := Xv.eval orig 1000 [Region.heap] pshufbMem Region.ctx
  let evV3 := Xv.eval vpV3 1000 [Region.heap] pshufbMem Region.ctx
  let memOk :=
    match evOrig, evV3 with
    | .ok (v0, m0), .ok (v2, m2) => v0 == v2 && sameMemory m0 m2 8
    | _, _ => false
  nPshufbV3 == 10 &&
  nV3 < nBase &&
  lowerAndCheck vpV3 1 &&
  memOk

private def _guard_22 (_ : Unit) : Bool :=
  checkPshufb24 == true

/-! ## 4. Translation-Validated Local Intra-Block DAG Scheduler (`Schedule.optProgram`) -/

private def schedProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      -- Long dependent chain on load 1, interleaved with an independent load 2 that can hoist
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .assign 11 (.bin .add .w64 (.v 10) (.imm 3)),
      .assign 12 (.bin .xor .w64 (.v 11) (.imm 0x55)),
      .assign 13 (.bin .add .w64 (.v 12) (.imm 17)),
      .assign 20 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 21 (.bin .mul .w64 (.v 20) (.imm 7)),
      .assign 22 (.bin .xor .w64 (.v 21) (.imm 0xAA)),
      .assign 30 (.bin .add .w64 (.v 13) (.v 22))
    ]
    term := .ret [.v 30]
  }
  { funcs := #[{ name := "sched_test", conv := .sysvExport "sched_test", params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def selectPreSchedule (p : Lir.Program) : Except Select.Error VProgram := do
  let (funcs, _) ← (Select.selectFuncs false p.funcs.toList.zipIdx).run {}
  let funcs' := funcs.map fun vf =>
    CarryChain.optFunc (LoopXmm.optFunc (RegSimdU64.optFunc (RegSimdU8.optFunc (RegSimdMulti.optFunc (RegSimd.optFunc (SinkJump.optFunc (Vec16.optFuncLinear vf)))))))
  return { funcs := funcs'.toArray, main := p.main }

private def checkSchedule : Bool :=
  match selectPreSchedule schedProg, Select.select schedProg with
  | .ok vpPre, .ok vpLive =>
      let vpSched := Schedule.optProgram vpPre
      let mem := memFromWords [0x123456789ABCDEF0, 0x0FEDCBA987654321]
      let ref := Lir.eval schedProg 200 [Region.heap] mem Region.ctx
      -- Scheduler actively reorders independent load 2 earlier without changing instruction count,
      -- and runs live inside `Select.select`.
      vpSched != vpPre &&
      vpLive == vpSched &&
      lowerAndCheck vpSched 1 &&
      sameDone (Xv.eval vpSched 200 [Region.heap] mem Region.ctx) ref &&
      sameDone (Xv.eval vpLive 200 [Region.heap] mem Region.ctx) ref
  | _, _ => false

private def _guard_23 (_ : Unit) : Bool :=
  checkSchedule == true

/-! ## 4b. `divWide64` (`div r64`, `hi < d`, memory-load sinking) & `bsr64`/`lzcnt64` -/

private def divWideMemProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .limb 20 21 (.divWide64 (.v 1) (.v 2) (.v 10)),
      .assign 30 (.bin .xor .w64 (.v 20) (.v 21))
    ]
    term := .ret [.v 30]
  }
  { funcs := #[{ name := "div_wide_mem", conv := .sysvExport "div_wide_mem",
                 params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

private def hasDivMemOperand (p : VProgram) : Bool :=
  p.funcs.toList.any fun f =>
    f.blocks.toList.any fun b =>
      b.body.toList.any fun
        | .op o _ (.m _ :: _) => o == X86.Op.divM .w64
        | _ => false

private def checkDivWide (hi lo d : Word) (expectOk : Bool) : Bool :=
  let mem := memFromWords [d]
  let ref := Lir.eval divWideMemProg 100 [Region.heap, hi, lo] mem Region.ctx
  match Select.select divWideMemProg with
  | .error _ => false
  | .ok vp =>
      let ev := Xv.eval vp 100 [Region.heap, hi, lo] mem Region.ctx
      hasDivMemOperand vp &&
      lowerAndCheck vp 3 &&
      if expectOk then sameDone ev ref
      else match ev, ref with | .stuck, .stuck => true | _, _ => false

-- hi = 0, hi = 1 < d, high-bit unsigned hi < d, plus negative controls hi = d and d = 0
private def _guard_24 (_ : Unit) : Bool :=
  checkDivWide 0 0xFFFFFFFFFFFFFFFF 7 true == true
private def _guard_25 (_ : Unit) : Bool :=
  checkDivWide 1 0 3 true == true
private def _guard_26 (_ : Unit) : Bool :=
  checkDivWide 0xFFFFFFFFFFFFFFFE 0x123456789ABCDEF0 0xFFFFFFFFFFFFFFFF true == true
private def _guard_27 (_ : Unit) : Bool :=
  checkDivWide 7 0 7 false == true
private def _guard_28 (_ : Unit) : Bool :=
  checkDivWide 0 42 0 false == true

-- `divWide64` with immediate divisor
private def divWideImmProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .limb 20 21 (.divWide64 (.v 0) (.v 1) (.imm 0x100000007)),
      .assign 30 (.bin .add .w64 (.v 20) (.v 21))
    ]
    term := .ret [.v 30]
  }
  { funcs := #[{ name := "div_wide_imm", conv := .sysvExport "div_wide_imm",
                 params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_29 (_ : Unit) : Bool :=
  match Select.select divWideImmProg with
    | .ok vp =>
        lowerAndCheck vp 2 &&
        sameDone (Xv.eval vp 100 [1, 0xABCDEF0123456789] (Region.initial 0) Region.ctx)
                 (Lir.eval divWideImmProg 100 [1, 0xABCDEF0123456789] (Region.initial 0) Region.ctx)
    | .error _ => false

-- `selectBsr64With` and `selectLzcnt64With` across `.base`, `.modern`, and `.avx512`
private def mkSingleSelProg (name : String) (sel : Select.SelM (List (Inst VReg))) : Option VProgram :=
  let ctx : Select.Ctx := { fn := 0, label := 0, size := 0, uses := {}, defs := {}, effects := [] }
  match sel ctx { next := 10 } with
  | .error _ => none
  | .ok (is, _) =>
      let b0 : Block VReg := { params := [], body := is.toArray, term := .ret [1] }
      some { funcs := #[{ name, conv := .sysvExport name, params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def checkBsr64Isa (isa : Select.IsaTarget) (expectLzcnt : Bool) : Bool :=
  match mkSingleSelProg "bsr64_isa" (Select.selectBsr64With isa 1 (.v 0)) with
  | none => false
  | some vp =>
      let nLz := countOp vp (fun o => o.mn == .lzcnt)
      let nBsr := countOp vp (fun o => o.mn == .bsr)
      let vals : List (Word × Word) := [
        (1, 0),
        (0x0000F00012345678, 47),
        (0x8000000000000000, 63),
        (0xFFFFFFFFFFFFFFFF, 63)
      ]
      let evalsOk := vals.all fun (inp, exp) =>
        match Xv.eval vp 50 [inp] (Region.initial 0) Region.ctx with
        | .ok ([v], _) => v == exp
        | _ => false
      let zeroStuck := match Xv.eval vp 50 [0] (Region.initial 0) Region.ctx with
        | .stuck => !expectLzcnt
        | .ok _ => expectLzcnt
        | _ => false
      progAllowsIsa isa vp &&
      (if expectLzcnt then nLz == 1 && nBsr == 0 else nLz == 0 && nBsr == 1) &&
      lowerAndCheck vp 1 &&
      evalsOk && zeroStuck

private def _guard_30 (_ : Unit) : Bool :=
  checkBsr64Isa .base false == true
private def _guard_31 (_ : Unit) : Bool :=
  checkBsr64Isa .modern true == true
private def _guard_32 (_ : Unit) : Bool :=
  checkBsr64Isa .avx512 true == true

private def checkLzcnt64Isa (isa : Select.IsaTarget) (expectLzcnt : Bool) : Bool :=
  match mkSingleSelProg "lzcnt64_isa" (Select.selectLzcnt64With isa 1 (.v 0)) with
  | none => false
  | some vp =>
      let nLz := countOp vp (fun o => o.mn == .lzcnt)
      let nBsr := countOp vp (fun o => o.mn == .bsr)
      let vals : List (Word × Word) := [
        (1, 63),
        (0x0000F00012345678, 16),
        (0x8000000000000000, 0),
        (0xFFFFFFFFFFFFFFFF, 0)
      ]
      let evalsOk := vals.all fun (inp, exp) =>
        match Xv.eval vp 50 [inp] (Region.initial 0) Region.ctx with
        | .ok ([v], _) => v == exp
        | _ => false
      let zeroOk := match Xv.eval vp 50 [0] (Region.initial 0) Region.ctx with
        | .ok ([64], _) => expectLzcnt
        | .stuck => !expectLzcnt
        | _ => false
      progAllowsIsa isa vp &&
      (if expectLzcnt then nLz == 1 && nBsr == 0 else nLz == 0 && nBsr == 1) &&
      lowerAndCheck vp 1 &&
      evalsOk && zeroOk

private def _guard_33 (_ : Unit) : Bool :=
  checkLzcnt64Isa .base false == true
private def _guard_34 (_ : Unit) : Bool :=
  checkLzcnt64Isa .modern true == true
private def _guard_35 (_ : Unit) : Bool :=
  checkLzcnt64Isa .avx512 true == true

/-! ## 5. Axiom Fences (standard axioms only) -/

/-- info: 'IxCC.Xv.Select.Proof.upgradeBmi2Program_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.upgradeBmi2Program_sim

/-- info: 'IxCC.Xv.Select.Proof.CarryChainAdx.optProgramWith_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.CarryChainAdx.optProgramWith_sim

/-- info: 'IxCC.Xv.Select.Proof.RegSimd.optProgramWith_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.RegSimd.optProgramWith_sim

/-- info: 'IxCC.Xv.Select.Proof.Schedule.optProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.Schedule.optProgram_sim

/-- info: 'IxCC.Xv.Select.Proof.exec_lzcnt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.exec_lzcnt64

/-- info: 'IxCC.Xv.Select.Proof.selectBsr64With_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.selectBsr64With_ok

/-- info: 'IxCC.Xv.Select.Proof.selectLzcnt64With_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.selectLzcnt64With_ok

/-- info: 'IxCC.Xv.Select.Proof.selectLzcnt64With_abm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.selectLzcnt64With_abm_ok

/-- info: 'IxCC.Xv.Select.Proof.CarryChain.regOnly_exec_mem_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.CarryChain.regOnly_exec_mem_indep

/-- info: 'IxCC.Xv.Select.Proof.CarryChain.commute_sink_regOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.CarryChain.commute_sink_regOnly


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.AdxBmi2Tests"
  r.check "L146" (_guard_1 ())
  r.check "L199" (_guard_2 ())
  r.check "L200" (_guard_3 ())
  r.check "L201" (_guard_4 ())
  r.check "L202" (_guard_5 ())
  r.check "L203" (_guard_6 ())
  r.check "L204" (_guard_7 ())
  r.check "L205" (_guard_8 ())
  r.check "L206" (_guard_9 ())
  r.check "L208" (_guard_10 ())
  r.check "L243" (_guard_11 ())
  r.check "L244" (_guard_12 ())
  r.check "L245" (_guard_13 ())
  r.check "L246" (_guard_14 ())
  r.check "L247" (_guard_15 ())
  r.check "L264" (_guard_16 ())
  r.check "L330" (_guard_17 ())
  r.check "L383" (_guard_18 ())
  r.check "L426" (_guard_19 ())
  r.check "L428" (_guard_20 ())
  r.check "L515" (_guard_21 ())
  r.check "L560" (_guard_22 ())
  r.check "L603" (_guard_23 ())
  r.check "L640" (_guard_24 ())
  r.check "L641" (_guard_25 ())
  r.check "L642" (_guard_26 ())
  r.check "L643" (_guard_27 ())
  r.check "L644" (_guard_28 ())
  r.check "L659" (_guard_29 ())
  r.check "L700" (_guard_30 ())
  r.check "L701" (_guard_31 ())
  r.check "L702" (_guard_32 ())
  r.check "L729" (_guard_33 ())
  r.check "L730" (_guard_34 ())
  r.check "L731" (_guard_35 ())
  r.finish

end IxCCTests.Xv.AdxBmi2Tests
