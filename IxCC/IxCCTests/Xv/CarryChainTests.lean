import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCC.X86.ByteEval
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Certified Post-Selection Carry-Chain Fusion Tests (`IxCCTests.Xv.CarryChainTests`)

End-to-end `#guard` controls verifying `CarryChain.optProgram` (wired into
`Vec16.optFunc` / `Select.select`):
1. 4-limb `addCarry64` (`c = 0` start) collapses into ONE 5-row `.chain` (`add + 3×adc + setb`, 0 `cmp`).
2. 4-limb `addCarry64` (variable carry, store-separated) collapses into ONE 6-row `.chain` (`cmp + 4×adc + setb`).
3. 4-limb `subBorrow64` (variable borrow, load-separated) hoists loads and collapses into ONE 6-row `.chain` (`cmp + 4×sbb + setb`).
4. Negative control: when an intermediate carry is live/returned, fusion does NOT drop it and `Xv.eval == Lir.eval`.
5. Every test passes `Select → Alloc → Validate → Stacking → checkK → X86.Encode` and bit-exact `Xv.eval == Lir.eval`.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.CarryChainTests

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

private def chainLengths (p : VProgram) : List Nat :=
  p.funcs.toList.flatMap fun f =>
    f.blocks.toList.flatMap fun b =>
      b.body.toList.filterMap fun
        | .chain parts => some parts.length
        | _ => none

private def memFromWords (words : List Word) : X86.Memory :=
  let m := Region.initial (max 11 (UInt64.ofNat words.length))
  words.zipIdx.foldl (init := m) fun acc (w, i) =>
    match acc.write? .w64 (Region.heap + UInt64.ofNat (i * 8)) w with
    | .ok acc' => acc'
    | .error _ => acc

private def sameDone : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, _), .ok (v2, _) => v1 == v2
  | _, _ => false

private def checkSelectEval (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (checkVp : VProgram → Bool) : Bool :=
  match Select.select p with
  | .error _ => false
  | .ok vp =>
      checkVp vp &&
      lowerAndCheck vp args.length &&
      sameDone (Xv.eval vp 200 args mem Region.ctx) (Lir.eval p 200 args mem Region.ctx)

/-! ## 1. 4-limb `addCarry64` (`c = 0` start, adjacent) → ONE 5-row `.chain` -/

private def add4ZeroStartProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .assign 11 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 12 (.load .w64 .zero { base := some (.v 0), disp := 16 }),
      .assign 13 (.load .w64 .zero { base := some (.v 0), disp := 24 }),
      .assign 20 (.load .w64 .zero { base := some (.v 0), disp := 32 }),
      .assign 21 (.load .w64 .zero { base := some (.v 0), disp := 40 }),
      .assign 22 (.load .w64 .zero { base := some (.v 0), disp := 48 }),
      .assign 23 (.load .w64 .zero { base := some (.v 0), disp := 56 }),
      .limb 30 40 (.addCarry64 (.v 10) (.v 20) (.imm 0)),
      .limb 31 41 (.addCarry64 (.v 11) (.v 21) (.v 40)),
      .limb 32 42 (.addCarry64 (.v 12) (.v 22) (.v 41)),
      .limb 33 43 (.addCarry64 (.v 13) (.v 23) (.v 42)),
      .store .w64 { base := some (.v 0), disp := 64 } (.v 30),
      .store .w64 { base := some (.v 0), disp := 72 } (.v 31),
      .store .w64 { base := some (.v 0), disp := 80 } (.v 32),
      .store .w64 { base := some (.v 0), disp := 88 } (.v 33),
      .assign 50 (.bin .xor .w64 (.v 30) (.v 31)),
      .assign 51 (.bin .xor .w64 (.v 32) (.v 33)),
      .assign 52 (.bin .xor .w64 (.v 50) (.v 51)),
      .assign 53 (.bin .add .w64 (.v 52) (.v 43))
    ]
    term := .ret [.v 53]
  }
  { funcs := #[{ name := "add4_zero", conv := .sysvExport "add4_zero", params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_1 (_ : Unit) : Bool :=
  checkSelectEval add4ZeroStartProg [Region.heap]
    (memFromWords [0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
                   1, 0, 0, 0]) fun vp =>
    chainLengths vp == [5]

/-! ## 2. 4-limb `addCarry64` (variable carry, store-separated) → ONE 6-row `.chain` -/

private def add4StoreSepProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .assign 11 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 12 (.load .w64 .zero { base := some (.v 0), disp := 16 }),
      .assign 13 (.load .w64 .zero { base := some (.v 0), disp := 24 }),
      .assign 20 (.load .w64 .zero { base := some (.v 0), disp := 32 }),
      .assign 21 (.load .w64 .zero { base := some (.v 0), disp := 40 }),
      .assign 22 (.load .w64 .zero { base := some (.v 0), disp := 48 }),
      .assign 23 (.load .w64 .zero { base := some (.v 0), disp := 56 }),
      .limb 30 40 (.addCarry64 (.v 10) (.v 20) (.v 1)),
      .store .w64 { base := some (.v 0), disp := 64 } (.v 30),
      .limb 31 41 (.addCarry64 (.v 11) (.v 21) (.v 40)),
      .store .w64 { base := some (.v 0), disp := 72 } (.v 31),
      .limb 32 42 (.addCarry64 (.v 12) (.v 22) (.v 41)),
      .store .w64 { base := some (.v 0), disp := 80 } (.v 32),
      .limb 33 43 (.addCarry64 (.v 13) (.v 23) (.v 42)),
      .store .w64 { base := some (.v 0), disp := 88 } (.v 33),
      .assign 50 (.load .w64 .zero { base := some (.v 0), disp := 64 }),
      .assign 51 (.load .w64 .zero { base := some (.v 0), disp := 88 }),
      .assign 52 (.bin .xor .w64 (.v 50) (.v 51)),
      .assign 53 (.bin .add .w64 (.v 52) (.v 43))
    ]
    term := .ret [.v 53]
  }
  { funcs := #[{ name := "add4_stores", conv := .sysvExport "add4_stores", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_2 (_ : Unit) : Bool :=
  checkSelectEval add4StoreSepProg [Region.heap, 1]
    (memFromWords [0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
                   0, 0, 0, 0]) fun vp =>
    chainLengths vp == [6]

/-! ## 3. 4-limb `subBorrow64` (variable borrow, load-separated) → ONE 6-row `.chain` -/

private def sub4LoadSepProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .assign 10 (.load .w64 .zero { base := some (.v 0), disp := 0 }),
      .assign 20 (.load .w64 .zero { base := some (.v 0), disp := 32 }),
      .limb 30 40 (.subBorrow64 (.v 10) (.v 20) (.v 1)),
      .assign 11 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 21 (.load .w64 .zero { base := some (.v 0), disp := 40 }),
      .limb 31 41 (.subBorrow64 (.v 11) (.v 21) (.v 40)),
      .assign 12 (.load .w64 .zero { base := some (.v 0), disp := 16 }),
      .assign 22 (.load .w64 .zero { base := some (.v 0), disp := 48 }),
      .limb 32 42 (.subBorrow64 (.v 12) (.v 22) (.v 41)),
      .assign 13 (.load .w64 .zero { base := some (.v 0), disp := 24 }),
      .assign 23 (.load .w64 .zero { base := some (.v 0), disp := 56 }),
      .limb 33 43 (.subBorrow64 (.v 13) (.v 23) (.v 42)),
      .assign 50 (.bin .xor .w64 (.v 30) (.v 31)),
      .assign 51 (.bin .xor .w64 (.v 32) (.v 33)),
      .assign 52 (.bin .xor .w64 (.v 50) (.v 51)),
      .assign 53 (.bin .add .w64 (.v 52) (.v 43))
    ]
    term := .ret [.v 53]
  }
  { funcs := #[{ name := "sub4_loads", conv := .sysvExport "sub4_loads", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_3 (_ : Unit) : Bool :=
  checkSelectEval sub4LoadSepProg [Region.heap, 1]
    (memFromWords [0, 0, 0, 0, 0, 0, 0, 0]) fun vp =>
    chainLengths vp == [6]

/-! ## 4. Negative control: live intermediate carry is NOT eliminated -/

private def liveCarryNegProg : Lir.Program :=
  let b0 : Lir.Block := {
    params := []
    body := #[
      .limb 10 11 (.addCarry64 (.v 0) (.v 1) (.imm 0)),
      .limb 12 13 (.addCarry64 (.v 2) (.v 3) (.v 11)),
      .assign 14 (.bin .add .w64 (.v 10) (.v 12)),
      .assign 15 (.bin .add .w64 (.v 14) (.v 11)),
      .assign 16 (.bin .add .w64 (.v 15) (.v 13))
    ]
    term := .ret [.v 16]
  }
  { funcs := #[{ name := "live_carry_neg", conv := .sysvExport "live_carry_neg", params := [0, 1, 2, 3], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_4 (_ : Unit) : Bool :=
  checkSelectEval liveCarryNegProg [0xFFFFFFFFFFFFFFFF, 1, 0xFFFFFFFFFFFFFFFF, 0] (Region.initial 0) fun vp =>
    chainLengths vp == [2, 3]

/-! ## 5. `X86.maxChain = 64`: 32-row & 64-row physical `X86.Instr.chain` + 65-row rejection -/

private def _guard_5 (_ : Unit) : Bool :=
  X86.maxChain == 64
private def _guard_6 (_ : Unit) : Bool :=
  CarryChain.scanWindowLimit == 64

private def mkLongX86Chain (nRows : Nat) : X86.Op × List X86.Arg × List (X86.Op × List X86.Arg) :=
  let first : X86.Op × List X86.Arg := ({ mn := .add, w := .w64, form := .MR }, [.reg .rax, .reg .rcx])
  let step : X86.Op × List X86.Arg := ({ mn := .adc, w := .w64, form := .MI8 }, [.reg .rax, .imm 0xFFFFFFFFFFFFFFFE])
  let trail : X86.Op × List X86.Arg := (X86.Op.setccM .unsignedLt, [.reg .rsi])
  (first.1, first.2, List.replicate (nRows - 2) step ++ [trail])

private def checkLongX86Chain (nRows : Nat) (expectedRax : Word) : Bool :=
  let (o0, a0, rest) := mkLongX86Chain nRows
  let allParts := (o0, a0) :: rest
  let instr : X86.Instr := .chain (o0, a0) rest
  let bytes := (X86.Encode.encodeInstr instr).bytes
  let regs : X86.Registers := fun
    | .rax => 100
    | .rcx => 0xFFFFFFFFFFFFFFF6 -- -10: 100 + (-10) = 90, CF = 1
    | _ => 0
  let core0 : X86.Core := { registers := regs, memory := Region.initial 0 }
  match X86.ByteEval.run bytes 0x1000 nRows ⟨core0, 0x1000, {}⟩ with
  | .error _ => false
  | .ok st =>
      X86.chainOk allParts &&
      instr.wellFormed &&
      bytes.size > 0 &&
      st.core.readReg .rax == expectedRax &&
      st.core.readReg .rsi == 1 &&
      st.rip == 0x1000 + UInt64.ofNat bytes.size

private def _guard_7 (_ : Unit) : Bool :=
  checkLongX86Chain 32 60 == true
private def _guard_8 (_ : Unit) : Bool :=
  checkLongX86Chain 64 28 == true

private def check65ChainRejected : Bool :=
  let (o0, a0, rest) := mkLongX86Chain 65
  !X86.chainOk ((o0, a0) :: rest) && !(X86.Instr.chain (o0, a0) rest).wellFormed

private def _guard_9 (_ : Unit) : Bool :=
  check65ChainRejected == true

/-! ## 6. Wide-window (`> 12` instructions) `CarryChain.optProgram` fusion -/

private def wideWindowAddProg : Lir.Program :=
  let ld (d : VReg) (off : Int) : Lir.Stmt :=
    .assign d (.load .w64 .zero { base := some (.v 0), disp := off })
  let loads : Array Lir.Stmt := #[
    ld 10 0, ld 11 8, ld 12 16, ld 13 24,
    ld 14 32, ld 15 40, ld 16 48, ld 17 56
  ]
  -- 14 independent loads between the two `addCarry64` limbs (exceeds old limit 12!)
  let midLoads : Array Lir.Stmt := #[
    ld 20 64, ld 21 72, ld 22 80, ld 23 88, ld 24 96, ld 25 104, ld 26 112,
    ld 27 120, ld 28 128, ld 29 136, ld 30 144, ld 31 152, ld 32 160, ld 33 168
  ]
  let b0 : Lir.Block := {
    params := []
    body := loads ++ #[.limb 40 41 (.addCarry64 (.v 10) (.v 11) (.imm 0))] ++
            midLoads ++ #[
              .limb 42 43 (.addCarry64 (.v 12) (.v 13) (.v 41)),
              .assign 50 (.bin .xor .w64 (.v 40) (.v 42)),
              .assign 51 (.bin .add .w64 (.v 50) (.v 43)),
              .assign 52 (.bin .xor .w64 (.v 20) (.v 33)),
              .assign 53 (.bin .add .w64 (.v 51) (.v 52))
            ]
    term := .ret [.v 53]
  }
  { funcs := #[{ name := "wide_win_add", conv := .sysvExport "wide_win_add", params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_10 (_ : Unit) : Bool :=
  checkSelectEval wideWindowAddProg [Region.heap]
    (memFromWords [0xFFFFFFFFFFFFFFFF, 1, 5, 6, 7, 8, 9, 10,
                   11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) fun vp =>
    chainLengths vp == [3]

/-! ## 7. ADX dual-carry fusion: `> 12`-instruction window with load-form `mulx`,
hoisted memory loads, sunk pure stores, and reg-only `mulx` hoisted past a store -/

private def countOp (p : VProgram) (pred : X86.Op → Bool) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc b =>
      b.body.toList.foldl (init := acc) fun acc inst =>
        match inst with
        | .op o _ _ => acc + (if pred o then 1 else 0)
        | .chain parts =>
            parts.foldl (init := acc) fun a (o, _, _) => a + (if pred o then 1 else 0)
        | _ => acc

private def wideAdxMulxProg : VProgram :=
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
  let b0 : Block VReg := {
    params := []
    body := #[
      ld 10 0, ld 11 8, ld 20 16, ld 21 24,
      ld 30 32, ld 31 40, ld 40 48,
      .chain p1,
      -- 14 intervening instructions (> old limit 12): loads + load-form mulx + pure stores + reg-only mulx after store!
      .op mulx64 [80, 81] [.m (am64 0), .r 30],
      ld 100 0, ld 101 8, ld 102 16, ld 103 24,
      ld 104 32, ld 105 40, ld 106 48, ld 41 56,
      st 64 50,
      .op mulx64 [82, 83] [.r 100, .r 101],
      st 72 51,
      .move 107 102,
      .chain p2,
      .op addMR [90] [.r 50, .r 51],
      .op addMR [91] [.r 70, .r 71],
      .op addMR [92] [.r 80, .r 81],
      .op addMR [93] [.r 82, .r 83],
      .op addMR [94] [.r 90, .r 91],
      .op addMR [95] [.r 92, .r 93],
      .op addMR [96] [.r 94, .r 95],
      .op addMR [97] [.r 96, .r 61],
      .op addMR [98] [.r 97, .r 107]
    ]
    term := .ret [98]
  }
  { funcs := #[{ name := "wide_adx_mulx", conv := .sysvExport "wide_adx_mulx",
                 params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def checkWideAdxMulx : Bool :=
  let mem := memFromWords [0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 1, 0,
                           0x8000000000000001, 0xFFFFFFFFFFFFFFFF, 0x8000000000000001, 1, 0, 0]
  let opt := CarryChain.optAdxProgram wideAdxMulxProg
  let evOrig := Xv.eval wideAdxMulxProg 400 [Region.heap] mem Region.ctx
  let evOpt := Xv.eval opt 400 [Region.heap] mem Region.ctx
  let memOk := match evOrig, evOpt with
    | .ok (v0, m0), .ok (v1, m1) =>
        v0 == v1 &&
        m0.read .w64 (Region.heap + 64) == m1.read .w64 (Region.heap + 64) &&
        m0.read .w64 (Region.heap + 72) == m1.read .w64 (Region.heap + 72)
    | _, _ => false
  countOp opt (fun o => o.mn == .adcx) == 2 &&
  countOp opt (fun o => o.mn == .adox) == 2 &&
  lowerAndCheck opt 1 &&
  memOk

private def _guard_11 (_ : Unit) : Bool :=
  checkWideAdxMulx == true

-- `.zero`-seeded dual carry where a load and `mulx` sit between `.zero z` and `.chain p1`
private def zeroPrefixAdxProg : VProgram :=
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
      ld 6 40,
      .op mulx64 [40, 41] [.r 1, .r 4],
      .chain p1,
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
  { funcs := #[{ name := "zero_prefix_adx", conv := .sysvExport "zero_prefix_adx",
                 params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def checkZeroPrefixAdx : Bool :=
  let mem := memFromWords [0xFFFFFFFFFFFFFFFF, 7, 100, 0xFFFFFFFFFFFFFFFE, 9, 200, 0]
  let opt := CarryChain.optAdxProgram zeroPrefixAdxProg
  let evOrig := Xv.eval zeroPrefixAdxProg 300 [Region.heap] mem Region.ctx
  let evOpt := Xv.eval opt 300 [Region.heap] mem Region.ctx
  let memOk := match evOrig, evOpt with
    | .ok (v0, m0), .ok (v1, m1) =>
        v0 == v1 && m0.read .w64 (Region.heap + 48) == m1.read .w64 (Region.heap + 48)
    | _, _ => false
  countOp opt (fun o => o.mn == .adcx) == 2 &&
  countOp opt (fun o => o.mn == .adox) == 2 &&
  lowerAndCheck opt 1 &&
  memOk

private def _guard_12 (_ : Unit) : Bool :=
  checkZeroPrefixAdx == true

-- Negative control: a memory load AFTER a pure store must NOT hoist past the store
private def loadAfterStoreNegProg : VProgram :=
  let addMR := CarryChain.addMR64
  let adcMR := CarryChain.adcMR64
  let am64 (d : Int32) : Amode VReg := { base := some (.r 0), index := none, disp := d }
  let ld (dst : VReg) (d : Int32) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .RM } [dst] [.m (am64 d)]
  let st (d : Int32) (src : VReg) : Inst VReg :=
    .op { mn := .mov, w := .w64, form := .MR } [] [.m (am64 d), .r src]
  let p1 := [(addMR, [50], [.r 10, .r 20]), (adcMR, [51], [.r 11, .r 21])]
  let p2 := [(addMR, [70], [.r 30, .r 40]), (adcMR, [71], [.r 31, .r 41])]
  let b0 : Block VReg := {
    params := []
    body := #[
      ld 10 0, ld 11 8, ld 20 16, ld 21 24,
      ld 30 32, ld 31 40, ld 40 48,
      .chain p1,
      st 56 50,
      ld 41 56, -- MUST NOT hoist above `st 56 50`!
      .chain p2,
      .op addMR [90] [.r 70, .r 71]
    ]
    term := .ret [90]
  }
  { funcs := #[{ name := "load_after_store_neg", conv := .sysvExport "load_after_store_neg",
                 params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def _guard_13 (_ : Unit) : Bool :=
  countOp (CarryChain.optAdxProgram loadAfterStoreNegProg) (fun o => o.mn == .adcx || o.mn == .adox) == 0


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.CarryChainTests"
  r.check "L102" (_guard_1 ())
  r.check "L138" (_guard_2 ())
  r.check "L170" (_guard_3 ())
  r.check "L190" (_guard_4 ())
  r.check "L195" (_guard_5 ())
  r.check "L196" (_guard_6 ())
  r.check "L224" (_guard_7 ())
  r.check "L225" (_guard_8 ())
  r.check "L231" (_guard_9 ())
  r.check "L261" (_guard_10 ())
  r.check "L345" (_guard_11 ())
  r.check "L396" (_guard_12 ())
  r.check "L425" (_guard_13 ())
  r.finish

end IxCCTests.Xv.CarryChainTests
