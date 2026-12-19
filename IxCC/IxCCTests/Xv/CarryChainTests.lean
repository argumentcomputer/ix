import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region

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
  let m := Region.initial 11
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

#guard checkSelectEval add4ZeroStartProg [Region.heap]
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

#guard checkSelectEval add4StoreSepProg [Region.heap, 1]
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

#guard checkSelectEval sub4LoadSepProg [Region.heap, 1]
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

#guard checkSelectEval liveCarryNegProg [0xFFFFFFFFFFFFFFFF, 1, 0xFFFFFFFFFFFFFFFF, 0] (Region.initial 0) fun vp =>
  chainLengths vp == [2, 3]

end IxCCTests.Xv.CarryChainTests
