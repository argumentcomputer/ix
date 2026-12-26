import IxCC.Xv.Select.Vec16
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Register-Resident 128-bit SSE2 SLP, Sole-Pred Block Sinking & Multi-Block Shrink-Wrap Tests

Positive and negative `#guard` controls exercising:
1. All `VecInst` opcodes (`vload128`, `vstore128`, `vmov`, `pxor`/`pand`/`por`/`paddb`/`paddd`,
   `pslld`/`psrld`, `vpshufd`) through `Alloc → Validate → Stacking → X86.Encode`.
2. 4-lane 32-bit SLP chains (`RegSimd.optFunc`) and `validateVecSlice` rejection controls.
3. Combined `SinkJump` + `RegSimd` (`Vec16.optProgram`) on a 2-block 4×4 32-bit ARX matrix
   double-round with bit-exact `Xv.eval` verification and full backend lowering.
4. Multi-block prefix early-return shrink-wrapping (`Stacking.shrinkWrap?` + `Stacking.run`)
   with positive 2-level prefix and negative callee-saved / `r11` controls.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.RegSimdTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCC.Xv.Select.RegSimd IxCCTests.Lir

private def am (base : VReg) (disp : Int32) : Amode VReg :=
  { base := some (.r base), index := none, disp := disp }

private def movRM (dst base : VReg) (disp : Int32) : Inst VReg :=
  .op { mn := .mov, w := .w32, form := .RM } [dst] [.m (am base disp)]

private def addRM (dst src base : VReg) (disp : Int32) : Inst VReg :=
  .op { mn := .add, w := .w32, form := .RM } [dst] [.r src, .m (am base disp)]

private def xorRM (dst src base : VReg) (disp : Int32) : Inst VReg :=
  .op { mn := .xor, w := .w32, form := .RM } [dst] [.r src, .m (am base disp)]

private def addMR (dst a b : VReg) : Inst VReg :=
  .op { mn := .add, w := .w32, form := .MR } [dst] [.r a, .r b]

private def xorMR (dst a b : VReg) : Inst VReg :=
  .op { mn := .xor, w := .w32, form := .MR } [dst] [.r a, .r b]

private def rorMI (dst a : VReg) (k : Word) : Inst VReg :=
  .op { mn := .ror, w := .w32, form := .MI } [dst] [.r a, .i k]

private def movMR (base : VReg) (disp : Int32) (src : VReg) : Inst VReg :=
  .op { mn := .mov, w := .w32, form := .MR } [] [.m (am base disp), .r src]

/-! ## 1. All 12 `VecInst` opcodes through `Alloc → Validate → Stacking → X86.Encode` -/

private def allVecOpcodesProg : VProgram :=
  let b0 : Block VReg := {
    params := []
    body := #[
      .vec (.vload128 .xmm0 (am 0 0)),
      .vec (.vload128 .xmm1 (am 0 16)),
      .vec (.vmov .xmm2 .xmm0),
      .vec (.vbin .pxor .xmm2 .xmm1),
      .vec (.vbin .pand .xmm2 .xmm0),
      .vec (.vbin .por .xmm2 .xmm1),
      .vec (.vbin .paddb .xmm2 .xmm0),
      .vec (.vbin .paddd .xmm2 .xmm1),
      .vec (.vshift .pslld .xmm2 7),
      .vec (.vshift .psrld .xmm2 3),
      .vec (.vpshufd .xmm3 .xmm2 0x39),
      .vec (.vstore128 (am 0 0) .xmm3)
    ]
    term := .ret [0]
  }
  { funcs := #[{ name := "vec_all", conv := .sysvExport "vec_all", params := [0], results := 1, blocks := #[b0] }], main := 0 }

private def lowerAndCheck (p : VProgram) : Bool :=
  match Alloc.run {} p with
  | .error _ => false
  | .ok res =>
      match Validate.run {} p res.outs with
      | .error _ => false
      | .ok lp =>
          let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
            if g == p.main then some [.word] else none
          match Stacking.run lp (Stacking.produce lp) reps {} with
          | .error _ => false
          | .ok st =>
              match st.program.checkK with
              | .error _ => false
              | .ok checked =>
                  match X86.Encode.encode checked with
                  | .error _ => false
                  | .ok enc => enc.text.size > 0

private def _guard_1 (_ : Unit) : Bool :=
  lowerAndCheck allVecOpcodesProg == true

/-! ## 2. 4-lane 32-bit SLP chain (`RegSimd.optFunc`) + negative `validateVecSlice` controls -/

private def simpleAddXorSlice : List (Inst VReg) := [
  movRM 10 0 0, movRM 11 0 4, movRM 12 0 8, movRM 13 0 12,
  movRM 20 0 16, movRM 21 0 20, movRM 22 0 24, movRM 23 0 28,
  addMR 30 10 20, addMR 31 11 21, addMR 32 12 22, addMR 33 13 23,
  xorMR 40 30 20, xorMR 41 31 21, xorMR 42 32 22, xorMR 43 33 23,
  movMR 0 0 40, movMR 0 4 41, movMR 0 8 42, movMR 0 12 43
]

private def simpleAddXorBlock : Block VReg :=
  { params := [], body := simpleAddXorSlice.toArray, term := .ret [0] }

private def _guard_2 (_ : Unit) : Bool :=
  (findBlockPlan simpleAddXorBlock).isSome == true

-- Negative control 1: overlapping row offsets (`0` and `8` overlap by 8 bytes) rejected
private def _guard_3 (_ : Unit) : Bool :=
  validateVecSlice (some (.r 0)) #[0, 8] simpleAddXorSlice
    [.vload128 .xmm0 (am 0 0), .vload128 .xmm1 (am 0 8), .vbin .paddd .xmm0 .xmm1,
     .vbin .pxor .xmm0 .xmm1, .vstore128 (am 0 0) .xmm0]
    (sliceDefs simpleAddXorSlice) == false

-- Negative control 2: wrong vector op (`pxor` instead of `paddd`) rejected
private def _guard_4 (_ : Unit) : Bool :=
  validateVecSlice (some (.r 0)) #[0, 16] simpleAddXorSlice
    [.vload128 .xmm0 (am 0 0), .vload128 .xmm1 (am 0 16), .vbin .pxor .xmm0 .xmm1,
     .vbin .pxor .xmm0 .xmm1, .vstore128 (am 0 0) .xmm0]
    (sliceDefs simpleAddXorSlice) == false

-- Negative control 3: base register clobbered in `dead` rejected
private def _guard_5 (_ : Unit) : Bool :=
  validateVecSlice (some (.r 0)) #[0, 16] simpleAddXorSlice
    [.vload128 .xmm0 (am 0 0), .vload128 .xmm1 (am 0 16), .vbin .paddd .xmm0 .xmm1,
     .vbin .pxor .xmm0 .xmm1, .vstore128 (am 0 0) .xmm0]
    (0 :: sliceDefs simpleAddXorSlice) == false

-- Negative control 4: partial 3-lane slice (lane 3 never read/written) rejected
private def partial3LaneSlice : List (Inst VReg) := [
  movRM 10 0 0, movRM 11 0 4, movRM 12 0 8,
  movRM 20 0 16, movRM 21 0 20, movRM 22 0 24,
  addMR 30 10 20, addMR 31 11 21, addMR 32 12 22,
  movMR 0 0 30, movMR 0 4 31, movMR 0 8 32
]

private def _guard_6 (_ : Unit) : Bool :=
  (findBlockPlan { params := [], body := partial3LaneSlice.toArray, term := .ret [0] }).isNone == true

/-! ## 3. Combined `SinkJump` + `RegSimd` (`Vec16.optProgram`) on 2-block 4×4 ARX double-round -/

private def arxTwoBlockProg : VProgram :=
  let b0 : Block VReg := {
    params := []
    body := #[
      -- col 0
      movRM 1140 0 40, addRM 1143 1140 0 24, xorRM 1144 1143 0 72, rorMI 1145 1144 16,
      addRM 1146 1145 0 56, xorMR 1147 1140 1146, rorMI 1148 1147 20,
      addMR 1149 1143 1148, xorMR 1150 1145 1149, rorMI 1151 1150 24,
      addMR 1152 1146 1151, xorMR 1153 1148 1152, rorMI 1154 1153 25,
      movMR 0 24 1149, movMR 0 40 1154, movMR 0 56 1152, movMR 0 72 1151,
      -- col 1
      movRM 1156 0 44, addRM 1159 1156 0 28, xorRM 1160 1159 0 76, rorMI 1161 1160 16,
      addRM 1162 1161 0 60, xorMR 1163 1156 1162, rorMI 1164 1163 20,
      addMR 1165 1159 1164, xorMR 1166 1161 1165, rorMI 1167 1166 24,
      addMR 1168 1162 1167, xorMR 1169 1164 1168, rorMI 1170 1169 25,
      movMR 0 28 1165, movMR 0 44 1170, movMR 0 60 1168, movMR 0 76 1167,
      -- col 2
      movRM 1172 0 48, addRM 1175 1172 0 32, xorRM 1176 1175 0 80, rorMI 1177 1176 16,
      addRM 1178 1177 0 64, xorMR 1179 1172 1178, rorMI 1180 1179 20,
      addMR 1181 1175 1180, xorMR 1182 1177 1181, rorMI 1183 1182 24,
      addMR 1184 1178 1183, xorMR 1185 1180 1184, rorMI 1186 1185 25,
      movMR 0 32 1181, movMR 0 48 1186, movMR 0 64 1184, movMR 0 80 1183,
      -- col 3 preloads
      movRM 1187 0 36, movRM 1188 0 52, movRM 1189 0 68
    ]
    term := .jmp { target := 1, args := [] }
  }
  let b1 : Block VReg := {
    params := []
    body := #[
      -- col 3
      addMR 539 1187 1188, xorRM 540 539 0 84, rorMI 543 540 16,
      addMR 544 1189 543, xorMR 545 1188 544, rorMI 548 545 20,
      addMR 549 539 548, xorMR 550 543 549, rorMI 553 550 24,
      addMR 554 544 553, xorMR 555 548 554, rorMI 558 555 25,
      -- diag 0
      addMR 568 1149 1170, xorMR 569 553 568, rorMI 572 569 16,
      addMR 573 1184 572, xorMR 574 1170 573, rorMI 577 574 20,
      addMR 578 568 577, xorMR 579 572 578, rorMI 582 579 24,
      addMR 583 573 582, xorMR 584 577 583, rorMI 587 584 25,
      movMR 0 24 578, movMR 0 44 587, movMR 0 64 583, movMR 0 84 582,
      -- diag 1
      addMR 597 1165 1186, xorMR 598 1151 597, rorMI 601 598 16,
      addMR 602 554 601, xorMR 603 1186 602, rorMI 606 603 20,
      addMR 607 597 606, xorMR 608 601 607, rorMI 611 608 24,
      addMR 612 602 611, xorMR 613 606 612, rorMI 616 613 25,
      movMR 0 28 607, movMR 0 48 616, movMR 0 68 612, movMR 0 72 611,
      -- diag 2
      addMR 626 1181 558, xorMR 627 1167 626, rorMI 630 627 16,
      addMR 631 1152 630, xorMR 632 558 631, rorMI 635 632 20,
      addMR 636 626 635, xorMR 637 630 636, rorMI 640 637 24,
      addMR 641 631 640, xorMR 642 635 641, rorMI 645 642 25,
      movMR 0 32 636, movMR 0 52 645, movMR 0 56 641, movMR 0 76 640,
      -- diag 3
      addMR 655 549 1154, xorMR 656 1183 655, rorMI 659 656 16,
      addMR 660 1168 659, xorMR 661 1154 660, rorMI 664 661 20,
      addMR 665 655 664, xorMR 666 659 665, rorMI 669 666 24,
      addMR 670 660 669, xorMR 671 664 670, rorMI 674 671 25,
      movMR 0 36 665, movMR 0 40 674, movMR 0 60 670, movMR 0 80 669
    ]
    term := .ret [0]
  }
  { funcs := #[{ name := "arx2", conv := .sysvExport "arx2", params := [0], results := 1, blocks := #[b0, b1] }], main := 0 }

private def arxOpt : VProgram := Vec16.optProgram arxTwoBlockProg

private def countVecInsts (p : VProgram) : Nat :=
  p.funcs.foldl (fun n f =>
    f.blocks.foldl (fun n b =>
      b.body.foldl (fun n i => match i with | .vec _ => n + 1 | _ => n) n) n) 0

private def countPshufd (p : VProgram) : Nat :=
  p.funcs.foldl (fun n f =>
    f.blocks.foldl (fun n b =>
      b.body.foldl (fun n i => match i with | .vec (.vpshufd ..) => n + 1 | _ => n) n) n) 0

-- Combined `SinkJump` + `RegSimd` fires with optimal 6 `pshufd`s (zero load shuffles)
private def _guard_7 (_ : Unit) : Bool :=
  countVecInsts arxOpt == 62
private def _guard_8 (_ : Unit) : Bool :=
  countPshufd arxOpt == 6
-- And lowers cleanly through `Alloc → Validate → Stacking → X86.Encode`
private def _guard_9 (_ : Unit) : Bool :=
  lowerAndCheck arxOpt == true

private def countPshufb (p : VProgram) : Nat :=
  p.funcs.foldl (fun n f =>
    f.blocks.foldl (fun n b =>
      b.body.foldl (fun n i => match i with | .vec (.vbin .pshufb ..) => n + 1 | _ => n) n) n) 0

-- Byte-multiple rotates (16, 24) stay `psrld`/`pslld`/`por` on the portable target: the
-- selector's SLP pass emits no SSSE3 `pshufb`, so the result is admitted at `.base`.
private def _guard_10 (_ : Unit) : Bool :=
  countPshufb arxOpt == 0
private def _guard_11 (_ : Unit) : Bool :=
  progAllowsIsa .base arxOpt == true
private def _guard_12 (_ : Unit) : Bool :=
  countPshufb (RegSimd.optProgramWith .base arxTwoBlockProg) == 0
private def _guard_13 (_ : Unit) : Bool :=
  progAllowsIsa .base (RegSimd.optProgramWith .base arxTwoBlockProg) == true

-- Bit-exact `Xv.eval` agreement on a seeded 16-word state buffer
private def evalWords (p : VProgram) : Option (List Word × List Word) :=
  let mem := Region.initial 42
  match Xv.eval p 100 [Region.heap] mem Region.ctx with
  | .ok (ret, mem') =>
      some (ret, (List.range 16).map fun i => mem'.read64 (Region.heap + UInt64.ofNat (8 * i)))
  | _ => none

private def _guard_14 (_ : Unit) : Bool :=
  (evalWords arxTwoBlockProg).isSome == true
private def _guard_15 (_ : Unit) : Bool :=
  evalWords arxOpt == evalWords arxTwoBlockProg

/-! ## 4. Multi-block prefix early-return shrink-wrapping (`Stacking.shrinkWrap?`) -/

private def r (g : X86.GPR) : Loc := .reg g

private def twoLevelPrefixFunc : Func Loc := {
  name := "two_lvl"
  conv := .sysvExport "two_lvl"
  params := [r .rdi]
  results := 1
  blocks := #[
    -- b0: cmp rdi, 1; je b1, b2
    { body := #[]
      term := .jcc (Select.row .cmp .w64 .MI8) [.r (r .rdi), .i 1] [] .eq
        { target := 1, args := [] } { target := 2, args := [] } },
    -- b1: fast ret 1
    { body := #[.op (Select.row .mov .w32 .OI) [r .rax] [.i 1]]
      term := .ret [r .rax] },
    -- b2: lea rax, [rdi - 2]; cmp rax, 1; je b3, b4
    { body := #[.op (Select.row .lea .w64 .RM) [r .rax] [.m { base := some (.r (r .rdi)), index := none, disp := -2 }]]
      term := .jcc (Select.row .cmp .w64 .MI8) [.r (r .rax), .i 1] [] .eq
        { target := 3, args := [] } { target := 4, args := [] } },
    -- b3: fast ret 3
    { body := #[.op (Select.row .mov .w32 .OI) [r .rax] [.i 3]]
      term := .ret [r .rax] },
    -- b4: slow path using callee-saved rbx + recursive call
    { body := #[
        .move (r .rbx) (r .rax),
        .move (r .rdi) (r .rbx),
        .call 0 [r .rdi] [r .rax],
        .op (Select.row .add .w64 .MR) [r .rax] [.r (r .rax), .r (r .rbx)]
      ]
      term := .ret [r .rax] }
  ]
}

private def twoLevelLayout : Stacking.FrameLayout :=
  Stacking.FrameLayout.produce twoLevelPrefixFunc.facts

private def _guard_16 (_ : Unit) : Bool :=
  Stacking.shrinkWrap? twoLevelPrefixFunc twoLevelLayout twoLevelPrefixFunc.facts ==
    some { pfx := [0, 2], fastRets := [1, 3], slows := [4], checked := true }

private def _guard_17 (_ : Unit) : Bool :=
  let lp : LProgram := { funcs := #[twoLevelPrefixFunc], main := 0 }
  match Stacking.run lp [twoLevelLayout] (fun g => if g == 0 then some [.word] else none) {} with
  | .ok st =>
      match st.program.checkK with
      | .ok checked =>
          match X86.Encode.encode checked with
          | .ok enc => enc.text.size > 0
          | .error _ => false
      | .error _ => false
  | .error _ => false

-- Negative control: if b2 clobbers `r11` on a checked function, b2 must NOT enter `pfx`
private def clobberR11PrefixFunc : Func Loc := {
  name := "clobber_r11"
  params := [r .rdi]
  results := 1
  blocks := #[
    { body := #[]
      term := .jcc (Select.row .cmp .w64 .MI8) [.r (r .rdi), .i 1] [] .eq
        { target := 1, args := [] } { target := 2, args := [] } },
    { body := #[.op (Select.row .mov .w32 .OI) [r .rax] [.i 1]]
      term := .ret [r .rax] },
    { body := #[.op (Select.row .lea .w64 .RM) [r .r11] [.m { base := some (.r (r .rdi)), index := none, disp := -2 }]]
      term := .jcc (Select.row .cmp .w64 .MI8) [.r (r .r11), .i 1] [] .eq
        { target := 3, args := [] } { target := 4, args := [] } },
    { body := #[.op (Select.row .mov .w32 .OI) [r .rax] [.i 3]]
      term := .ret [r .rax] },
    { body := #[
        .move (r .rbx) (r .r11),
        .move (r .rdi) (r .rbx),
        .call 0 [r .rdi] [r .rax]
      ]
      term := .ret [r .rax] }
  ]
}

private def clobberR11Layout : Stacking.FrameLayout :=
  Stacking.FrameLayout.produce clobberR11PrefixFunc.facts

-- Only b0 is shrink-wrapped; b2 is safely kept as a slow target because it writes r11!
private def _guard_18 (_ : Unit) : Bool :=
  Stacking.shrinkWrap? clobberR11PrefixFunc clobberR11Layout clobberR11PrefixFunc.facts ==
    some { pfx := [0], fastRets := [1], slows := [2], checked := true }


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.RegSimdTests"
  r.check "L91" (_guard_1 ())
  r.check "L106" (_guard_2 ())
  r.check "L109" (_guard_3 ())
  r.check "L115" (_guard_4 ())
  r.check "L121" (_guard_5 ())
  r.check "L134" (_guard_6 ())
  r.check "L215" (_guard_7 ())
  r.check "L216" (_guard_8 ())
  r.check "L218" (_guard_9 ())
  r.check "L227" (_guard_10 ())
  r.check "L228" (_guard_11 ())
  r.check "L229" (_guard_12 ())
  r.check "L230" (_guard_13 ())
  r.check "L240" (_guard_14 ())
  r.check "L241" (_guard_15 ())
  r.check "L281" (_guard_16 ())
  r.check "L284" (_guard_17 ())
  r.check "L325" (_guard_18 ())
  r.finish

end IxCCTests.Xv.RegSimdTests
