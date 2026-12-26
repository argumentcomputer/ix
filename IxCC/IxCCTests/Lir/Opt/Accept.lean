import IxCC.Lir.Opt.Driver
import IxCCTests.Lir.Props
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Validator-acceptance regressions for `Lir.Opt.runLocal`

Shapes where the local optimizer's output used to be thrown away by the validator
(`checkFuncWithPlan` under the inferred plan), leaving the whole function unoptimized:

1. a 32-bit store of `(x >>> 32) &&& 0xffffffff` whose redundant mask GVN elides: the
   segment-final memory check compares stored values under the segment's range facts
   (`writesEquivFacts`); a mask that is not redundant (`&&& 0xffff`) may still not be dropped;
2. an invariant loop-header parameter numbered below the function parameter it aliases, used
   only by a step that LICM hoists: plan inference names the hoisted value through the function
   parameter on every edge, so the loop-header meet keeps it; a wrong hoisted step is rejected.

Each accepted case is also checked for `Lir.eval` parity and well-formedness.
-/

namespace IxCCTests.Lir.Opt.Accept

open IxCC IxCC.Lir IxCC.Lir.Opt
open IxCCTests.Lir.Props (digest)

private def mkProg (f : Func) : Program := { funcs := #[f], main := 0 }

private def mkFunc (params : List VReg) (results : Nat) (blocks : Array Block) : Func :=
  { name := "f", params, results, blocks }

private def flatMem : X86.Memory := IxCCTests.Lir.Region.initial 0

private def need (cond : Bool) (label : String) : IO Unit := do
  unless cond do throw (IO.userError s!"Lir.Opt acceptance test failed: {label}")

private def evalSame (p q : Program) (argss : List (List Word)) : Bool :=
  argss.all fun args =>
    digest (Lir.eval p 2000 args flatMem IxCCTests.Lir.Region.ctx) ==
      digest (Lir.eval q 2000 args flatMem IxCCTests.Lir.Region.ctx)

/-- `runLocal` changes `p`, the validator accepts the result, it is well formed, and it agrees with
`p` under `Lir.eval`. Returns the optimized program. -/
private def expectAccepted (label : String) (p : Program) (argss : List (List Word)) : IO Program := do
  let why (r : Except String Unit) : String := match r with | .error e => e | .ok _ => "ok"
  need p.wellFormed s!"{label}: source well formed ({why p.check})"
  let q := runLocal p
  need (q != p) s!"{label}: runLocal transforms the function (validator accepted it)"
  need q.wellFormed s!"{label}: result well formed ({why q.check})"
  need (check p q) s!"{label}: Lir.Opt.check accepts the result"
  need (evalSame p q argss) s!"{label}: Lir.eval parity"
  pure q

private def heap : Word := IxCCTests.Lir.Region.heap

/-- A 32-bit store of `(x >>> 32) &&& mask`. -/
private def maskStore (mask : Word) : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.bin .shr .w64 (.v 1) (.imm 32)),
      .assign 3 (.bin .and .w64 (.v 2) (.imm mask)),
      .store .w32 { base := some (.v 0), disp := 8 } (.v 3)]
    term := .ret [.v 2] }]

/-- The same store with the mask dropped. -/
private def unmaskedStore : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.bin .shr .w64 (.v 1) (.imm 32)),
      .store .w32 { base := some (.v 0), disp := 8 } (.v 2)]
    term := .ret [.v 2] }]

/-- `i := i + (step - 1) + 1` while `i < n`, with the step behind a guard block; the header's
`step'` (`v2`) aliases the function parameter `v11`. -/
private def invStepLoop : Program := mkProg <| mkFunc [10, 11] 1 #[
  { term := .jump ⟨1, [.v 10, .v 11, .imm 0]⟩ },
  { params := [1, 2, 3], term := .br .ult .w64 (.v 3) (.v 1) ⟨2, []⟩ ⟨4, []⟩ },
  { term := .br .ult .w64 (.v 3) (.imm 1000000) ⟨3, []⟩ ⟨5, []⟩ },
  { body := #[
      .assign 4 (.bin .sub .w64 (.v 2) (.imm 1)),
      .assign 5 (.bin .add .w64 (.v 3) (.v 4)),
      .assign 6 (.bin .add .w64 (.v 5) (.imm 1))]
    term := .jump ⟨1, [.v 1, .v 2, .v 6]⟩ },
  { term := .jump ⟨6, []⟩ },
  { term := .jump ⟨6, []⟩ },
  { term := .ret [.v 3] }]

/-- `invStepLoop` with a wrong hoisted step (`step - 2`). -/
private def wrongStepLoop : Program := mkProg <| mkFunc [10, 11] 1 #[
  { body := #[.assign 20 (.bin .sub .w64 (.v 11) (.imm 2))], term := .jump ⟨1, [.imm 0]⟩ },
  { params := [3], term := .br .ult .w64 (.v 3) (.v 10) ⟨2, []⟩ ⟨4, []⟩ },
  { term := .br .ult .w64 (.v 3) (.imm 1000000) ⟨3, []⟩ ⟨5, []⟩ },
  { body := #[
      .assign 5 (.bin .add .w64 (.v 3) (.v 20)),
      .assign 6 (.bin .add .w64 (.v 5) (.imm 1))]
    term := .jump ⟨1, [.v 6]⟩ },
  { term := .jump ⟨6, []⟩ },
  { term := .jump ⟨6, []⟩ },
  { term := .ret [.v 3] }]

/-- Untagged bounds check `idx < ((2*len + 1) >>> 1)` before `br uge idx, len -> trap`,
followed by an element load on the in-bounds arm and an empty fallback arm returning `0`. -/
private def untaggedBceProg : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 3 (.addr { base := some (.v 2), index := some (2, .one), disp := 1 }),
      .assign 4 (.bin .shr .w64 (.v 3) (.imm 1))]
    term := .br .ult .w64 (.v 1) (.v 4) ⟨1, []⟩ ⟨4, []⟩ },
  { term := .br .uge .w64 (.v 1) (.v 2) ⟨2, []⟩ ⟨3, []⟩ },
  { term := .trap, cold := true },
  { body := #[.assign 5 (.load .w32 .zero { base := some (.v 0), index := some (1, .four), disp := 24 })]
    term := .jump ⟨5, [.v 5]⟩ },
  { term := .jump ⟨5, [.imm 0]⟩ },
  { params := [6], term := .ret [.v 6] }]

/-- Negative control: `untaggedBceProg` with the trap guard dropped when only `idx < len + 1` is tested. -/
private def untaggedBceWeak : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 3 (.bin .add .w64 (.v 2) (.imm 1))]
    term := .br .ult .w64 (.v 1) (.v 3) ⟨1, []⟩ ⟨4, []⟩ },
  { term := .br .uge .w64 (.v 1) (.v 2) ⟨2, []⟩ ⟨3, []⟩ },
  { term := .trap, cold := true },
  { body := #[.assign 5 (.load .w32 .zero { base := some (.v 0), index := some (1, .four), disp := 24 })]
    term := .jump ⟨5, [.v 5]⟩ },
  { term := .jump ⟨5, [.imm 0]⟩ },
  { params := [6], term := .ret [.v 6] }]

private def untaggedBceWeakDropTrap : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 3 (.bin .add .w64 (.v 2) (.imm 1))]
    term := .br .ult .w64 (.v 1) (.v 3) ⟨1, []⟩ ⟨3, []⟩ },
  { body := #[.assign 5 (.load .w32 .zero { base := some (.v 0), index := some (1, .four), disp := 24 })]
    term := .jump ⟨4, [.v 5]⟩ },
  { term := .trap, cold := true },
  { term := .jump ⟨4, [.imm 0]⟩ },
  { params := [6], term := .ret [.v 6] }]

/-- Non-loop diamond with a disjoint store `[arr + 24]` on one arm and a header reload `[arr + 8]`
at the merge. -/
private def disjointMergeProg (storeDisp : Int) : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[.assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .br .eq .w64 (.v 1) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
  { body := #[.store .w32 { base := some (.v 0), disp := storeDisp } (.imm 42)]
    term := .jump ⟨3, []⟩ },
  { term := .jump ⟨3, []⟩ },
  { body := #[
      .assign 3 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
      .assign 4 (.bin .add .w64 (.v 2) (.v 3))]
    term := .ret [.v 4] }]

/-- Mutant that drops the header reload at `b3` even when `b1` overwrites `[arr + 8]`. -/
private def aliasingMergeDropLoad : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[.assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .br .eq .w64 (.v 1) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
  { body := #[.store .w32 { base := some (.v 0), disp := 8 } (.imm 42)]
    term := .jump ⟨3, []⟩ },
  { term := .jump ⟨3, []⟩ },
  { body := #[.assign 4 (.bin .add .w64 (.v 2) (.v 2))]
    term := .ret [.v 4] }]

/-- Diamond with a constant branch condition `br eq.64 lhs, 1`. -/
private def constCondDiamond (lhs : Word) : Program := mkProg <| mkFunc [0] 1 #[
  { term := .br .eq .w64 (.imm lhs) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
  { term := .jump ⟨3, [.v 0]⟩ },
  { term := .jump ⟨3, [.imm 3]⟩ },
  { params := [1], term := .ret [.v 1] }]

/-- Two-array header reload `[src + 8]` across a constant-offset store `[dst + 24]` guarded by
modular base disjointness `28 ≤ src - dst ≤ 2^64 - 24`. -/
private def diffBaseConstProg : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[.assign 2 (.bin .sub .w64 (.v 1) (.v 0))]
    term := .br .uge .w64 (.v 2) (.imm 28) ⟨1, []⟩ ⟨4, []⟩ },
  { term := .br .ule .w64 (.v 2) (.imm (UInt64.ofNat (2 ^ 64 - 24))) ⟨2, []⟩ ⟨5, []⟩ },
  { body := #[.assign 3 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
    term := .jump ⟨3, []⟩ },
  { body := #[
      .store .w32 { base := some (.v 0), disp := 24 } (.imm 99),
      .assign 4 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
      .assign 5 (.bin .add .w64 (.v 3) (.v 4))]
    term := .ret [.v 5] },
  { term := .ret [.imm 0] },
  { term := .ret [.imm 0] }]

/-- Negative control: same two-array reload without the `src - dst ≤ 2^64 - 24` upper guard
(allows `src = dst + 16`, where `[dst + 24]` aliases `[src + 8]`). -/
private def diffBaseConstNoUpper : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[.assign 2 (.bin .sub .w64 (.v 1) (.v 0))]
    term := .br .uge .w64 (.v 2) (.imm 28) ⟨1, []⟩ ⟨3, []⟩ },
  { body := #[.assign 3 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
    term := .jump ⟨2, []⟩ },
  { body := #[
      .store .w32 { base := some (.v 0), disp := 24 } (.imm 99),
      .assign 4 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
      .assign 5 (.bin .add .w64 (.v 3) (.v 4))]
    term := .ret [.v 5] },
  { term := .ret [.imm 0] }]

private def diffBaseConstNoUpperDrop : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[.assign 2 (.bin .sub .w64 (.v 1) (.v 0))]
    term := .br .uge .w64 (.v 2) (.imm 28) ⟨1, []⟩ ⟨3, []⟩ },
  { body := #[.assign 3 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
    term := .jump ⟨2, []⟩ },
  { body := #[
      .store .w32 { base := some (.v 0), disp := 24 } (.imm 99),
      .assign 5 (.bin .add .w64 (.v 3) (.v 3))]
    term := .ret [.v 5] },
  { term := .ret [.imm 0] }]

/-- Two-array header reload `[src + 8]` across a scaled-index store `[dst + idx*8 + 24]` guarded by
`idx < lim < 2^58` and `24 + lim*8 ≤ src - dst ≤ 2^64 - 24`. -/
private def diffBaseScaledProg : Program := mkProg <| mkFunc [0, 1, 2, 3] 1 #[
  { term := .br .ult .w64 (.v 2) (.v 3) ⟨1, []⟩ ⟨6, []⟩ },
  { term := .br .ult .w64 (.v 3) (.imm (UInt64.ofNat (2 ^ 58))) ⟨2, []⟩ ⟨7, []⟩ },
  { body := #[
      .assign 4 (.addr { base := none, index := some (3, .eight), disp := 24 }),
      .assign 5 (.bin .sub .w64 (.v 1) (.v 0))]
    term := .br .uge .w64 (.v 5) (.v 4) ⟨3, []⟩ ⟨8, []⟩ },
  { term := .br .ule .w64 (.v 5) (.imm (UInt64.ofNat (2 ^ 64 - 24))) ⟨4, []⟩ ⟨9, []⟩ },
  { body := #[.assign 6 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
    term := .jump ⟨5, []⟩ },
  { body := #[
      .store .w64 { base := some (.v 0), index := some (2, .eight), disp := 24 } (.imm 77),
      .assign 7 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
      .assign 8 (.bin .add .w64 (.v 6) (.v 7))]
    term := .ret [.v 8] },
  { term := .ret [.imm 0] },
  { term := .ret [.imm 0] },
  { term := .ret [.imm 0] },
  { term := .ret [.imm 0] }]

/-- Straight-line array empty-arm fallback (`b1` outside any loop): `markOobArmsCold` marks `b1` cold. -/
private def straightLineOobFunc : Func := mkFunc [0] 1 #[
  { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
  { term := .jump ⟨3, [.imm 0]⟩ },
  { body := #[.assign 1 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .jump ⟨3, [.v 1]⟩ },
  { params := [2], term := .ret [.v 2] }]

/-- Same empty-arm fallback inside a natural loop (`b2` inside loop `b1..b4`): `markOobArmsCold`
leaves `b2.cold == false` to preserve hot-loop fallthrough layout. -/
private def loopOobFunc : Func := mkFunc [0, 1] 1 #[
  { term := .jump ⟨1, [.v 1, .imm 0]⟩ },
  { params := [2, 3], term := .br .eq .w64 (.v 2) (.imm 0) ⟨5, []⟩ ⟨2, []⟩ },
  { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
  { term := .jump ⟨6, [.imm 0]⟩ },
  { body := #[.assign 4 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
    term := .jump ⟨6, [.v 4]⟩ },
  { term := .ret [.v 3] },
  { params := [5]
    body := #[.assign 6 (.bin .sub .w64 (.v 2) (.imm 1)), .assign 7 (.bin .add .w64 (.v 3) (.v 5))]
    term := .jump ⟨1, [.v 6, .v 7]⟩ }]

/-- Program where `mergeJumpAt` merges `b0 → b1`, letting `runLocalAt` fold a branch into `jump b2`,
and the trailing `mergeJumpOnlyAt` coalesces `b2` into `b0` (zero residual forward `.jump`). -/
private def postLocalMergeProg : Program := mkProg <| mkFunc [0] 1 #[
  { body := #[.assign 1 (.bin .and .w64 (.v 0) (.imm 0))]
    term := .jump ⟨1, []⟩ },
  { term := .br .eq .w64 (.v 1) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ },
  { body := #[.assign 2 (.bin .add .w64 (.v 0) (.imm 7))]
    term := .ret [.v 2] },
  { term := .ret [.imm 0] }]

/-- Guard `33 ≤ ((len <<< 1) ||| 1)` followed by constant-index traps `0 ≥ len` and `15 ≥ len`. -/
private def taggedRangeBceProg : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.bin .shl .w64 (.v 1) (.imm 1)),
      .assign 3 (.bin .or .w64 (.v 2) (.imm 1))]
    term := .br .ule .w64 (.imm 33) (.v 3) ⟨1, []⟩ ⟨6, []⟩ },
  { term := .br .uge .w64 (.imm 0) (.v 1) ⟨2, []⟩ ⟨3, []⟩ },
  { term := .trap, cold := true },
  { term := .br .uge .w64 (.imm 15) (.v 1) ⟨4, []⟩ ⟨5, []⟩ },
  { term := .trap, cold := true },
  { term := .jump ⟨7, [.v 1]⟩ },
  { term := .jump ⟨7, [.imm 0]⟩ },
  { params := [4], term := .ret [.v 4] }]

/-- Negative control: `33 ≤ ((len <<< 1) + 1)` does not imply `16 < len` (`len = 16` traps). -/
private def taggedRangeBceAt16 : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.bin .shl .w64 (.v 1) (.imm 1)),
      .assign 3 (.bin .add .w64 (.v 2) (.imm 1))]
    term := .br .ule .w64 (.imm 33) (.v 3) ⟨1, []⟩ ⟨4, []⟩ },
  { term := .br .uge .w64 (.imm 16) (.v 1) ⟨2, []⟩ ⟨3, []⟩ },
  { term := .trap, cold := true },
  { term := .jump ⟨5, [.v 1]⟩ },
  { term := .jump ⟨5, [.imm 0]⟩ },
  { params := [4], term := .ret [.v 4] }]

private def taggedRangeBceAt16Drop : Program := mkProg <| mkFunc [0, 1] 1 #[
  { body := #[
      .assign 2 (.bin .shl .w64 (.v 1) (.imm 1)),
      .assign 3 (.bin .add .w64 (.v 2) (.imm 1))]
    term := .br .ule .w64 (.imm 33) (.v 3) ⟨1, []⟩ ⟨4, []⟩ },
  { term := .jump ⟨3, []⟩ },
  { term := .trap, cold := true },
  { term := .jump ⟨5, [.v 1]⟩ },
  { term := .jump ⟨5, [.imm 0]⟩ },
  { params := [4], term := .ret [.v 4] }]

/-- Loop with an invariant parameter aliasing a dead function parameter (`v11`), merging a
call-free arm and a call arm before a branch that depends on the invariant fact `v1 == 1`. -/
private def postCallMergeLoopProg : Program :=
  let idFn : Func := { name := "id", params := [0], results := 1, blocks := #[{ term := .ret [.v 0] }] }
  let mainFn : Func := mkFunc [10, 11] 1 #[
    { term := .jump ⟨1, [.v 10, .v 11, .imm 0]⟩ },
    { params := [0, 1, 2], term := .br .ult .w64 (.v 2) (.v 0) ⟨2, []⟩ ⟨10, []⟩ },
    { term := .br .eq .w64 (.v 1) (.imm 1) ⟨3, []⟩ ⟨11, []⟩ },
    { term := .br .eq .w64 (.v 2) (.imm 0) ⟨4, []⟩ ⟨5, []⟩ },
    { term := .jump ⟨6, [.v 2]⟩ },
    { body := #[.call [3] 1 [.v 2]], term := .jump ⟨6, [.v 3]⟩ },
    { params := [4], term := .br .eq .w64 (.v 1) (.imm 1) ⟨8, []⟩ ⟨9, []⟩ },
    { term := .ret [.v 2] },
    { body := #[.assign 5 (.bin .add .w64 (.v 4) (.imm 1))]
      term := .jump ⟨1, [.v 0, .v 1, .v 5]⟩ },
    { term := .trap, cold := true },
    { term := .jump ⟨7, []⟩ },
    { term := .jump ⟨7, []⟩ }]
  { funcs := #[mainFn, idFn], main := 0 }

/-! ### 9. Tagged-transitivity BCE (`x odd ∧ x < lim ∧ lim ≤ 2*len + 1 → x >>> 1 < len`) + negative controls -/

private def taggedTransBceProg (extra : Word) (guardOdd : Bool := true) : Program :=
  mkProg <| mkFunc [0, 1, 2] 1 #[
    -- b0(x=0, lim=1, len=2): guard x odd; tagLen = (len << 1) + extra; br ule lim, tagLen -> b1, b4
    { term := if guardOdd then .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨7, []⟩ else .jump ⟨1, []⟩ },
    { body := #[.assign 3 (.bin .shl .w64 (.v 2) (.imm 1)),
                .assign 4 (.bin .add .w64 (.v 3) (.imm extra))]
      term := .br .ule .w64 (.v 1) (.v 4) ⟨2, []⟩ ⟨5, []⟩ },
    -- b2: br ult x, lim -> b3, b6
    { term := .br .ult .w64 (.v 0) (.v 1) ⟨3, []⟩ ⟨6, []⟩ },
    -- b3: r = x >>> 1; br uge r, len -> b4 (trap), b8 (ret r)
    { body := #[.assign 5 (.bin .shr .w64 (.v 0) (.imm 1))]
      term := .br .uge .w64 (.v 5) (.v 2) ⟨4, []⟩ ⟨8, []⟩ },
    { term := .trap, cold := true },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.v 5] }]

private def taggedTransBceDropTrap (extra : Word) (guardOdd : Bool := true) : Program :=
  mkProg <| mkFunc [0, 1, 2] 1 #[
    { term := if guardOdd then .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨7, []⟩ else .jump ⟨1, []⟩ },
    { body := #[.assign 3 (.bin .shl .w64 (.v 2) (.imm 1)),
                .assign 4 (.bin .add .w64 (.v 3) (.imm extra))]
      term := .br .ule .w64 (.v 1) (.v 4) ⟨2, []⟩ ⟨5, []⟩ },
    { term := .br .ult .w64 (.v 0) (.v 1) ⟨3, []⟩ ⟨6, []⟩ },
    { body := #[.assign 5 (.bin .shr .w64 (.v 0) (.imm 1))]
      term := .jump ⟨8, []⟩ },
    { term := .trap, cold := true },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.v 5] }]

/-! ### 10. Transitive `ovfFromFacts` (`x < lim ∧ lim < 2^58 ∧ step < 2^58 → addC` non-overflow) + negative control -/

private def transOvfAddProg (guardStep : Bool) : Program :=
  let lim58 : Word := UInt64.ofNat (2 ^ 58)
  mkProg <| mkFunc [0, 1, 2] 1 #[
    { term := .br .ult .w64 (.v 1) (.imm lim58) ⟨1, []⟩ ⟨5, []⟩ },
    { term := if guardStep then .br .ult .w64 (.v 2) (.imm lim58) ⟨2, []⟩ ⟨7, []⟩ else .jump ⟨2, []⟩ },
    { term := .br .ult .w64 (.v 0) (.v 1) ⟨3, []⟩ ⟨8, []⟩ },
    { term := .brOvf .addC 3 (.v 0) (.v 2) ⟨4, []⟩ ⟨6, []⟩ },
    { term := .ret [.v 3] },
    { term := .ret [.imm 0] },
    { term := .fail .natOverflow, cold := true },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] }]

private def transOvfAddFolded (guardStep : Bool) : Program :=
  let lim58 : Word := UInt64.ofNat (2 ^ 58)
  mkProg <| mkFunc [0, 1, 2] 1 #[
    { term := .br .ult .w64 (.v 1) (.imm lim58) ⟨1, []⟩ ⟨5, []⟩ },
    { term := if guardStep then .br .ult .w64 (.v 2) (.imm lim58) ⟨2, []⟩ ⟨7, []⟩ else .jump ⟨2, []⟩ },
    { term := .br .ult .w64 (.v 0) (.v 1) ⟨3, []⟩ ⟨8, []⟩ },
    { body := #[.assign 3 (.bin .add .w64 (.v 0) (.v 2))]
      term := .jump ⟨4, []⟩ },
    { term := .ret [.v 3] },
    { term := .ret [.imm 0] },
    { term := .fail .natOverflow, cold := true },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] }]

/-! ### 11. Fact-decided `.select` folding (`Sym.normFactsFuel`) + negative control -/

private def decidedSelectProg (guardX : Bool) : Program :=
  mkProg <| mkFunc [0, 1] 1 #[
    { term := if guardX then .br .uge .w64 (.v 0) (.imm 33) ⟨1, []⟩ ⟨4, []⟩ else .jump ⟨1, []⟩ },
    { body := #[.assign 2 (.select .ult .w64 (.v 0) (.imm 33) (.v 1) (.imm 0))]
      term := .br .eq .w64 (.v 2) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ },
    { term := .ret [.v 2] },
    { term := .trap, cold := true },
    { term := .ret [.imm 0] }]

private def decidedSelectDropTrap : Program :=
  mkProg <| mkFunc [0, 1] 1 #[
    { term := .jump ⟨1, []⟩ },
    { body := #[.assign 2 (.select .ult .w64 (.v 0) (.imm 33) (.v 1) (.imm 0))]
      term := .jump ⟨2, []⟩ },
    { term := .ret [.v 2] },
    { term := .trap, cold := true },
    { term := .ret [.imm 0] }]

/-! ### 12. 1-pred `hoistDiamondBceFunc` + 1-hop `hoistConstBceFunc` (1-hop jump to `.trap`) -/

private def onePredDiamondProg : Program :=
  mkProg <| mkFunc [0] 1 #[
    -- b0(arr=0): len = [arr+8]; tagLen = 2*len+1; jump b1() (1-pred)
    { body := #[.assign 1 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
                .assign 2 (.addr { base := some (.v 1), index := some (1, .one), disp := 1 })]
      term := .jump ⟨1, []⟩ },
    -- b1..b8: 4 constant-index checks k = 0,1,2,3 (k=0 stores 42, k=3 loads [arr+24])
    { term := .br .ult .w64 (.imm 1) (.v 2) ⟨2, []⟩ ⟨9, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 24 } (.imm 42)]
      term := .jump ⟨3, []⟩ },
    { term := .br .ult .w64 (.imm 3) (.v 2) ⟨4, []⟩ ⟨10, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 28 } (.imm 43)]
      term := .jump ⟨5, []⟩ },
    { term := .br .ult .w64 (.imm 5) (.v 2) ⟨6, []⟩ ⟨11, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 32 } (.imm 44)]
      term := .jump ⟨7, []⟩ },
    { term := .br .ult .w64 (.imm 7) (.v 2) ⟨8, []⟩ ⟨12, []⟩ },
    { body := #[.assign 3 (.load .w32 .zero { base := some (.v 0), disp := 24 })]
      term := .jump ⟨13, [.v 3]⟩ },
    { term := .jump ⟨13, [.imm 0]⟩, cold := true },
    { term := .jump ⟨13, [.imm 0]⟩, cold := true },
    { term := .jump ⟨13, [.imm 0]⟩, cold := true },
    { term := .jump ⟨13, [.imm 0]⟩, cold := true },
    { params := [4], term := .ret [.v 4] }]

private def oneHopConstBceProg : Program :=
  mkProg <| mkFunc [0] 1 #[
    -- b0: len = [arr+8]; 4 straight-line constant checks k=1,2,3,4 trapping via 1 empty hop
    { body := #[.assign 1 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
      term := .br .uge .w64 (.imm 1) (.v 1) ⟨1, []⟩ ⟨3, []⟩ },
    { term := .jump ⟨2, []⟩, cold := true },
    { term := .trap, cold := true },
    { body := #[.store .w32 { base := some (.v 0), disp := 28 } (.imm 11)]
      term := .br .uge .w64 (.imm 2) (.v 1) ⟨4, []⟩ ⟨6, []⟩ },
    { term := .jump ⟨5, []⟩, cold := true },
    { term := .trap, cold := true },
    { body := #[.store .w32 { base := some (.v 0), disp := 32 } (.imm 22)]
      term := .br .uge .w64 (.imm 3) (.v 1) ⟨7, []⟩ ⟨9, []⟩ },
    { term := .jump ⟨8, []⟩, cold := true },
    { term := .trap, cold := true },
    { body := #[.store .w32 { base := some (.v 0), disp := 36 } (.imm 33)]
      term := .br .uge .w64 (.imm 4) (.v 1) ⟨10, []⟩ ⟨12, []⟩ },
    { term := .jump ⟨11, []⟩, cold := true },
    { term := .trap, cold := true },
    { body := #[.store .w32 { base := some (.v 0), disp := 40 } (.imm 44)]
      term := .ret [.v 1] }]

/-! ### 13. Odd/even untag-retag roundtrip simplification (`((x>>>1)<<1)+1 → x`, `(x>>>1)<<1 → x`) -/

private def untagRetagProg (guardOdd : Bool) : Program :=
  mkProg <| mkFunc [0] 1 #[
    { term := if guardOdd then .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ else .jump ⟨1, []⟩ },
    { body := #[.assign 1 (.bin .shr .w64 (.v 0) (.imm 1)),
                .assign 2 (.addr { base := some (.v 1), index := some (1, .one), disp := 1 })]
      term := .ret [.v 2] },
    { term := .ret [.imm 0] }]

private def untagRetagFolded (guardOdd : Bool) : Program :=
  mkProg <| mkFunc [0] 1 #[
    { term := if guardOdd then .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ else .jump ⟨1, []⟩ },
    { term := .ret [.v 0] },
    { term := .ret [.imm 0] }]

/-! ### 14. Offset `x + 2 < hi` transitivity (`x < lim ∧ lim < 2^58 ∧ lim + 1 < hi`) + negative control -/

private def plus2TransProg (guardPlus1 : Bool) : Program :=
  let lim58 : Word := UInt64.ofNat (2 ^ 58)
  mkProg <| mkFunc [0, 1, 2] 1 #[
    { term := .br .ult .w64 (.v 1) (.imm lim58) ⟨1, []⟩ ⟨5, []⟩ },
    { body := #[.assign 3 (.bin .add .w64 (.v 1) (.imm 1))]
      term := if guardPlus1 then .br .ult .w64 (.v 3) (.v 2) ⟨2, []⟩ ⟨6, []⟩
              else .br .ule .w64 (.v 1) (.v 2) ⟨2, []⟩ ⟨6, []⟩ },
    { term := .br .ult .w64 (.v 0) (.v 1) ⟨3, []⟩ ⟨7, []⟩ },
    { body := #[.assign 4 (.bin .add .w64 (.v 0) (.imm 2))]
      term := .br .ult .w64 (.v 4) (.v 2) ⟨8, []⟩ ⟨4, []⟩ },
    { term := .trap, cold := true },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.v 4] }]

private def plus2TransDropTrap (guardPlus1 : Bool) : Program :=
  let lim58 : Word := UInt64.ofNat (2 ^ 58)
  mkProg <| mkFunc [0, 1, 2] 1 #[
    { term := .br .ult .w64 (.v 1) (.imm lim58) ⟨1, []⟩ ⟨5, []⟩ },
    { body := #[.assign 3 (.bin .add .w64 (.v 1) (.imm 1))]
      term := if guardPlus1 then .br .ult .w64 (.v 3) (.v 2) ⟨2, []⟩ ⟨6, []⟩
              else .br .ule .w64 (.v 1) (.v 2) ⟨2, []⟩ ⟨6, []⟩ },
    { term := .br .ult .w64 (.v 0) (.v 1) ⟨3, []⟩ ⟨7, []⟩ },
    { body := #[.assign 4 (.bin .add .w64 (.v 0) (.imm 2))]
      term := .jump ⟨8, []⟩ },
    { term := .trap, cold := true },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.imm 0] },
    { term := .ret [.v 4] }]

/-! ### 15. Single-guard `.br` constant-index diamond BCE (`hoistBrDiamondBceOnce`) -/

private def brDiamondBceProg : Program :=
  mkProg <| mkFunc [0, 1] 1 #[
    -- b0(arr=0, len=1): br ugt len, 0 -> b1, b6; followed by 4 constant-index checks k=1,2,3,4
    { term := .br .ugt .w64 (.v 1) (.imm 0) ⟨1, []⟩ ⟨6, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 24 } (.imm 10)]
      term := .br .ult .w64 (.imm 1) (.v 1) ⟨2, []⟩ ⟨7, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 28 } (.imm 20)]
      term := .br .ult .w64 (.imm 2) (.v 1) ⟨3, []⟩ ⟨8, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 32 } (.imm 30)]
      term := .br .ult .w64 (.imm 3) (.v 1) ⟨4, []⟩ ⟨9, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 36 } (.imm 40)]
      term := .br .ult .w64 (.imm 4) (.v 1) ⟨5, []⟩ ⟨10, []⟩ },
    { body := #[.assign 2 (.load .w32 .zero { base := some (.v 0), disp := 24 }),
                .store .w32 { base := some (.v 0), disp := 24 } (.imm 99)]
      term := .jump ⟨11, [.v 2]⟩ },
    { term := .jump ⟨11, [.imm 0]⟩, cold := true },
    { term := .jump ⟨11, [.imm 0]⟩, cold := true },
    { term := .jump ⟨11, [.imm 0]⟩, cold := true },
    { term := .jump ⟨11, [.imm 0]⟩, cold := true },
    { term := .jump ⟨11, [.imm 0]⟩, cold := true },
    { params := [3], term := .ret [.v 3] }]

/-! ### 16. Narrow-store `peelArrayLoopOnce` + `.select` `buildEdgeInv` carry -/

private def narrowStorePeelProg : Program :=
  mkProg <| mkFunc [0, 1] 1 #[
    -- b0(arr=0, n=1): jump b1(n)
    { term := .jump ⟨1, [.v 1]⟩ },
    -- b1(v2): loop with narrow 32-bit masked store index (no linear iv < lim bound)
    { params := [2], term := .br .eq .w64 (.v 2) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ },
    { term := .ret [.v 0] },
    { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨7, []⟩ ⟨4, []⟩ },
    { body := #[.assign 3 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
                .assign 4 (.bin .and .w64 (.v 2) (.imm 0xff))]
      term := .br .ult .w64 (.v 4) (.v 3) ⟨5, []⟩ ⟨6, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), index := some (4, .four), disp := 24 } (.imm 7),
                .assign 5 (.bin .sub .w64 (.v 2) (.imm 1))]
      term := .jump ⟨1, [.v 5]⟩ },
    { body := #[.assign 6 (.bin .sub .w64 (.v 2) (.imm 1))]
      term := .jump ⟨1, [.v 6]⟩ },
    { term := .ret [.v 0] }]

private def selectEdgeCarryProg : Program :=
  mkProg <| mkFunc [0, 1, 2] 1 #[
    -- b0(x=0, len=1, flag=2): s = select ult x, len ? 3 : 1; br eq flag, 0 -> b1, b2
    { body := #[.assign 3 (.select .ult .w64 (.v 0) (.v 1) (.imm 3) (.imm 1))]
      term := .br .eq .w64 (.v 2) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    { term := .jump ⟨3, [.imm 10]⟩ },
    { term := .jump ⟨3, [.imm 20]⟩ },
    -- b3(v4): br eq s, 3 -> b4, b5 (gvnFunc unwraps `br eq s, 3` to `br ult x, len` across merge b3!)
    { params := [4], term := .br .eq .w64 (.v 3) (.imm 3) ⟨4, []⟩ ⟨5, []⟩ },
    { term := .ret [.v 4] },
    { term := .ret [.imm 0] }]

/-! ## Test 17: Renamed `.call` result VRegs in `checkAfterCall` / `checkCallsAndTerm` -/

private def mkTwoFuncProg (f0 f1 : Func) : Program :=
  { funcs := #[f0, f1], main := 0 }

private def idHelperFunc : Func :=
  mkFunc [0] 1 #[{ body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 7))], term := .ret [.v 1] }]

private def pairHelperFunc : Func :=
  mkFunc [0] 2 #[
    { body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 1)),
                .assign 2 (.bin .add .w64 (.v 0) (.imm 2))],
      term := .ret [.v 1, .v 2] }]

private def renamedCallSrc : Program :=
  mkTwoFuncProg
    (mkFunc [0] 1 #[{ body := #[.call [1] 1 [.v 0]], term := .ret [.v 1] }])
    idHelperFunc

private def renamedCallTgt : Program :=
  mkTwoFuncProg
    (mkFunc [0] 1 #[{ body := #[.call [42] 1 [.v 0]], term := .ret [.v 42] }])
    idHelperFunc

private def renamedCallBad : Program :=
  mkTwoFuncProg
    (mkFunc [0] 1 #[{ body := #[.call [42] 1 [.v 0]], term := .ret [.v 0] }])
    idHelperFunc

private def renamedCallDupSrc : Program :=
  mkTwoFuncProg
    (mkFunc [0] 1 #[{ body := #[.call [1, 2] 1 [.v 0]], term := .ret [.v 1] }])
    pairHelperFunc

private def renamedCallDupTgt : Program :=
  mkTwoFuncProg
    (mkFunc [0] 1 #[{ body := #[.call [9, 9] 1 [.v 0]], term := .ret [.v 9] }])
    pairHelperFunc

/-! ## Test 18: OOB-call-tolerant `TagUnswitch.unswitchFunc` (`inBoundsLoopNodes` + `peelAndBceFastLoops`) -/

private def oobCallLoopProg : Program :=
  mkTwoFuncProg
    (mkFunc [0] 1 #[
      -- b0(arr=0): preheader -> b1(iv=1)
      { term := .jump ⟨1, [.imm 1]⟩ },
      -- b1(v1=iv): br ult v1, 9 -> b3, b2 (4 iterations: iv = 1, 3, 5, 7)
      { params := [1], term := .br .ult .w64 (.v 1) (.imm 9) ⟨3, []⟩ ⟨2, []⟩ },
      -- b2: exit
      { term := .ret [.v 0] },
      -- b3: tag check on arr=v0
      { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨4, []⟩ ⟨5, []⟩ },
      -- b4: empty array -> tagged length = 1
      { term := .jump ⟨6, [.imm 1]⟩ },
      -- b5: heap array -> tagged length = 2*len + 1
      { body := #[.assign 2 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
                  .assign 3 (.addr { base := some (.v 2), index := some (2, .one), disp := 1 })]
        term := .jump ⟨6, [.v 3]⟩ },
      -- b6(v4=taggedLen): br uge iv, v4 -> b7 (OOB panic call!), b8 (in-bounds)
      { params := [4], term := .br .uge .w64 (.v 1) (.v 4) ⟨7, []⟩ ⟨8, []⟩ },
      -- b7: OOB panic arm calling helper f1 (not on in-bounds path!)
      { body := #[.call [5] 1 [.v 1], .assign 6 (.bin .add .w64 (.v 1) (.imm 2))]
        term := .jump ⟨1, [.v 6]⟩ },
      -- b8: in-bounds untag + redundant tag/bounds check + store
      { body := #[.assign 7 (.bin .shr .w64 (.v 1) (.imm 1))]
        term := .br .tnz .w64 (.v 0) (.imm 1) ⟨9, []⟩ ⟨10, []⟩ },
      -- b9 cold: trap (from b8 tag check)
      { term := .trap, cold := true },
      -- b10: bounds check against [v0 + 8]
      { body := #[.assign 8 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
        term := .br .uge .w64 (.v 7) (.v 8) ⟨12, []⟩ ⟨11, []⟩ },
      -- b11: store.8 [v0 + v7*1 + 24], 7; iv += 2; jump b1
      { body := #[.store .w8 { base := some (.v 0), index := some (7, .one), disp := 24 } (.imm 7),
                  .assign 9 (.bin .add .w64 (.v 1) (.imm 2))]
        term := .jump ⟨1, [.v 9]⟩ },
      -- b12 cold: trap (from b10 bounds check)
      { term := .trap, cold := true }])
    idHelperFunc

/-! ## Test 19: Large sole-predecessor `findMergeJumpSiteDriver` DSE & batched `ifConvFuncLoop` -/

private def largeMergeDseProg : Program :=
  -- 35 pure statements + dead store.32 in b0, jumping solely to b1 with 35 pure statements +
  -- overwriting store.32 (total 72 > 64 and <= 256 stmts).
  let pad0 : Array Stmt := (List.range 35).toArray.map fun i =>
    .assign (10 + i) (.bin .xor .w64 (.v 1) (.imm (UInt64.ofNat (i + 1))))
  let pad1 : Array Stmt := (List.range 35).toArray.map fun i =>
    .assign (50 + i) (.bin .xor .w64 (.v 2) (.imm (UInt64.ofNat (i + 1))))
  mkProg <| mkFunc [0, 1, 2] 1 #[
    { body := pad0.push (.store .w32 { base := some (.v 0), disp := 24 } (.v 1))
      term := .jump ⟨1, []⟩ },
    { body := #[.store .w32 { base := some (.v 0), disp := 24 } (.v 2)] ++ pad1
      term := .ret [.v 0] }]

private def twoDiamondBatchProg : Program :=
  mkProg <| mkFunc [0, 1] 1 #[
    -- b0(n=0, flag=1): jump b1(iv=0, acc=0)
    { term := .jump ⟨1, [.imm 0, .imm 0]⟩ },
    -- b1(v2=iv, v3=acc): loop header
    { params := [2, 3], term := .br .ult .w64 (.v 2) (.v 0) ⟨2, []⟩ ⟨9, []⟩ },
    -- b2: diamond 1 inside loop
    { term := .br .eq .w64 (.v 2) (.imm 0) ⟨3, []⟩ ⟨4, []⟩ },
    { term := .jump ⟨5, [.imm 10]⟩ },
    { term := .jump ⟨5, [.imm 20]⟩ },
    -- b5(v4): diamond 2 inside loop
    { params := [4], term := .br .eq .w64 (.v 1) (.imm 0) ⟨6, []⟩ ⟨7, []⟩ },
    { term := .jump ⟨8, [.imm 3]⟩ },
    { term := .jump ⟨8, [.imm 7]⟩ },
    -- b8(v5): acc' = acc + v4 + v5; iv' = iv + 1; jump b1
    { params := [5]
      body := #[.assign 6 (.bin .add .w64 (.v 4) (.v 5)),
                .assign 7 (.bin .add .w64 (.v 3) (.v 6)),
                .assign 8 (.bin .add .w64 (.v 2) (.imm 1))]
      term := .jump ⟨1, [.v 8, .v 7]⟩ },
    -- b9: exit
    { term := .ret [.v 3] }]

/-! ## Test 20: Eliminated intermediate `brOvf` VReg over dead-in-target base (`tgtRegOf` fallback) -/

private def oddLoopElimIntermedProg : Program :=
  { funcs := #[
      mkFunc [0] 1 #[{ term := .tail 1 [.v 0, .imm 3] }],
      mkFunc [10, 11] 1 #[
        { term := .jump ⟨1, [.v 10, .v 11]⟩ },
        { params := [0, 1], term := .br .eq .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨3, []⟩ },
        { term := .ret [.v 1] },
        { body := #[.assign 2 (.bin .sub .w64 (.v 0) (.imm 2))]
          term := .br .tnz .w64 (.v 2) (.imm 1) ⟨4, []⟩ ⟨5, []⟩ },
        { term := .jump ⟨6, []⟩ },
        { body := #[.call [] 2 [.v 2]], term := .jump ⟨6, []⟩, cold := true },
        { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨7, []⟩ ⟨8, []⟩ },
        { term := .jump ⟨9, []⟩ },
        { body := #[.call [] 2 [.v 0]], term := .jump ⟨9, []⟩, cold := true },
        { term := .br .ule .w64 (.imm 0x77359403) (.v 1) ⟨15, []⟩ ⟨10, []⟩ },
        { body := #[.assign 12 (.bin .shr .w64 (.v 1) (.imm 1)),
                    .assign 13 (.bin .sub .w64 (.v 1) (.imm 1)),
                    .assign 14 (.bin .mul .w64 (.v 12) (.v 13)),
                    .assign 4 (.bin .or .w64 (.v 14) (.imm 1))]
          term := .brOvf .addC 5 (.v 4) (.v 13) ⟨12, []⟩ ⟨11, []⟩ },
        { term := .fail .natOverflow, cold := true },
        { term := .brOvf .addC 6 (.v 5) (.imm 4) ⟨14, []⟩ ⟨13, []⟩ },
        { term := .fail .natOverflow, cold := true },
        { term := .jump ⟨1, [.v 2, .v 6]⟩ },
        { term := .jump ⟨1, [.v 2, .imm 3]⟩ }],
      mkFunc [0] 0 #[{ term := .ret [] }]],
    main := 0 }

def run : IO Unit := do
  -- 1. redundant store mask
  let p1 := maskStore 0xffffffff
  let q1 ← expectAccepted "store-redundant-mask" p1
    [[heap, 0x1234567890abcdef], [heap, 0xffffffffffffffff], [heap, 7]]
  let masks := q1.funcs[0]!.blocks[0]!.body.foldl (fun n s => match s with
    | .assign _ (.bin .and ..) => n + 1 | _ => n) 0
  need (masks == 0) "store-redundant-mask: the mask is elided"
  need (!check (maskStore 0xffff) unmaskedStore)
    "store-non-redundant-mask: dropping `&&& 0xffff` before a 32-bit store is rejected"
  need (!evalSame (maskStore 0xffff) unmaskedStore [[heap, 0xffffffffffffffff]])
    "store-non-redundant-mask: the mutant is wrong under Lir.eval"
  IO.println "  [ok] redundant store mask elided and accepted; a non-redundant one may not be dropped"
  -- 2. invariant header alias + hoisted step
  let q2 ← expectAccepted "licm-inv-param-alias-step" invStepLoop [[5, 1], [100, 3], [0, 7], [9, 2]]
  need (q2.funcs[0]!.blocks[0]!.body.size ≥ 1) "licm-inv-param-alias-step: the step is hoisted into b0"
  need (!check invStepLoop wrongStepLoop) "licm-inv-param-alias-step: a wrong hoisted step is rejected"
  IO.println "  [ok] invariant header alias: step hoisted and accepted; a wrong hoisted step is rejected"
  -- 3. untagged `lo < ((2*hi+1) >>> 1)` BCE
  let q3 ← expectAccepted "untagged-tagged-bce" untaggedBceProg [[heap, 0], [heap, 1], [heap, 100]]
  let traps3 := q3.funcs[0]!.blocks.toList.countP fun b => match b.term with | .trap => true | _ => false
  need (traps3 == 0) "untagged-tagged-bce: redundant trap check eliminated"
  need (!check untaggedBceWeak untaggedBceWeakDropTrap)
    "untagged-tagged-bce: dropping trap under weak `idx < len + 1` guard is rejected"
  IO.println "  [ok] untagged tagged-bounds BCE eliminates trap; weak guard rejected"
  -- 4. disjoint-store memEq survival across non-loop merge (+ aliasing negative control)
  let q4 ← expectAccepted "disjoint-store-merge-memeq" (disjointMergeProg 24) [[heap, 0], [heap, 1]]
  let countLoads64 (p : Program) : Nat :=
    p.funcs[0]!.blocks.toList.foldl (init := 0) fun acc b =>
      acc + b.body.toList.countP fun | .assign _ (.load .w64 ..) => true | _ => false
  need (countLoads64 q4 == 1) "disjoint-store-merge-memeq: header reload eliminated across disjoint store"
  let q4Alias := runLocal (disjointMergeProg 8)
  need (countLoads64 q4Alias == 2) "aliasing-store-merge-memeq: aliasing store preserves header reload"
  need (!check (disjointMergeProg 8) aliasingMergeDropLoad)
    "aliasing-store-merge-memeq: dropping header reload across aliasing store is rejected"
  need (!evalSame (disjointMergeProg 8) aliasingMergeDropLoad [[heap, 0]])
    "aliasing-store-merge-memeq: dropping header reload across aliasing store is wrong under Lir.eval"
  IO.println "  [ok] disjoint-store merge CSE eliminates header reload; aliasing store keeps reload and rejects drop"
  -- 5. constant-condition `select` folding in `ifConvDiamondSite`
  for (lhs, expected) in ([(1, 77), (3, 3)] : List (Word × Word)) do
    let p5 := constCondDiamond lhs
    need p5.wellFormed s!"ifconv-const-cond({lhs}): source well formed"
    match ifConvDiamondSite p5 0 0 with
    | none => throw (IO.userError s!"ifconv-const-cond({lhs}): ifConvDiamondSite did not fire")
    | some q5Raw =>
        let selsRaw := q5Raw.funcs[0]!.blocks.toList.foldl (init := 0) fun acc b =>
          acc + b.body.toList.countP fun | .assign _ (.select ..) => true | _ => false
        need (selsRaw == 0) s!"ifconv-const-cond({lhs}): ifConvDiamondSite emits zero select statements"
        need (evalSame p5 q5Raw [[77], [0]]) s!"ifconv-const-cond({lhs}): raw Lir.eval parity"
        let (q5, ch5) := ifConvDiamondStep p5 0 0
        need ch5 s!"ifconv-const-cond({lhs}): ifConvDiamondStep succeeded"
        need q5.wellFormed s!"ifconv-const-cond({lhs}): result well formed"
        need (digest (Lir.eval q5 2000 [77] flatMem IxCCTests.Lir.Region.ctx) ==
              digest (.ok ([expected], flatMem))) s!"ifconv-const-cond({lhs}): expected result"
  IO.println "  [ok] ifConvDiamondSite folds constant-condition selects directly (true & false)"
  -- 6. different-base modular interval disjointness (constant-offset + scaled-index + negative control)
  let q6c ← expectAccepted "diff-base-const-disjoint" diffBaseConstProg
    [[heap, heap + 64], [heap + 64, heap], [heap, heap], [heap, heap + 16]]
  need (countLoads64 q6c == 1) "diff-base-const-disjoint: header reload eliminated across disjoint base store"
  need (!check diffBaseConstNoUpper diffBaseConstNoUpperDrop)
    "diff-base-const-disjoint: dropping reload without upper `2^64-24` guard is rejected"
  let q6s ← expectAccepted "diff-base-scaled-disjoint" diffBaseScaledProg
    [[heap, heap + 128, 2, 4], [heap + 128, heap, 2, 4], [heap, heap, 2, 4], [heap, heap + 32, 2, 4]]
  need (countLoads64 q6s == 1) "diff-base-scaled-disjoint: header reload eliminated across scaled disjoint store"
  IO.println "  [ok] different-base modular interval disjointness (const + scaled) accepted; missing upper guard rejected"
  -- 7. non-loop-only `markOobArmsCold` + trailing `mergeJumpOnlyAt` in `mergeJumpAt`
  let mStraight := markOobArmsCold straightLineOobFunc
  need (mStraight.blocks[1]!.cold == true) "markOobArmsCold marks non-loop OOB fallback arm cold"
  let mLoop := markOobArmsCold loopOobFunc
  need (mLoop.blocks[3]!.cold == false) "markOobArmsCold leaves loop-interior OOB fallback arm hot"
  need postLocalMergeProg.wellFormed "post-local merge source well formed"
  let q7 := mergeJumpAt postLocalMergeProg 0
  need q7.wellFormed "post-local merge result well formed"
  let jumps7 := q7.funcs[0]!.blocks.toList.countP fun b => match b.term with | .jump .. => true | _ => false
  need (jumps7 == 0) s!"mergeJumpAt coalesces post-runLocalAt jumps (got {jumps7} residual jumps)"
  need (evalSame postLocalMergeProg q7 [[0], [5], [42]]) "post-local merge Lir.eval parity"
  IO.println "  [ok] non-loop-only markOobArmsCold & trailing mergeJumpAt coalescing pass"
  -- 8. tagged lower-bound range BCE (`k < 16` under `33 ≤ (len << 1) | 1`) & post-call alias merge
  let q8a ← expectAccepted "tagged-range-bce" taggedRangeBceProg [[0, 0], [0, 15], [0, 16], [0, 20]]
  let traps8a := q8a.funcs[0]!.blocks.toList.countP fun b => match b.term with | .trap => true | _ => false
  need (traps8a == 0) s!"tagged-range-bce: both constant-index traps eliminated (got {traps8a})"
  need (!check taggedRangeBceAt16 taggedRangeBceAt16Drop)
    "tagged-range-bce: dropping k=16 trap under 33 <= 2*len+1 guard is rejected"
  need (!evalSame taggedRangeBceAt16 taggedRangeBceAt16Drop [[0, 16]])
    "tagged-range-bce: dropping k=16 trap is wrong at len=16 under Lir.eval"
  let q8b ← expectAccepted "post-call-alias-merge" postCallMergeLoopProg [[0, 1], [3, 1], [3, 2]]
  let traps8b := q8b.funcs[0]!.blocks.toList.countP fun b => match b.term with | .trap => true | _ => false
  need (traps8b == 0) s!"post-call-alias-merge: redundant post-call trap eliminated (got {traps8b})"
  IO.println "  [ok] tagged-range BCE (k<16 ok, k=16 rejected) & post-call alias-modulo merge pass"
  -- 9. tagged-transitivity BCE (`x odd ∧ x < lim ∧ lim ≤ 2*len + 1 → x >>> 1 < len`)
  let q9 ← expectAccepted "tagged-trans-bce" (taggedTransBceProg 1)
    [[1, 3, 2], [3, 5, 2], [4, 5, 2], [5, 5, 2], [7, 8, 3]]
  let traps9 := q9.funcs[0]!.blocks.toList.countP fun b => match b.term with | .trap => true | _ => false
  need (traps9 == 0) s!"tagged-trans-bce: redundant trap eliminated (got {traps9})"
  need (!check (taggedTransBceProg 1 false) (taggedTransBceDropTrap 1 false))
    "tagged-trans-bce: dropping trap without odd parity guard on x is rejected"
  need (!evalSame (taggedTransBceProg 1 false) (taggedTransBceDropTrap 1 false) [[4, 5, 2]])
    "tagged-trans-bce: dropping trap without odd parity is wrong at x=4, lim=5, len=2"
  need (!check (taggedTransBceProg 2) (taggedTransBceDropTrap 2))
    "tagged-trans-bce: dropping trap under weak `lim <= 2*len + 2` guard is rejected"
  need (!evalSame (taggedTransBceProg 2) (taggedTransBceDropTrap 2) [[7, 8, 3]])
    "tagged-trans-bce: dropping trap under `lim <= 2*len + 2` is wrong at x=7, lim=8, len=3"
  IO.println "  [ok] tagged-transitivity BCE eliminates trap; missing parity & `2*len + 2` guards rejected"
  -- 10. transitive `ovfFromFacts` (`x < lim < 2^58 ∧ step < 2^58 → addC` non-overflow)
  let q10 ← expectAccepted "trans-ovf-add" (transOvfAddProg true)
    [[0, 10, 5], [9, 10, 100], [10, 10, 5], [1, 2, 0xffffffffffffffff]]
  let ovfs10 := q10.funcs[0]!.blocks.toList.countP fun b => match b.term with | .brOvf .. => true | _ => false
  need (ovfs10 == 0) s!"trans-ovf-add: brOvf addC folded to wrapping add (got {ovfs10})"
  need (!check (transOvfAddProg false) (transOvfAddFolded false))
    "trans-ovf-add: folding brOvf addC without step < 2^58 guard is rejected"
  need (!evalSame (transOvfAddProg false) (transOvfAddFolded false) [[1, 2, 0xffffffffffffffff]])
    "trans-ovf-add: folding brOvf addC without step guard is wrong at step=2^64-1"
  IO.println "  [ok] transitive ovfFromFacts folds brOvf addC; missing step guard rejected"
  -- 11. fact-decided `.select` folding (`Sym.normFactsFuel`)
  let q11 ← expectAccepted "decided-select-fold" (decidedSelectProg true)
    [[0, 99], [32, 99], [33, 99], [100, 7]]
  let traps11 := q11.funcs[0]!.blocks.toList.countP fun b => match b.term with | .trap => true | _ => false
  need (traps11 == 0) s!"decided-select-fold: redundant trap eliminated (got {traps11})"
  need (!check (decidedSelectProg false) decidedSelectDropTrap)
    "decided-select-fold: dropping trap without `x >= 33` guard is rejected"
  need (!evalSame (decidedSelectProg false) decidedSelectDropTrap [[10, 99]])
    "decided-select-fold: dropping trap without guard is wrong at x=10, y=99"
  IO.println "  [ok] fact-decided select folds under guard; unguarded drop rejected"
  -- 12. 1-pred `hoistDiamondBceFunc` + 1-hop `hoistConstBceFunc`
  let q12a ← expectAccepted "one-pred-diamond-bce" onePredDiamondProg [[heap]]
  let hasGuard12a := q12a.funcs[0]!.blocks[0]!.term |> fun
    | .br .uge .w64 _ (.imm 4) _ _ => true | _ => false
  need hasGuard12a "one-pred-diamond-bce: b0 guards len >= 4"
  let q12b ← expectAccepted "one-hop-const-bce" oneHopConstBceProg [[heap]]
  let hasGuard12b := q12b.funcs[0]!.blocks[0]!.term |> fun
    | .br .uge .w64 _ (.imm 5) _ _ => true | _ => false
  need hasGuard12b "one-hop-const-bce: b0 guards len >= 5 across 1-hop trap relays"
  IO.println "  [ok] 1-pred hoistDiamondBceFunc & 1-hop hoistConstBceFunc accepted"
  -- 13. odd/even untag-retag roundtrip simplification (`((x>>>1)<<1)+1 → x`)
  let q13 ← expectAccepted "untag-retag-odd" (untagRetagProg true) [[0], [1], [7], [99], [0xffffffffffffffff]]
  let addrs13 := q13.funcs[0]!.blocks.toList.foldl (init := 0) fun acc b =>
    acc + b.body.toList.countP fun | .assign _ (.addr ..) => true | _ => false
  need (addrs13 == 0) s!"untag-retag-odd: roundtrip addr eliminated (got {addrs13})"
  need (!check (untagRetagProg false) (untagRetagFolded false))
    "untag-retag-odd: folding without odd parity guard is rejected"
  need (!evalSame (untagRetagProg false) (untagRetagFolded false) [[4]])
    "untag-retag-odd: folding without odd parity is wrong at x=4"
  IO.println "  [ok] odd untag-retag roundtrip collapses to x; unguarded fold rejected"
  -- 14. offset `x + 2 < hi` transitivity (`x < lim ∧ lim < 2^58 ∧ lim + 1 < hi`)
  let q14 ← expectAccepted "plus2-trans-bce" (plus2TransProg true)
    [[1, 5, 7], [3, 5, 7], [5, 5, 7], [1, 5, 6]]
  let traps14 := q14.funcs[0]!.blocks.toList.countP fun b => match b.term with | .trap => true | _ => false
  need (traps14 == 0) s!"plus2-trans-bce: redundant trap eliminated (got {traps14})"
  need (!check (plus2TransProg false) (plus2TransDropTrap false))
    "plus2-trans-bce: dropping trap under weak `lim <= hi` guard is rejected"
  need (!evalSame (plus2TransProg false) (plus2TransDropTrap false) [[4, 5, 5]])
    "plus2-trans-bce: dropping trap under `lim <= hi` is wrong at x=4, lim=5, hi=5"
  IO.println "  [ok] offset x+2 < hi transitivity eliminates trap; weak lim <= hi rejected"
  -- 15. single-guard `.br` constant-index diamond BCE (`hoistBrDiamondBceOnce`) + DSE via `mergeJumpAt`
  let q15 ← expectAccepted "br-diamond-bce" brDiamondBceProg
    [[heap, 0], [heap, 2], [heap, 5], [heap, 10]]
  let hasGuard15 := q15.funcs[0]!.blocks[0]!.term |> fun
    | .br .uge .w64 _ (.imm 5) _ _ => true | _ => false
  need hasGuard15 "br-diamond-bce: b0 guards len >= 5"
  let q15m := mergeJumpAt q15 0
  need q15m.wellFormed "br-diamond-bce: mergeJumpAt result well formed"
  need (evalSame brDiamondBceProg q15m [[heap, 0], [heap, 2], [heap, 5], [heap, 10]])
    "br-diamond-bce: mergeJumpAt Lir.eval parity"
  IO.println "  [ok] single-guard .br hoistBrDiamondBceOnce + mergeJumpAt accepted"
  -- 16. narrow-store `peelArrayLoopOnce` + `.select` `buildEdgeInv` carry
  let q16a ← expectAccepted "narrow-store-peel" narrowStorePeelProg [[heap, 0], [heap, 3], [1, 3]]
  need (q16a.funcs[0]!.blocks.size > narrowStorePeelProg.funcs[0]!.blocks.size)
    "narrow-store-peel: loop peeled without linear upper bound"
  let q16b ← expectAccepted "select-edge-carry" selectEdgeCarryProg
    [[1, 5, 0], [1, 5, 1], [6, 5, 0], [6, 5, 1]]
  let sels16b := q16b.funcs[0]!.blocks.toList.foldl (init := 0) fun acc b =>
    acc + b.body.toList.countP fun | .assign _ (.select ..) => true | _ => false
  need (sels16b == 0) s!"select-edge-carry: select unwrapped across merge (got {sels16b})"
  IO.println "  [ok] narrow-store peelArrayLoopOnce & .select buildEdgeInv carry pass"
  -- 17. renamed `.call` return VRegs in `checkAfterCall` / `checkCallsAndTerm`
  need renamedCallSrc.wellFormed "renamed-call: source well formed"
  need renamedCallTgt.wellFormed "renamed-call: target well formed"
  need (check renamedCallSrc renamedCallTgt)
    "renamed-call: validator accepts renamed call return VReg"
  need (evalSame renamedCallSrc renamedCallTgt [[0], [5], [99]])
    "renamed-call: Lir.eval parity"
  need (!check renamedCallSrc renamedCallBad)
    "renamed-call: validator rejects returning wrong VReg after renamed call"
  need (!evalSame renamedCallSrc renamedCallBad [[5]])
    "renamed-call: wrong return VReg differs under Lir.eval"
  need (!check renamedCallDupSrc renamedCallDupTgt)
    "renamed-call: validator rejects duplicate target call return VRegs (noDupVRegs)"
  IO.println "  [ok] renamed .call return VRegs accepted; wrong return & duplicate return rejected"
  -- 18. OOB-call-tolerant `TagUnswitch.unswitchFunc` (`inBoundsLoopNodes` + `peelAndBceFastLoops`)
  need oobCallLoopProg.wellFormed "oob-call-unswitch: source well formed"
  let q18 := runLoopVersion oobCallLoopProg
  need q18.wellFormed "oob-call-unswitch: result well formed"
  need (check oobCallLoopProg q18) "oob-call-unswitch: validated against source"
  let f18 := q18.funcs[0]!
  need (f18.blocks.size > oobCallLoopProg.funcs[0]!.blocks.size)
    "oob-call-unswitch: loop unswitched/peeled despite OOB panic call"
  let hasZeroCost18 := (TagUnswitch.loopHeaders f18).any fun h =>
    !(f18.blocks[h]!.cold) && TagUnswitch.loopHeaderTrapCost f18 h == 0
  need hasZeroCost18 "oob-call-unswitch: fast loop achieves hdrTrapCost = 0"
  need (evalSame oobCallLoopProg q18 [[heap], [1]])
    "oob-call-unswitch: Lir.eval parity on heap and empty array"
  IO.println "  [ok] OOB-call-tolerant TagUnswitch + peelAndBceFastLoops produces 0-cost fast loop"
  -- 19. large sole-pred `findMergeJumpSiteDriver` DSE (>64 stmts) & batched `ifConvFuncLoop`
  need largeMergeDseProg.wellFormed "large-merge-dse: source well formed"
  let q19a := mergeJumpAt largeMergeDseProg 0
  need q19a.wellFormed "large-merge-dse: result well formed"
  let st32Count (p : Program) : Nat :=
    p.funcs[0]!.blocks.toList.foldl (init := 0) fun acc b =>
      acc + b.body.toList.countP fun | .store .w32 .. => true | _ => false
  need (st32Count q19a == 1)
    s!"large-merge-dse: dead 32-bit store eliminated across >64-stmt merge (got {st32Count q19a})"
  need (evalSame largeMergeDseProg q19a [[heap, 11, 22], [heap, 0, 99]])
    "large-merge-dse: Lir.eval parity"
  need twoDiamondBatchProg.wellFormed "batched-ifconv: source well formed"
  let (q19Step, ch19Step) := ifConvDiamondStep twoDiamondBatchProg 0 2
  need ch19Step "batched-ifconv: ifConvDiamondStep succeeded (interval widening converged)"
  need q19Step.wellFormed "batched-ifconv: step result well formed"
  let q19b := ifConvLoop ifConvFuel .leaf twoDiamondBatchProg
  need q19b.wellFormed "batched-ifconv: ifConvLoop result well formed"
  let brs19b := q19b.funcs[0]!.blocks.toList.countP fun b => match b.term with | .br .. => true | _ => false
  need (brs19b == 1) s!"batched-ifconv: both loop diamonds converted to branchless select (got {brs19b} branches)"
  need (evalSame twoDiamondBatchProg q19b [[0, 0], [1, 0], [4, 0], [4, 1]])
    "batched-ifconv: Lir.eval parity"
  IO.println "  [ok] large sole-pred merge DSE (>64 stmts) & batched ifConvFuncLoop pass"
  -- 20. odd-versioned scalar loop with eliminated intermediate `brOvf` over dead-in-target base
  need oddLoopElimIntermedProg.wellFormed "odd-elim-intermed: source well formed"
  let q20 := Lir.Opt.run oddLoopElimIntermedProg
  need q20.wellFormed "odd-elim-intermed: result well formed"
  let f20 := q20.funcs[0]!
  let hotOvfs20 := f20.blocks.toList.countP fun b =>
    !b.cold && match b.term with | .brOvf .. => true | _ => false
  need (hotOvfs20 == 0) s!"odd-elim-intermed: hot loop brOvf eliminated (got {hotOvfs20})"
  let hotLoopTnz20 := f20.blocks.toList.zipIdx.countP fun (b, i) =>
    i > 0 && !b.cold && match b.term with | .br .tnz .w64 _ (.imm 1) _ _ => true | _ => false
  need (hotLoopTnz20 ≤ 1) s!"odd-elim-intermed: hot loop tag checks eliminated (got {hotLoopTnz20})"
  need (evalSame oddLoopElimIntermedProg q20 [[1], [3], [5], [11], [21]])
    "odd-elim-intermed: Lir.eval parity"
  IO.println "  [ok] odd-versioned scalar loop eliminates hot brOvf & tag checks across dead base"

/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#eval`). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Lir.Opt.Accept"
  r.checkIO "Accept.run" run
  r.finish

end IxCCTests.Lir.Opt.Accept
