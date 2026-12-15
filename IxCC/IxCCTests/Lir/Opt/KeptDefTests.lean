import IxCC.Lir.Opt.Driver
import IxCCTests.Lir.Props
import IxCCTests.Lir.Region
import IxCC.Rt.Rc.Array.Ops

/-!
# Register-definition facts for registers the target keeps (`PFact.defOf?`)

The aes MixColumns shape after if-conversion and GVN: a loop body computes
`xtime b = sel(b & 128 ≠ 0, (b << 1) ^ 27, b << 1)` through `v73 = b << 1`, `v74 = b & 128`
and stores it; after a join the source recomputes it from `v73`/`v74`, and the target reuses the
first result `v27`. The target defines `v73` and `v74` under their own names, so plan inference
gives them no `srcEq`; their definitions cross the edges as register-definition facts, and the
validator's equivalence test expands them.

- accepted: the target that reuses `v27`;
- rejected: the same target against a source whose second computation differs (`^ 29`);
- rejected: the inferred plan with every definition fact of `v73` falsified (`b << 2`), which
  the edge out of the defining block cannot establish.

The runtime byte copy loop unrolled by 4 (`rt_arr_copy_u8`): GVN folds each lane's index into the
address of a register kept from an earlier block (`[v0 + v6 + 32]`, `v6 = v1 + v5`), so the
load and store safety checks expand definitions too. The same plan with every definition fact
shifted by one is rejected.
-/

namespace IxCCTests.Lir.Opt.KeptDefTests

open IxCC IxCC.Lir IxCC.Lir.Opt
open IxCCTests.Lir.Props (digest)

private def mkFunc (params : List VReg) (results : Nat) (blocks : Array Block) : Func :=
  { name := "f", params, results, blocks }

private def mkProg (f : Func) : Program := { funcs := #[f], main := 0 }

private def need (cond : Bool) (label : String) : IO Unit := do
  unless cond do throw (IO.userError s!"Lir.Opt kept-definition test failed: {label}")

private def byteAt (i : VReg) : Addr := { base := some (.v 0), index := some (i, .one), disp := 0 }

/-- The body block shared by source and target: load `b = p[i]`, store `xtime b` to `p[i]`. -/
private def xtimeBlock : Block :=
  { body := #[
      .assign 14 (.load .w8 .zero (byteAt 2)),
      .assign 73 (.bin .shl .w8 (.v 14) (.imm 1)),
      .assign 74 (.bin .and .w8 (.v 14) (.imm 128)),
      .assign 25 (.bin .xor .w8 (.v 73) (.imm 27)),
      .assign 27 (.select .ne .w64 (.v 74) (.imm 0) (.v 25) (.v 73)),
      .store .w8 (byteAt 2) (.v 27)]
    term := .jump ⟨3, []⟩ }

/-- `for i < n: p[i] := xtime p[i]; p[i] := xtime' p[i]_old ^ p[i]_old`, where `xtime'` uses the
constant `k` (`27` is `xtime`). -/
private def srcLoop (k : Word) : Func := mkFunc [0, 1] 1 #[
  { term := .jump ⟨1, [.imm 0]⟩ },
  { params := [2], term := .br .ult .w64 (.v 2) (.v 1) ⟨2, []⟩ ⟨5, []⟩ },
  xtimeBlock,
  { body := #[
      .assign 66 (.bin .xor .w8 (.v 73) (.imm k)),
      .assign 67 (.select .ne .w64 (.v 74) (.imm 0) (.v 66) (.v 73))]
    term := .jump ⟨4, [.v 67]⟩ },
  { params := [179]
    body := #[
      .assign 197 (.bin .xor .w8 (.v 179) (.v 14)),
      .store .w8 (byteAt 2) (.v 197),
      .assign 3 (.bin .add .w64 (.v 2) (.imm 1))]
    term := .jump ⟨1, [.v 3]⟩ },
  { term := .ret [.imm 0] }]

/-- The target reuses `v27` for the second computation. -/
private def tgtLoop : Func := mkFunc [0, 1] 1 #[
  { term := .jump ⟨1, [.imm 0]⟩ },
  { params := [2], term := .br .ult .w64 (.v 2) (.v 1) ⟨2, []⟩ ⟨5, []⟩ },
  xtimeBlock,
  { term := .jump ⟨4, []⟩ },
  { body := #[
      .assign 197 (.bin .xor .w8 (.v 27) (.v 14)),
      .store .w8 (byteAt 2) (.v 197),
      .assign 3 (.bin .add .w64 (.v 2) (.imm 1))]
    term := .jump ⟨1, [.v 3]⟩ },
  { term := .ret [.imm 0] }]

private def defFactCount (plan : FuncPlan) : Nat :=
  plan.blocks.toList.foldl (init := 0) fun n bp? =>
    match bp? with
    | some bp => n + (bp.entryInv.facts.filter PFact.isDef).length
    | none => n

/-- Replace the right-hand side of every definition fact of `x` by `e`. -/
private def forgeDef (x : VReg) (e : SymExpr) (plan : FuncPlan) : FuncPlan :=
  let fix (f : PFact) : PFact := if (f.defOf? x).isSome then { f with rhs := e } else f
  { plan with
    blocks := plan.blocks.map fun bp? => bp?.map fun bp =>
      { bp with entryInv := { bp.entryInv with facts := bp.entryInv.facts.map fix } } }

/-- Shift the right-hand side of every definition fact by one. -/
private def forgeAllDefs (plan : FuncPlan) : FuncPlan :=
  let fix (f : PFact) : PFact :=
    if f.isDef then { f with rhs := .bin .add .w64 f.rhs (.imm 1) } else f
  { plan with
    blocks := plan.blocks.map fun bp? => bp?.map fun bp =>
      { bp with entryInv := { bp.entryInv with facts := bp.entryInv.facts.map fix } } }

private def evalSame (p q : Program) (argss : List (List Word)) : Bool :=
  argss.all fun args =>
    let mem := IxCCTests.Lir.Region.initial 0
    digest (Lir.eval p 2000 args mem IxCCTests.Lir.Region.ctx) ==
      digest (Lir.eval q 2000 args mem IxCCTests.Lir.Region.ctx)

def run : IO Unit := do
  let F := srcLoop 27
  let G := tgtLoop
  need (mkProg F).wellFormed "source well formed"
  need (mkProg G).wellFormed "target well formed"
  let plan := inferFuncPlan F G
  need (defFactCount plan > 0) "plan inference states definition facts for v73/v74/v27"
  need (checkFuncWithPlan F G plan) "the validator accepts the target that reuses v27"
  need (check (mkProg F) (mkProg G)) "Lir.Opt.check accepts the target that reuses v27"
  let heap := IxCCTests.Lir.Region.heap
  need (evalSame (mkProg F) (mkProg G) [[heap, 0], [heap, 3], [heap, 16]]) "Lir.eval parity"
  need (!check (mkProg (srcLoop 29)) (mkProg G)) "a differing second computation is rejected"
  let forged := forgeDef 73 (.bin .shl .w8 (.reg 14) (.imm 2)) plan
  need (forged != plan) "the forged plan differs"
  need (!checkFuncWithPlan F G forged) "a false definition fact is rejected at its edge"
  let copyProg := mkProg (Rt.Rc.Array.Ops.copy (.packed .w8))
  let some unrolled := unrollLoopSite copyProg 0 1 4
    | throw (IO.userError "Lir.Opt kept-definition test failed: the byte copy loop unrolls")
  let opt := runLocal unrolled
  need (opt != unrolled) "the unrolled byte copy is optimised (validator accepted it)"
  need opt.wellFormed "the optimised byte copy is well formed"
  need (evalSame unrolled opt
    [[heap, 0, heap + 256, 0, 37], [heap, 3, heap + 512, 5, 20], [heap, 0, heap + 256, 0, 0]])
    "byte copy Lir.eval parity"
  let U := unrolled.funcs[0]!
  let V := opt.funcs[0]!
  let copyPlan := inferFuncPlan U V
  need (checkFuncWithPlan U V copyPlan) "the byte copy plan is accepted"
  need (defFactCount copyPlan > 0) "the byte copy plan states definition facts"
  need (!checkFuncWithPlan U V (forgeAllDefs copyPlan)) "shifted definition facts are rejected"

end IxCCTests.Lir.Opt.KeptDefTests
