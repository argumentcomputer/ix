import IxCC.Lir.Opt.Driver
import IxCCTests.Lir.Props
import IxCCTests.Lir.Region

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

end IxCCTests.Lir.Opt.Accept

/-! Run at elaboration: a failing check fails this module. -/
#eval IxCCTests.Lir.Opt.Accept.run
