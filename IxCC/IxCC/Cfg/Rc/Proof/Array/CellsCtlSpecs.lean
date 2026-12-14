import IxCC.Cfg.Rc.Proof.Array.CellsActivation

/-! # Control steps of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The terminator steps of the whole-code induction of the cell lowering, stated in the style of
`CallResultSpec`: each quantifies a cells compile (`CellsAdmission`, `CellsProgramOk`), where
needed the induction hypothesis (every activation's code at a smaller clock, or a smaller code at
the same clock), and concludes `CellsPhysicalCode` of the terminator at `clock`.

* `JumpResultSpec`: `.jmp j args` (the analogue of `arr_jump_result`), from the body of the join
  point `j` in the joins after it;
* `CaseResultSpec`: `.case x alts dflt` (the analogue of `arr_case_result`), from every smaller
  code;
* `RetResultSpec`: `.ret arg` (the analogue of `arr_physical_return`);
* `TailResultSpec`: `.tcall f args` (the analogue of `arr_tail_result`), from every activation at
  a smaller clock;
* `TrapResultSpec`: `.trap` (the analogue of `arr_physical_trap`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array

/-- **The jump step of the cells induction**: with every activation's code at clocks below
`clock` and, for the uncharged join point `j` found in `sourceJoins`, every owned body erasing to
its body at `clock` over the joins after it, the code `.jmp j args` has its `CellsResultAt` at
`clock`. -/
def JumpResultSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  (∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
    (Own.Plain.ownSigs F bodies borrows uniqs true).duns) →
  ∀ (sourceJoins : List Fir.JEntry) (j : Fir.JoinId) (args : List Fir.Arg),
    (∀ entry rest, Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
        CellsPhysicalCode F P pairs slow lp clock (entry.after rest) body borrows bodies uniqs
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns) →
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.jmp j args) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns

/-- **The case step of the cells induction**: with every code smaller than `.case x alts dflt`
at `clock`, the case has its `CellsResultAt` at `clock`. -/
def CaseResultSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  ∀ (sourceJoins : List Fir.JEntry) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (dflt : Option Own.Plain.Code),
    (∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      CellsPhysicalCode F P pairs slow lp clock sourceJoins body borrows bodies uniqs
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns) →
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.case x alts dflt) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns

/-- **The return step of the cells induction**: the code `.ret arg` has its `CellsResultAt` at
every clock. -/
def RetResultSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  ∀ (sourceJoins : List Fir.JEntry) (arg : Fir.Arg),
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.ret arg) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns

/-- **The tail-call step of the cells induction**: with every activation's code at clocks below
`clock` (the callee's run), the code `.tcall f args` has its `CellsResultAt` at `clock`. -/
def TailResultSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  (∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
    (Own.Plain.ownSigs F bodies borrows uniqs true).duns) →
  ∀ (sourceJoins : List Fir.JEntry) (f : Fir.FunId) (args : List Fir.Arg),
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (.tcall f args) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns

/-- **The trap step of the cells induction**: the code `.trap` has its `CellsResultAt` at every
clock. -/
def TrapResultSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  ∀ (sourceJoins : List Fir.JEntry),
    CellsPhysicalCode F P pairs slow lp clock sourceJoins .trap borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns

end IxCC.Cfg.Rc.Proof.Array.Cells
