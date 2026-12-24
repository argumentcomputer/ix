import IxCC.Cfg.Rc.Proof.Array.CellsPhysical
import IxCC.Cfg.Rc.Proof.Array.CellsProgramOkOf
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult
import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsAllocResult
import IxCC.Cfg.Rc.Proof.Array.CellsProjResult
import IxCC.Cfg.Rc.Proof.Array.CellsWordResult
import IxCC.Cfg.Rc.Proof.Array.CellsPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsArrPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcResetResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcReuseResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcSlot
import IxCC.Cfg.Rc.Proof.Array.CellsRcUniqResult
import IxCC.Cfg.Rc.Proof.Array.CellsCallResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlJumpResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCaseResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlTailResult
import IxCC.Cfg.Rc.Proof.Array.CellsEntryResult

/-! # Whole-code simulation of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Bundles all row result theorems into `CellsRowResults` and closes `checked_physical_cells`:
* `cells_entry_result`: `EntryActivationSpec` with `consumeFunction_blockAt` and
  `CellsAdmission.varsInvNested` discharged;
* `cellsRowResults`: every row of `CellsRowResults` from `CellsFunFacts`;
* `checked_physical_cells_of_entries`: whole-code simulation at every clock for any admitted
  cells compile whose library entries satisfy `EntriesCover`;
* `checked_physical_cells_of_none`: whole-code simulation at every clock when no library entry
  is installed (`∀ op, slow.entry op = none`), via `cellsEntriesCover_of_none`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Proof (ownTables)
open IxCC.Rt.Rc.Array (ListLayout)

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program}

/-- **The entry activation of a user function** (`EntryActivationSpec`) on any admitted cells
compile. -/
theorem cells_entry_result (hptr : CellsPtrEqOk F P pairs borrows slow lp) :
    EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp :=
  fun adm => cells_entry_activation consumeFunction_blockAt adm.varsInvNested hptr adm

/-- **All rows of the cells induction** (`CellsRowResults`), bundled from `CellsFunFacts`. -/
theorem cellsRowResults (facts : CellsFunFacts F bodies P pairs slow)
    (hptr : CellsPtrEqOk F P pairs borrows slow lp) :
    CellsRowResults F bodies P borrows uniqs ll slow main pairs functions lp where
  arg _ := cells_arg_result facts
  alloc _ := cells_alloc_result facts
  proj _ := cells_proj_result facts
  word _ := cells_word_result facts
  prim _ := cells_prim_result facts
  arrPrim _ := cells_arrPrim_result facts
  inc _ x n adm := cells_inc_result facts adm.dummyTagged x n adm
  dec _ x adm := cells_dec_result facts adm.dummyTagged x adm
  reset _ := cells_reset_result facts
  reuse _ := cells_reuse_result facts
  dropSlot _ s adm := cells_dropSlot_result adm.dummyTagged s adm
  ensureUnique _ := cells_ensureUnique_result facts
  call _ := cells_call_result (cells_entry_result hptr) facts hptr
  jump _ := cells_jump_result facts
  case _ := cells_case_result facts
  ret _ := cells_ret_result facts
  tail _ := cells_tail_result facts (cells_entry_result hptr) hptr
  trap _ := cells_trap_result
  entry := cells_entry_result hptr

/-- **Whole-code simulation of an admitted cells compile** at every clock, given contracts
(`EntriesCover`) for its library entries. -/
theorem checked_physical_cells_of_entries
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat)
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs))) :
    ∀ clock, CellsPhysicalAtClock F P pairs slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) clock borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns :=
  checked_physical_cells (cellsRowResults adm.funFacts (adm.ptrEqOk rs entry)) adm
    (adm.programOk rs entry entries)

/-- **Whole-code simulation of an admitted cells compile with no library entries** at every
clock, discharging `EntriesCover` by `cellsEntriesCover_of_none`. -/
theorem checked_physical_cells_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat)
    (hnone : ∀ op, slow.entry op = none) :
    ∀ clock, CellsPhysicalAtClock F P pairs slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) clock borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns :=
  checked_physical_cells_of_entries adm rs entry (cellsEntriesCover_of_none hnone)

end

end IxCC.Cfg.Rc.Proof.Array.Cells
