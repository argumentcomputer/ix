import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.NatCells.RawResultGate

/-! # Raw 64-bit results delivered tagged in an admitted cells compile

`Rt.NatCells.instrRaw` binds a call's raw 64-bit result to a tagged register by `checked64`, and
`termRaw` returns a tail call's raw 64-bit result from a function whose result is tagged the
same way; both stop on a word from `2^63` on. On an admitted compile:
* `CellsAdmission.rawResult`: the tagged destination of such a call is certified below `2^63`
  (`NatCells.rawResultRefusal`), whatever the callee, a runtime wrapper included;
* `CellsAdmission.tcallRawResult`: a source callee of such a tail call has a result certified
  below `2^63` (the cells layout keeps a raw 64-bit result only below `2^63` or word-defined, and
  the word-boxing check refuses a word result returned tagged). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Array (ListLayout)

/-- **A raw 64-bit call result bound tagged is certified below `2^63`.** -/
theorem CellsAdmission.rawResult {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ (f x g : Nat) (as : List Fir.Arg) (fd : Cfg.Fun) (b : Cfg.Block),
      (consumed P pairs).fun? f = some fd → b ∈ fd.blocks →
      Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body →
      (cellsTablesOf F P pairs slow).retWidth g = some .w64 →
      (cellsTablesOf F P pairs slow).varWidth f x = none →
      (((cellsL F P).cert.fn f).var x).le (.natLt (2 ^ 63)) = true := by
  intro f x g as fd b hP hb hi hg hx
  rw [cellsL_cert]
  exact NatCells.lowerFunctions_rawResult adm.lowering f x g as fd b hP hb hi hg hx

/-- **A source callee's raw 64-bit result returned tagged by a tail call is certified below
`2^63`.** -/
theorem CellsAdmission.tcallRawResult {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ (f : Nat) (sfd : Fir.Fun) (fd : Cfg.Fun) (b : Cfg.Block) (g : Nat) (as : List Fir.Arg),
      f < P.base.size → F.fun? f = some sfd → (consumed P pairs).fun? f = some fd →
      b ∈ fd.blocks → b.term = .tcall g as → g < (layoutOf P).sourceCount →
      (cellsTablesOf F P pairs slow).retWidth f = none →
      (cellsTablesOf F P pairs slow).retWidth g = some .w64 →
      ((cellsL F P).cert.fn g).ret.le (.natLt (2 ^ 63)) = true := by
  intro f sfd fd b g as hf hF hP hb ht hgs hrf hrg
  have hbox := (NatCells.lowerFunctions_spec adm.lowering).2.1
  have hterm := (NatCells.wordBoxingRefusal_sound hbox f hf fd sfd hP hF b hb).2
  rw [ht] at hterm
  simp only [NatCells.BoxTermOk] at hterm
  have hW : (cellsW F P).ret g = false := hterm.2.2 hrf
  have hL : (cellsL F P).retWidth g = some .w64 := by
    rw [cellsTablesOf_eq] at hrg
    simpa only [NatCells.cellTables, ArrayNative.rawTables, hgs, ↓reduceIte] using hrg
  simp only [cellsL] at hL
  have hk := cellsLayout_retWidth hL
  rw [hW] at hk
  simp only [NatCells.keepsRaw, Bool.and_eq_true, Bool.or_eq_true, Bool.or_false] at hk
  rw [cellsL_cert]
  rcases hk.2 with h | h
  · simp at h
  · exact h

end IxCC.Cfg.Rc.Proof.Array.Cells
