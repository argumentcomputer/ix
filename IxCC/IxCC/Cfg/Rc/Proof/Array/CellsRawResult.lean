import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.NatCells.RawResultGate
import IxCC.Cfg.Rc.Proof.Array.CellsTableFacts
import IxCC.Cfg.Rc.Proof.NatCells.PackedLits
import IxCC.Cfg.Rc.Proof.NatCells.PackedToList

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

section Admission
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func}

/-- **`getFit`**: a raw 64-bit call result bound tagged is certified below `2^63`. -/
theorem CellsAdmission.getFit
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ (f x g : Nat) (as : List Fir.Arg) (fd : Cfg.Fun) (b : Cfg.Block),
      (consumed P pairs).fun? f = some fd → b ∈ fd.blocks →
      Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body →
      (cellsTablesOf F P pairs slow).retWidth g = some .w64 →
      (cellsTablesOf F P pairs slow).varWidth f x = none →
      (((cellsL F P).cert.fn f).var x).le (.natLt (2 ^ 63)) = true :=
  adm.rawResult

/-- **The function map of an admitted compile is a trie `insert` builds.** -/
theorem CellsAdmission.funsInv
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    Src.NatMap.Inv F.funs :=
  funs_inv_of_invB (NatCells.lowerFunctions_mapInv adm.lowering).1

/-- **The register widths of `cellsArrL F` are tries `insert` builds** on an admitted compile. -/
theorem CellsAdmission.varsInvNested
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    Src.NatMap.invNestedB (cellsArrL F).vars = true :=
  (NatCells.lowerFunctions_mapInv adm.lowering).2

/-- **The raw registers of `cellsL F P` are raw registers of `cellsArrL F`** on an admitted
compile. -/
theorem CellsAdmission.varWidth_sub
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) {f x : Nat}
    {w : Src.Width} (h : (cellsL F P).varWidth f x = some w) :
    (cellsArrL F).varWidth f x = some w :=
  cellsL_varWidth_sub (NatCells.lowerFunctions_mapInv adm.lowering).2 h

/-- **No register at or above `funcFirst` is raw** on an admitted compile. -/
theorem CellsAdmission.dummyTagged
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ (f : Nat) (sfd : Fir.Fun) (d : Nat), F.fun? f = some sfd →
      funcFirst bodies f sfd ≤ d → (cellsL F P).varWidth f d = none :=
  cells_dummyTagged (NatCells.lowerFunctions_mapInv adm.lowering).2
    (NatCells.lowerFunctions_layoutKeys adm.lowering)

/-- **`RegBoundOk`** on an admitted compile. -/
theorem CellsAdmission.regBoundOk
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (f : Fir.FunId) (y : Fir.Var) : RegBoundOk F f y :=
  cells_regBoundOk (NatCells.lowerFunctions_regBound adm.lowering) f y

/-- **The slow-entry sites of an admitted compile**, outside the library. -/
theorem CellsAdmission.entrySites
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) (f : Fir.FunId)
    (fd : Cfg.Fun) (hP : (consumed P pairs).fun? f = some fd)
    (hlib : (cellsTablesOf F P pairs slow).slow.library f = false) :
    let R := cellsTablesOf F P pairs slow
    (∀ b ∈ fd.blocks, ∀ x op as, Cfg.Instr.bind x (.fir (.prim op as)) ∈ b.body →
      Rt.NatCells.isNatPrim op = true →
      (∀ a a', as = [a, a'] → (Rt.Lower.compareOf op).isSome = true →
        R.rawCompare f a a' = false) →
      R.rawNat64 f x op as = false → Rt.NatCells.litFold op as = none →
      (R.slow.entry op).isSome = true) ∧
    (∀ b ∈ fd.blocks, ∀ x y c i, Cfg.Instr.bind x (.proj y c i) ∈ b.body →
      R.base.known.natSucc = some c → R.varWidth f y = none → R.immVar f y = false →
      (R.slow.entry .natPred).isSome = true) ∧
    (∀ b ∈ fd.blocks, ∀ init c a a',
      Rt.Lower.fusable R.base (Rt.Lower.useCounts fd) b = some (init, c, a, a') →
      Rt.NatCells.fusedTested f R c a a' = true →
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome = true) :=
  NatCells.lowerFunctions_entrySites adm.lowering f fd hP hlib

/-- **Every array-operation instruction of an admitted compile passes `WordDefs.packedStoreOk`**
at the layout and word-defined registers the lowering checks them with. -/
theorem CellsAdmission.packedStores
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ f fd, P.base.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body,
      NatCells.PackedLits.StoreInstr F (cellsArrL F) (cellsW F P) f i :=
  NatCells.PackedLits.packedStores_cfg adm.scopedProgram
    (NatCells.lowerFunctions_packedStores adm.lowering)

/-- **An `ofList` into a packed 64-bit array reads a list certified below `2^63`** on an admitted
compile. -/
theorem CellsAdmission.packedOfList
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ f fd, P.base.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ (x : Nat) (a0 : Fir.Arg),
      Cfg.Instr.bind x (.fir (.prim (.arr .ofList) [a0])) ∈ b.body → ∀ d e,
      Fir.Shape.argShape ((cellsL F P).cert.fn f) a0 = .data d →
      Fir.Shape.listDataElem? F (cellsL F P).cert d = some e →
      (cellsL F P).arrKind f x = .packed .w64 →
      e.le (.natLt (2 ^ 63)) = true := by
  intro f fd hf b hb x a0 hi d e hs he hk
  have h := adm.packedStores f fd hf b hb _ hi x .ofList [a0] rfl
  simp only [Raw.ArrLayout.arrKind, cellsL_cert] at hs he hk
  simp only [WordDefs.packedStoreOk, Raw.ArrLayout.arrKind, hk, hs, he] at h
  simpa using h

/-- **A `toList` of a packed 64-bit array lists elements certified below `2^63`** on an admitted
compile, at the layout the lowering uses. -/
theorem CellsAdmission.packedToList
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ f fd, P.base.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body,
      NatCells.PackedToList.ToListInstr (cellsL F P) f i := by
  intro f fd hf b hb i hi
  have h := NatCells.PackedToList.packedToList_cfg adm.scopedProgram
    (NatCells.lowerFunctions_packedToList adm.lowering) f fd hf b hb i hi
  simpa only [NatCells.PackedToList.ToListInstr, Raw.ArrLayout.argArrKind, cellsL_cert] using h

end Admission

end IxCC.Cfg.Rc.Proof.Array.Cells
