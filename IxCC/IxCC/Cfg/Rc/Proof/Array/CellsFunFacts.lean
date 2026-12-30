import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.NatCells.WordLits
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate

/-! # Per-function facts of a cells compile (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`CellsFunFacts` collects what the step lemmas of the cells route read about one function of the
consumed program `consumed P pairs` under the tables `cellsTablesOf F P pairs slow` and the layout
`cellsL F P`:

* `defs`: the registers bound by instructions are distinct (`Cfg.WellFormed`'s `checkFun`, whose
  `blockDefs` also include the block parameters);
* `supply`: the frame bound `funcFirst` is below the register supply of the consumed function;
* `immT`: the tables' immediate registers are `immVarsOf` of the function (`NatCells.cellTables`);
* `funOk`: the word-defined registers pass `checkFun` (`WordLits.FunOk`);
* `paramWidths`, `retWidth`: the tables' widths of a source function are the layout's, the
  parameters read off the source function;
* `keepsVar`, `keepsRet`: every register and result the layout keeps raw passes `keepsRaw` at its
  certified shape (`NatCells.cellsLayout`);
* `boxOk`, `boxTerm`: no word-defined register reaches a tagged position of an instruction
  (`BoxInstrOk`) or of a terminator (`BoxTermOk`; `wordBoxingRefusal_sound`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec

/-- **The per-function facts of a cells compile** that the step lemmas read. -/
structure CellsFunFacts (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) : Prop where
  defs : ∀ f fd, f < P.base.size → (consumed P pairs).fun? f = some fd →
    (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup
  supply : ∀ f sfd fd, F.fun? f = some sfd → (consumed P pairs).fun? f = some fd →
    funcFirst bodies f sfd ≤ Rt.Proof.supOf fd
  immT : ∀ f fd, (consumed P pairs).fun? f = some fd → ∀ y,
    (cellsTablesOf F P pairs slow).immVar f y =
      (Rt.NatCells.immVarsOf ((cellsTablesOf F P pairs slow).varWidth f) fd
        (cellsTablesOf F P pairs slow).wrapSizeId).contains y
  funOk : ∀ f fd, f < P.base.size → (consumed P pairs).fun? f = some fd →
    NatCells.WordLits.FunOk (consumed P pairs) (layoutOf P) (cellsArrL F) (cellsW F P) f fd
  paramWidths : ∀ g sfd, F.fun? g = some sfd →
    (cellsTablesOf F P pairs slow).paramWidths g 0 =
      (sfd.params.map Prod.fst).map ((cellsL F P).varWidth g)
  retWidth : ∀ g, g < P.base.size →
    (cellsTablesOf F P pairs slow).retWidth g = (cellsL F P).retWidth g
  keepsVar : ∀ f x w, (cellsL F P).varWidth f x = some w →
    NatCells.keepsRaw w (((cellsArrL F).cert.fn f).var x) ((cellsW F P).mem f x) = true
  keepsRet : ∀ f w, (cellsL F P).retWidth f = some w →
    NatCells.keepsRaw w ((cellsArrL F).cert.fn f).ret ((cellsW F P).ret f) = true
  boxOk : ∀ f fd sfd, f < P.base.size → (consumed P pairs).fun? f = some fd →
    F.fun? f = some sfd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body,
      NatCells.BoxInstrOk (cellsTablesOf F P pairs slow).toRawTables (cellsL F P)
        (NatCells.regShapes (cellsL F P) f sfd) (cellsW F P) f i
  boxTerm : ∀ f fd sfd, f < P.base.size → (consumed P pairs).fun? f = some fd →
    F.fun? f = some sfd → ∀ b ∈ fd.blocks,
      NatCells.BoxTermOk (cellsTablesOf F P pairs slow).toRawTables (cellsW F P) f fd b.term

end IxCC.Cfg.Rc.Proof.Array.Cells
