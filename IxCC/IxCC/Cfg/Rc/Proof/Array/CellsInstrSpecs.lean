import IxCC.Cfg.Rc.Proof.Array.CellsActivation

/-! # The instruction steps of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

One statement per instruction form of `Own.Plain.Code` other than the call, in the style of
`CallResultSpec`: in a program `lp` of a cells compile (`CellsAdmission`, `CellsProgramOk`), with
the code `k` after the instruction at `clock`, the code `instr; k` has its `CellsResultAt` at
`clock`. None of these instructions enters a user function, so none takes the induction
hypothesis below `clock`.

* bindings: `ArgResultSpec` (`x := a`), `AllocResultSpec` (`x := ctor args`, field-less or not),
  `ProjResultSpec` (`x := proj y key i`), `WordResultSpec` (`x := word w op args`),
  `PrimResultSpec` (a natural primitive: neither a word nor an array operation),
  `ArrPrimResultSpec` (`x := arr op args`);
* reference counting: `IncResultSpec`, `DecResultSpec`, `DropSlotResultSpec` (the release of a
  reuse slot), `EnsureUniqueResultSpec`, `ResetResultSpec`, `ReuseResultSpec`, bundled in
  `RcResultSpec`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Array

/-- The shape every statement of this file has: in a program `lp` of a cells compile, `step k`
has its `CellsResultAt` at `clock` whenever `k` has. -/
def InstrStepSpec (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat)
    (step : Own.Plain.Code → Own.Plain.Code) : Prop :=
  CellsAdmission F bodies P borrows uniqs ll slow main pairs functions →
  CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)) →
  ∀ (sourceJoins : List Fir.JEntry) (k : Own.Plain.Code),
    CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns →
    CellsPhysicalCode F P pairs slow lp clock sourceJoins (step k) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns

section
variable (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
  (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
  (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
  (functions : List Lir.Func) (lp : Lir.Program) (clock : Nat)

/-! ## Bindings -/

/-- **`x := a; k`** (the analogue of `arr_argument_result`). -/
def ArgResultSpec : Prop :=
  ∀ (x : Fir.Var) (arg : Fir.Arg),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.arg arg))

/-- **`x := ctor args; k`**, field-less or not (the analogue of `arr_fieldless_result` and
`arr_allocation_result`). -/
def AllocResultSpec : Prop :=
  ∀ (x : Fir.Var) (ctor : Fir.CtorInfo) (args : List Fir.Arg),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.ctor ctor args))

/-- **`x := proj y key i; k`** (the analogue of `arr_projection_result`). -/
def ProjResultSpec : Prop :=
  ∀ (x y : Fir.Var) (key : Key.CtorKey) (i : Nat),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.proj y key i))

/-- **`x := word w op args; k`**, a fixed-width word primitive. -/
def WordResultSpec : Prop :=
  ∀ (x : Fir.Var) (w : Src.Width) (op : Src.WordOp) (args : List Fir.Arg),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.prim (.word w op) args))

/-- **`x := op args; k`** for a natural primitive `op`: neither a word nor an array operation
(the analogue of `arr_scalar_prim_result` at those operations). -/
def PrimResultSpec : Prop :=
  ∀ (x : Fir.Var) (op : Lam.Prim) (args : List Fir.Arg),
    (∀ w wop, op ≠ .word w wop) → (∀ aop, op ≠ .arr aop) →
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.prim op args))

/-- **`x := arr op args; k`**, an array primitive (the analogue of `arr_prim_result`). -/
def ArrPrimResultSpec : Prop :=
  ∀ (x : Fir.Var) (op : Src.ArrOp) (args : List Fir.Arg),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.bind x (.prim (.arr op) args))

/-! ## Reference counting -/

/-- **`inc x n; k`** (the analogue of `arr_physical_inc`). -/
def IncResultSpec : Prop :=
  ∀ (x : Fir.Var) (n : Nat),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.act (.inc x n))

/-- **`dec x; k`** (the analogue of `arr_physical_dec`). -/
def DecResultSpec : Prop :=
  ∀ (x : Fir.Var),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.act (.dec x))

/-- **`dropSlot s; k`**, the release of an unused reuse slot (the analogue of
`arr_physical_dropSlot`). -/
def DropSlotResultSpec : Prop :=
  ∀ (slot : Nat),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.dropSlot slot)

/-- **`dst := ensureUnique src; k`** (the analogue of `arr_ensureUnique_result`). -/
def EnsureUniqueResultSpec : Prop :=
  ∀ (dst src : Fir.Var),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.ensureUnique dst src)

/-- **`reset s x ctor fields uniq; k`** (the analogue of `arr_physical_reset`). -/
def ResetResultSpec : Prop :=
  ∀ (slot : Nat) (x : Fir.Var) (ctor : Fir.CtorInfo) (fields : List (Option Fir.Var))
    (uniq : Bool),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.reset slot x ctor fields uniq)

/-- **`x := reuse s ctor args uniq; k`** (the analogue of `arr_physical_reuse`). -/
def ReuseResultSpec : Prop :=
  ∀ (x : Fir.Var) (slot : Nat) (ctor : Fir.CtorInfo) (args : List Fir.Arg) (uniq : Bool),
    InstrStepSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
      (.reuse x slot ctor args uniq)

/-- The reference-counting instructions' statements together. -/
structure RcResultSpec : Prop where
  inc : IncResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  dec : DecResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  dropSlot : DropSlotResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  ensureUnique :
    EnsureUniqueResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  reset : ResetResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock
  reuse : ReuseResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock

end

end IxCC.Cfg.Rc.Proof.Array.Cells
