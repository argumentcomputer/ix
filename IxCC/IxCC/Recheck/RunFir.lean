import IxCC.Recheck.Run

/-!
# The recheck path up to Fir

`Recheck.runFir`: the front half of `Recheck.runLir` up to and including
`Fir.lower`, and nothing after it. Fir is where a back end that is not the
native one branches off (the lowering to Formal Aiur, package `IxCCAiur`): it
is the last level whose semantics is over values, before ownership and
reference counting (`Own`), the control-flow graph (`Cfg`) and the runtime
(`Rt`).

It runs the same steps as `runLir` in the same order (`front`, `Lam.erase`,
`anfOf`, `Fir.lower`), so a program `runLir` accepts has the same levels here
(`Recheck.runLir_runFir`). It leaves out what only the native back end needs:
`Own.immortal`, `Cfg.lower`, the roots' parameter check (`checkParams`, the
entry wrapper's `maxParams`), the switch check and `Rt.lower`.
-/

set_option autoImplicit false

namespace IxCC.Recheck

/-- What the recheck path makes up to Fir: every level from the checked
source to the Fir program. -/
structure FrontFir where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program

/-- The inputs the theorems about a front half made up to Fir under
configuration `cfg` and certificate `c` cover (`Recheck.CoveredAt` at
`cfg.maxBackWork`, matching the middle-end work cap `runFir` passes to
`anfOf`). -/
def FrontFir.CoveredAt (f : FrontFir) (cfg : Config) (c : Cert) : Nat × List Nat → Prop :=
  Recheck.CoveredAt c.mid f.src f.lam f.anf cfg.maxBackWork

/-- The inputs the theorems about a front half made up to Fir under
certificate `c` cover (`Recheck.Covered`, at the default `Anf.maxBackWork`
budget, as `Front.Covered`). -/
def FrontFir.Covered (f : FrontFir) (c : Cert) : Nat × List Nat → Prop :=
  Recheck.Covered c.mid f.src f.lam f.anf

/-- When `cfg.maxBackWork = Anf.maxBackWork` (in particular for default
`Config`), `FrontFir.Covered` implies `FrontFir.CoveredAt`. -/
theorem FrontFir.Covered.toCoveredAt {f : FrontFir} {cfg : Config} {c : Cert}
    {i : Nat × List Nat} (h : f.Covered c i) (hcap : cfg.maxBackWork = Anf.maxBackWork) :
    f.CoveredAt cfg c i :=
  Recheck.Covered.toCoveredAt h hcap

/-- When `cfg.maxBackWork = Anf.maxBackWork`, `FrontFir.CoveredAt` implies
`FrontFir.Covered`. -/
theorem FrontFir.CoveredAt.toCovered {f : FrontFir} {cfg : Config} {c : Cert}
    {i : Nat × List Nat} (h : f.CoveredAt cfg c i) (hcap : cfg.maxBackWork = Anf.maxBackWork) :
    f.Covered c i :=
  Recheck.CoveredAt.toCovered h hcap

/-- Any input of the source root's declared parameter count is covered at every
`cfg`. -/
theorem FrontFir.CoveredAt.of_exact {f : FrontFir} {cfg : Config} {c : Cert}
    {i : Nat × List Nat} (h : ExactDeclared f.src i) : f.CoveredAt cfg c i :=
  .inl h

/-- Every input is covered at `cfg` when the closures step left the
certificate's middle-end program unchanged at `cfg.maxBackWork`. -/
theorem FrontFir.CoveredAt.of_unchanged {f : FrontFir} {cfg : Config} {c : Cert}
    (h : Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf)
    (i : Nat × List Nat) : f.CoveredAt cfg c i :=
  .inr h

/-- The recheck path up to the Fir program: the front end, erasure, the
middle end with the closures step, and `Fir.lower`. -/
def runFir (cfg : Config) (P : Src.Program) (c : Cert) : Except Err FrontFir := do
  let (src, checked) ← front cfg P c
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← anfOf c src lam cfg.maxBackWork
  let fir ← (Fir.lower anf).mapError Err.ofFir
  pure { src, checked, lam, anf, fir }

end IxCC.Recheck
