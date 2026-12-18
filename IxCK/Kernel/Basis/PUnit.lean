module

public import IxCK.Kernel.Basis.Builder

@[expose] public section

/-!
# The pinned `PUnit` basis block

The raw pin — the `PUnit` block exactly as an export carries it: the
toolchain's `Init.Prelude` declaration at the parser's raw binder
annotations, plus the pinned capabilities (η and unit-likeness, which
no export carries and the checker does not re-derive for a basis
block).  The
*annotated* forms (`punitA`, …) are computed from these by the
checker's own annotation pass at elaboration time; see
`IxCK/Kernel/BasisA.lean`.
-/

namespace Ix.Kernel

open BasisDSL

/-- `PUnit.{u} : Sort u`. -/
def punitRaw : ConstantInfo md :=
  .indInfo ⟨punitName, [uN], srt u⟩
    { eta := true, etaCtor := some punitUnitName,
      etaParams := 0, etaFields := 0, unitlike := true,
      sortZ := .ifAllZero [uN],
      all := [punitName], nparams := 0, ctors := [punitUnitName] }

/-- `PUnit.unit.{u} : PUnit.{u}`. -/
def punitUnitRaw : ConstantInfo md :=
  .ctorInfo ⟨punitUnitName, [uN], cnst punitName [u]⟩ 0 0

/-- The motive of `PUnit.rec`: `∀ (t : PUnit.{u}), Sort u_1`. -/
def punitRecMotive : Expr md :=
  pi "t" (cnst punitName [u]) (srt u1)

/-- `PUnit.rec.{u_1, u} {motive : PUnit.{u} → Sort u_1}
(unit : motive PUnit.unit) (t : PUnit.{u}) : motive t`. -/
def punitRecRaw : ConstantInfo md :=
  .recInfo ⟨punitRecName, [u1N, uN],
    piI "motive" punitRecMotive <|
    pi "unit" (.app (bv 0) (cnst punitUnitName [u])) <|
    pi "t" (cnst punitName [u]) (.app (bv 2) (bv 0))⟩
    2 2
    [rule punitUnitName 0 <|
      lm "motive" punitRecMotive <|
      lm "unit" (.app (bv 0) (cnst punitUnitName [u])) <|
      bv 0]

/-- The pinned `PUnit` basis block, in install order. -/
def punitBasis : List (ConstantInfo md) := [punitRaw, punitUnitRaw, punitRecRaw]

end Ix.Kernel
