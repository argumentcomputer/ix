import IxCC.Lir.Syntax
import IxCC.X86.Types

/-! Calling-convention environment type referenced by `Recheck.Config`. -/
namespace IxCC.Xv.Xl

open IxCC.Lir (FunId)

/-- The calling-convention parameters of an Xl run. -/
structure Env where
  /-- Registers a call to each function may change (besides its results). -/
  clobbers : FunId → List X86.GPR := fun _ => X86.SysV.callerSaved.toList
  /-- Whether `rbp` is enabled as a 14th allocatable callee-saved GPR. -/
  allowRbp : Bool := false

/-- Enable `rbp` as a 14th allocatable callee-saved GPR in `env`. -/
def Env.withRbp (e : Env := {}) : Env := { e with allowRbp := true }

end IxCC.Xv.Xl
