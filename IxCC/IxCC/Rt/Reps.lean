import IxCC.Rt.Lower
import IxCC.Xv.Stacking.ArgRep

/-! # Export argument representations for `Rt.Lowered`

Factored out of `Rt.Backend` so `Cfg.Rc.Public` can define RC export argument
representations without importing `IxCC.Backend`. -/

namespace IxCC.Rt

/-- How each export passes its arguments. -/
def Lowered.reps (l : Lowered) (fn : Lir.FunId) : Option (List Xv.Stacking.ArgRep) :=
  if fn == l.init then some [.word, .word] else none

/-- How each export passes its arguments for a standard-input executable
(`--stdin`): `cx_init` takes its two words, root 0 takes its `ByteArray`
list word untagged (`.word`), and any further roots default to tagged `Nat`s. -/
def Lowered.repsBytes (l : Lowered) (fn : Lir.FunId) : Option (List Xv.Stacking.ArgRep) :=
  if fn == l.init then some [.word, .word]
  else match l.roots.head? with
    | some (r0, _) => if fn == r0 then some [.word] else none
    | none => none

end IxCC.Rt
