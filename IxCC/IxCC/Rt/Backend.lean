import IxCC.Rt.Lower
import IxCC.Backend

/-! # `Rt.lower`'s output through the backend

The glue the compiler uses between the runtime and the backend: every
root and `cx_init` is a SysV export, `cx_init` taking its region size and
stack budget as words and every root its arguments as tagged `Nat`s (the
wrapper checks them below 2^63). The object's entry symbol is the first
root's; `cx_init` and the other roots follow it in the symbol table. -/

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

def Lowered.config (l : Lowered) (provenance : X86.ELF.Provenance) : Backend.Config :=
  { provenance, reps := l.reps, env := .withRbp }

/-- An ELF object exporting `cx_init` and every root (`Backend.compile`). -/
def Lowered.compile (l : Lowered) (provenance : X86.ELF.Provenance) : Except Backend.Error Backend.Artifact :=
  Backend.compile l.program (l.config provenance)

end IxCC.Rt
