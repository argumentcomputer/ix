import IxCC.Lam.Erase.Val
import IxCC.Lam.Readback
import IxCC.Src.Semantics
import IxCC.Src.Readback
import IxCC.Sem.Transform

set_option autoImplicit false
set_option warn.sorry false

namespace IxCC.Lam.Erase.Proof

open IxCC.Src (CId Head Profile Levels)
open IxCC.Sem (Result ClockMono Obs Lang)

mutual

/-- A program-independent observation of a Lam value: literals, and
constructor trees tagged by the source constructor. -/
def obsV : Val → Option Obs
  | .lit (.nat n) => some (.nat n)
  | .lit (.str s) => some (.bytes s.toUTF8.toList)
  | .con (.src c) fs => (obsList fs).map (.ctor c)
  | _ => none

def obsList : List Val → Option (List Obs)
  | [] => some []
  | v :: vs =>
    match obsV v, obsList vs with
    | some o, some os => some (o :: os)
    | _, _ => none

end

/-- A Src program with its checked annotation: what erasure reads. -/
structure CheckedProgram where
  p : Src.Program
  ch : Src.Relevance.Checked

/-- A run's input: a root by its index, and `Nat` arguments. -/
abbrev RunInput := Nat × List Nat

/-- SrcEval from a root, the value paired with the erasure input. -/
def srcRun (s : CheckedProgram) (i : RunInput) (k : Nat) : Result (Input × Src.Value) :=
  match s.p.roots[i.1]? with
  | some (_, c) =>
    (Src.run s.p k c (i.2.map .lit)).map fun v => (Input.ofProgram s.p s.ch, v)
  | none => .stuck

instance : Lang RunInput CheckedProgram where
  Val := Input × Src.Value
  run := srcRun
  mono _ _ := sorry
  obs x := (eraseVal x.1 x.2).bind obsV

end IxCC.Lam.Erase.Proof
