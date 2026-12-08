import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-!
OS04 `erased-type-recursive` of the ownership suite (`fixtures/ownership/README.md`, MT.7),
from probe `P31LenErasedType`. Written for IxCC (Apache-2.0 OR MIT). The
pinned ix rejects it; its verdict is recorded in `fixtures/ownership/verdicts.json`.
-/

def len {@[erased] α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: rest => len rest + 1

def entry (n : Nat) : Nat := len [n, n, n]
