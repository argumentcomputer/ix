import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-NR2 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

@[no_rc] def loop (k : Nat) (s : State) (acc : List State) : List State :=
  match k with
  | 0 => acc
  | k + 1 => loop k s (s :: acc)

def runLoop (n : Nat) : Nat :=
  (loop n ⟨n, 0⟩ []).length
