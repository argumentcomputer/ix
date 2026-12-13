import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-BS2 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[bounded_stack] def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def entry (n : Nat) : Nat := fib n
