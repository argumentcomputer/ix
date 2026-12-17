import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-UB3 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[unboxed] def mixW (a b : UInt64) : UInt64 :=
  (a * 40503 + b) % 1000003 + a / 7

def entry (n : Nat) : Nat := (mixW (UInt64.ofNat n) 12345).toNat
