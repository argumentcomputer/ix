import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IN3 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[no_rc] def mix (x : UInt64) : UInt64 := x * 3 + 1

def entry (n : Nat) : Nat := (mix (mix (UInt64.ofNat n))).toNat
