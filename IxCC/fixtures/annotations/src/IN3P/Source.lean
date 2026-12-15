import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IN3P of the annotation suite (`fixtures/annotations/README.md`): A-IN3's source with no
annotation, the twin its executable is compared with.
Written for IxCC (Apache-2.0 OR MIT). -/

def mix (x : UInt64) : UInt64 := x * 3 + 1

def entry (n : Nat) : Nat := (mix (mix (UInt64.ofNat n))).toNat
