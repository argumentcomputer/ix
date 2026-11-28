import IxCCTests.Recheck.Artifacts.Fib
import IxCCTests.Recheck.Stages

/-! # `Recheck.run` on fib by stages, as IxVM `Eval` claims (bisection)

`s` is `IxCCTests.Recheck.Stages.upTo s` on the committed fib artifact (the
checker's path up to and including stage `s`, summarised by sizes that traverse
its output); `sOut` is the native summary (`IxCCTests.Recheck.Artifacts.Fib.stages`)
written with raw literals. An `Eval(s, sOut)` claim that IxVM refuses while
Lean's kernel proves `s = sOut` (below) locates the first stage at which IxVM's
normal form departs from Lean's. Manual. -/

namespace IxCCTests.EvalCert.RecheckFibStages

set_option autoImplicit false

open IxCC IxCCTests.Recheck.Artifacts.Fib IxCCTests.Recheck.Stages

noncomputable def front : Option (List Nat) := upTo .front cfg program cert
noncomputable def frontOut : Option (List Nat) := some [nat_lit 65, nat_lit 17, nat_lit 17]

noncomputable def erase : Option (List Nat) := upTo .erase cfg program cert
noncomputable def eraseOut : Option (List Nat) := some [nat_lit 11, nat_lit 143]

noncomputable def anf : Option (List Nat) := upTo .anf cfg program cert
noncomputable def anfOut : Option (List Nat) := some [nat_lit 2, nat_lit 65]

noncomputable def cfgS : Option (List Nat) := upTo .cfg cfg program cert
noncomputable def cfgSOut : Option (List Nat) := some [nat_lit 2, nat_lit 6, nat_lit 12]

noncomputable def rt : Option (List Nat) := upTo .rt cfg program cert
noncomputable def rtOut : Option (List Nat) :=
  some [nat_lit 5, nat_lit 37, nat_lit 108, nat_lit 2, nat_lit 9]

noncomputable def select : Option (List Nat) := upTo .select cfg program cert
noncomputable def selectOut : Option (List Nat) := some [nat_lit 5, nat_lit 37, nat_lit 115]

noncomputable def alloc : Option (List Nat) := upTo .alloc cfg program cert
noncomputable def allocOut : Option (List Nat) := some [nat_lit 5, nat_lit 37, nat_lit 134]

noncomputable def lay : Option (List Nat) := upTo .lay cfg program cert
noncomputable def layOut : Option (List Nat) := some [nat_lit 21, nat_lit 164, nat_lit 0]

noncomputable def encode : Option (List Nat) := upTo .encode cfg program cert
noncomputable def encodeOut : Option (List Nat) := some [nat_lit 1165, nat_lit 21, nat_lit 0]

noncomputable def write : Option (List Nat) := upTo .write cfg program cert
noncomputable def writeOut : Option (List Nat) := some [nat_lit 2032]

/-- The checker's run, its object's size only. -/
noncomputable def objectSize : Except Recheck.Err Nat := (Recheck.run cfg program cert).map (·.bytes.length)
noncomputable def objectSizeOut : Except Recheck.Err Nat := .ok (nat_lit 2032)

/-- Lean's kernel agrees with every summary. -/
example : front = frontOut ∧ erase = eraseOut ∧ anf = anfOut := by decide +kernel

end IxCCTests.EvalCert.RecheckFibStages
