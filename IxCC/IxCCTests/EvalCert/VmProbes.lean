import Std.Data.HashMap

/-! # IxVM reduction probes: the blocker classes on `compile`'s path, in isolation

Each pair `xIn`/`xOut` is an `Eval` claim's input and expected output (the
output written as the normal form, with raw literals). `ix check --claim`
executes IxVM on the claim without proving; an input that IxVM's reducer cannot
reduce to the output is refused ("result does not match"). They separate the
classes that can stop `IxCC.Compile.compile` from reducing:

* `usize*`: `USize` arithmetic. `USize` is a word of `System.Platform.numBits`
  bits, and `numBits` is `(System.Platform.getNumBits ()).val` with
  `getNumBits` an `opaque` (`@[extern]`) constant: no kernel can compute it.
* `hashMap*`: `Std.HashMap` insert and lookup, whose bucket index is a `USize`.
* `wfNat*`: well-founded recursion on a `Nat` measure, which Lean 4.34 elaborates
  through `WellFounded.Nat.fix` (fuel by `Nat.rec`; reduces on closed terms).
* `wfLex*`: well-founded recursion on a lexicographic measure, which Lean
  elaborates through `WellFounded.fix` with its well-foundedness proof wrapped in
  the `opaque` `Lean.opaqueId`.
* `nat*`: the same computation as `wfNat` by structural recursion on fuel (the
  control).

Manual: compiled by `ix compile` for the evaluation-certificate measurements. -/

namespace IxCCTests.EvalCert.VmProbes

def usizeIn : Nat := (USize.ofNat 5 + USize.ofNat 7).toNat
def usizeOut : Nat := nat_lit 12

def hashMapIn : Option Nat := ((∅ : Std.HashMap Nat Nat).insert 1 2)[1]?
def hashMapOut : Option Nat := some (nat_lit 2)

def halvings (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halvings (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def wfNatIn : Nat := halvings 1000
def wfNatOut : Nat := nat_lit 10

def lexSum : Nat → Nat → Nat
  | 0, _ => 0
  | a + 1, 0 => lexSum a 3
  | a + 1, b + 1 => 1 + lexSum (a + 1) b
termination_by a b => (a, b)

def wfLexIn : Nat := lexSum 2 1
def wfLexOut : Nat := nat_lit 4

def halvingsFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + halvingsFuel fuel (n / 2)

def natIn : Nat := halvingsFuel 1000 1000
def natOut : Nat := nat_lit 10

end IxCCTests.EvalCert.VmProbes
