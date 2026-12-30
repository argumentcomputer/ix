import IxCC.X86.Exe.Code

/-!
# Plain standalone executable decimal parsing and rendering (`IxCC.X86.Exe.Plain.Decimal`)

Executable decimal parsing and rendering helpers (`parseDigitsAux`, `natDecimalAux`,
`natDecimal`, `renderPlain`), separated from `IxCC.X86.Exe.Plain.Proof.Spec` so
production claim/CLI modules (`IxCC.Ground.Claim`) do not import process-model
proof specifications.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Plain

open IxCC.X86.Exe

/-- Accumulate decimal digits from ASCII byte values (`48..57`), returning `none`
on the first non-digit byte. -/
def parseDigitsAux (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | b :: rest =>
    if 48 ≤ b ∧ b ≤ 57 then parseDigitsAux (acc * 10 + (b - 48)) rest
    else none

/-- Fuel-bounded helper for decimal ASCII digit rendering (least-significant digit first into `acc`). -/
def natDecimalAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let q := n / 10
    let r := n % 10
    let acc' := UInt8.ofNat (r + 48) :: acc
    if q == 0 then acc' else natDecimalAux fuel q acc'

/-- Canonical ASCII decimal digits of a natural number `n`. -/
def natDecimal (n : Nat) : List UInt8 :=
  natDecimalAux (n + 1) n []

/-- Exact output bytes written to stdout by the plain `--exe` shell:
`"<decimal>\n"` for `.nat` and `"#<decimal>\n"` for `.enum _`. -/
def renderPlain (kind : ResultKind) (v : Nat) : List UInt8 :=
  match kind with
  | .nat => natDecimal v ++ [10]
  | .enum _ => (35 : UInt8) :: natDecimal v ++ [10]

end IxCC.X86.Exe.Plain
