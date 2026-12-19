import IxCC.Exe.Cert
import IxCC.Recheck.Codec.RcCertFile
import IxCCTests.Recheck.Rc.ReplayIO

/-! # The big-`Nat` mode fails closed through the verifier (lane N, R-2b)

For each real-source RC root: the producer's certificate replays; the same certificate with its
ownership part under the big-`Nat` mode's tag (`Own.Plain.Certificate.formatNatCells`, the map, masks
and signatures unchanged), written as a certificate file and read back, is refused with `own.plain` by the plain-RC
replay (`run`, `runUnified`), the `--opt` replay (`runOptRc`) and `verify-exe`'s certificate check
(`Exe.Cert.replayRouteCert`), until the machine-level theorem at `true` exists. The statements are
`IxCC/Exe/Cert/NatCells.lean`. -/

set_option autoImplicit false
namespace IxCCTests.Recheck.Rc.NatCellsIO
open IxCC Lean
open IxCCTests.Recheck.Rc.Fixtures
open IxCC.Own.Plain.Certificate (Proposal isNatCells)

/-- The ownership certificate under the big-`Nat` mode's tag, its contents kept. -/
def retag (own : Proposal) : Proposal := { own with format := .natCells }

def expectRefused {α : Type} (label : String) : Except IxCC.Recheck.Err α → IO Unit
  | .ok _ => throw (IO.userError s!"{label}: a certificate in the big-Nat mode was accepted")
  | .error e => do
    unless e.code == "own.plain" do
      throw (IO.userError s!"{label}: expected own.plain, got {e.code}: {e.message}")
    IO.println s!"PASS {label}: refused, {e.code}: {e.message}"

def run : IO Unit := do
  for root in roots do
    let input ← source root
    let cfg := ReplayIO.config root
    let (cert, _) ← IO.ofExcept ((Recheck.RcReplay.produce cfg input).mapError (·.message))
    if isNatCells cert.own then throw (IO.userError s!"{root}: a default certificate reads as the mode")
    match Recheck.RcReplay.runUnified cfg input.program cert with
    | .error e => throw (IO.userError s!"{root}: the default certificate does not replay: {e.message}")
    | .ok _ => IO.println s!"PASS {root}: the default certificate replays"
    let bytes := ({ cert with own := retag cert.own } : Recheck.RcReplay.Cert).toBytes
    let tagged ← IO.ofExcept (Recheck.RcReplay.Cert.ofBytes bytes)
    unless isNatCells tagged.own do throw (IO.userError s!"{root}: the tag did not survive the file")
    expectRefused s!"{root} run" (Recheck.RcReplay.runUnified cfg input.program tagged)
    expectRefused s!"{root} runUnified" (Recheck.RcReplay.runUnified cfg input.program tagged)
    expectRefused s!"{root} runOptRc"
      (Recheck.OptReplay.runOptRc cfg input.program { rc := tagged, trace := default })
    let some (target, _) := input.program.roots.head? | throw (IO.userError s!"{root}: no root")
    let claim : CompileClaim := {
      env := input.env.root, roleTable := input.env.bindingAddress, target, policy := .plainRc,
      abiArity := 0, elfHash := default }
    expectRefused s!"{root} replayRouteCert"
      (Exe.Cert.replayRouteCert (Recheck.Config.forInput cfg input) input claim (.rc tagged))

end IxCCTests.Recheck.Rc.NatCellsIO
