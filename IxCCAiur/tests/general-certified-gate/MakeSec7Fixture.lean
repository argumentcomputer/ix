import IxCCAiur.IxonSchedule
import IxCCAiur.CertifiedBindings23

/-! Helper script for `general-certified-gate.sh` (`S8-02` negative controls):
appends an unauthenticated §7 `CircuitMeta` trailer attaching `intrinsic := some "blake3.hash"`
to a fresh 32-byte address onto `natCase.ixe`, and writes a mismatched allowlist JSON and a
non-23 allowlist JSON into the test output directory. -/

open IxCC.AiurBackend

def main (args : List String) : IO Unit := do
  let [srcIxe, outIxe, wrongAllowlist, non23Allowlist] := args
    | throw (IO.userError "usage: MakeSec7Fixture SRC.ixe OUT.ixe WRONG_ALLOWLIST.json NON23_ALLOWLIST.json")
  let baseBytes ← IO.FS.readBinFile srcIxe
  let fakeAddr : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-unauth-sec7-target".toUTF8
  let otherAddr : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-wrong-allowlist-addr".toUTF8
  let sched : Schedule.CircuitSchedule := {
    byAddress := [(fakeAddr, { intrinsic := some "blake3.hash" })]
  }
  let sec7 ← IO.ofExcept (IxonSchedule.encodeSection sched [])
  IO.FS.writeBinFile outIxe (baseBytes ++ sec7)
  let wrongJson := CertifiedBindings23.CertifiedBindingAllowlist.toJson
    [{ addr := otherAddr, kind := .blake3Hash }]
  IO.FS.writeFile wrongAllowlist (wrongJson.pretty ++ "\n")
  let non23Json := Lean.Json.mkObj [
    ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
    ("bindings", Lean.Json.arr #[Lean.Json.mkObj [
      ("address", .str fakeAddr.toHex),
      ("intrinsic", .str "ixvm.io.read_claim")
    ]])
  ]
  IO.FS.writeFile non23Allowlist (non23Json.pretty ++ "\n")
