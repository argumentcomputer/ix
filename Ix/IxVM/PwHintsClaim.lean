module

public import Ix.IxVM.PwHints
public import Ix.Claim

public section

/-!
# Claim-aware binder-data helpers

Bridges `Ix.Claim` and `IxVM.PwHints`: decides which claim kinds convert
expressions (`converts`), annotates a witness buffer for a claim (`withHints`),
and decodes a claim carried on channel 0 (`claimOf`). Kept separate from
`Ix.IxVM.PwHints` so binder-data tooling does not depend on `Ix.Claim`.
-/

namespace IxVM.PwHints

private def claimBytesOf (io : Aiur.IOBuffer) (ch : Aiur.G) (info : Aiur.IOKeyInfo) : ByteArray :=
  ⟨((io.data.getD ch #[]).extract info.idx (info.idx + info.len)).map (·.val.toUInt8)⟩

/-- The claim kinds whose checks convert expressions (`check`, `eval`,
`checkEnv`, `binding`); the others read records without converting them. -/
def converts : Ix.Claim → Bool
  | .check .. | .eval .. | .checkEnv .. | .binding .. => true
  | _ => false

/-- `io` with binder data for every record that lacks it, when `claim`
converts expressions (the claim harness's builders call this last; calling it
again after adding records annotates those). -/
def withHints (claim : Ix.Claim) (io : Aiur.IOBuffer) (env : Ixon.Env := {}) :
    Except String Aiur.IOBuffer :=
  if converts claim then (·.1) <$> annotate io env else pure io

/-- The claim a witness's IO carries under its public digest, if it decodes. -/
def claimOf (io : Aiur.IOBuffer) (digest : Array Aiur.G) : Option Ix.Claim := do
  let info ← io.map[((0 : Aiur.G), digest)]?
  (Ix.Claim.de (claimBytesOf io 0 info)).toOption

end IxVM.PwHints

end
