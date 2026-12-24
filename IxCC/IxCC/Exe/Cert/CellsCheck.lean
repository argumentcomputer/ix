import IxCC.Recheck.Codec.CellsCertFile
import IxCC.X86.Exe.Cert

/-! # Standalone Counted-Cells Certified-ELF Verifier (`IxCC.Exe.Cert.CellsCheck`)

Pure, total, D17-compliant (zero `Lean.Json`, zero proof imports) verifiers for counted-cells
(`natCells := true`) certified ELF64 executables:

* `verifyCellsExeBytes`: decodes `CellsCert` from `certBytes`, replays `runCells`, builds the
  first-root `X86.Exe.Input`, runs `X86.Exe.Cells.writeChecked`, and verifies exact byte equality
  against `exeBytes`.
* `verifyCellsOptExeBytes`: same for `CellsOptCert` and `runOptCells`.
* `attachCellsTrailer`, `verifyCellsTrailedExeBytes`, `verifyCellsOptTrailedExeBytes`: hardened
  `.ix.cert` ELF64 trailer variants using `X86.Exe.Cert.{attachTrailer,extractTrailer,checkTrailer}`
  with the raw binary `CellsCert` / `CellsOptCert` bytes stored in the `.ix.cert` section. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.Recheck.RcReplay
open IxCC.Rt.Rc.Array (ListLayout)

/-- Verified output of `verifyCellsExeBytes` / `verifyCellsTrailedExeBytes`. -/
structure CellsVerified where
  cert : CellsCert
  art : CellsArtifact
  input : X86.Exe.Input

/-- Verified output of `verifyCellsOptExeBytes` / `verifyCellsOptTrailedExeBytes`. -/
structure CellsOptVerified where
  cert : CellsOptCert
  art : CellsArtifact
  input : X86.Exe.Input

/-- Attach a hardened `.ix.cert` ELF64 trailer carrying `certBytes` to a checked counted-cells
core executable `coreBytes`. -/
def attachCellsTrailer (coreBytes certBytes : ByteArray) : Except Err ByteArray :=
  (X86.Exe.Cert.attachTrailer coreBytes certBytes).mapError fun e =>
    { stage := .exe, code := "exe.trailer", message := e.render }

/-- **Standalone verifier for an unoptimized counted-cells ELF executable** given separate
encoded certificate bytes `certBytes` and core executable bytes `exeBytes`. -/
def verifyCellsExeBytes (cfg : Config) (P : Src.Program) (E : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String)) (layout : X86.Exe.Layout)
    (certBytes exeBytes : ByteArray) (ll : ListLayout := {}) : Except Err CellsVerified := do
  let cert ← decodeCells certBytes
  let art ← runCells cfg P cert E nUser diags ll
  let input ← art.exeInput layout
  let ce ← (X86.Exe.Cells.writeChecked input).mapError fun e =>
    { stage := .exe, code := "exe.write", message := e.render }
  unless ce.checked.bytes == exeBytes do
    throw { stage := .exe, code := "exe.mismatch",
            message := "counted-cells executable bytes do not match deterministic re-assembly" }
  pure { cert, art, input }

/-- **Standalone verifier for an optimized counted-cells ELF executable** given separate encoded
`CellsOptCert` bytes `certBytes` and core executable bytes `exeBytes`. -/
def verifyCellsOptExeBytes (cfg : Config) (P : Src.Program) (E : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String)) (layout : X86.Exe.Layout)
    (certBytes exeBytes : ByteArray) (ll : ListLayout := {}) : Except Err CellsOptVerified := do
  let cert ← decodeCellsOpt certBytes
  let art ← runOptCells cfg P cert E nUser diags ll
  let input ← art.exeInput layout
  let ce ← (X86.Exe.Cells.writeChecked input).mapError fun e =>
    { stage := .exe, code := "exe.write", message := e.render }
  unless ce.checked.bytes == exeBytes do
    throw { stage := .exe, code := "exe.mismatch",
            message := "counted-cells executable bytes do not match deterministic re-assembly" }
  pure { cert, art, input }

/-- **Standalone verifier for a self-contained `.ix.cert`-trailed unoptimized counted-cells ELF
image**: extracts the `.ix.cert` payload via `X86.Exe.Cert.extractTrailer`, decodes `CellsCert`,
replays `runCells`, re-assembles via `X86.Exe.Cells.writeChecked`, and verifies the entire trailed
image bit-for-bit via `X86.Exe.Cert.checkTrailer`. -/
def verifyCellsTrailedExeBytes (cfg : Config) (P : Src.Program) (E : List NatLib.Entry)
    (nUser : Nat) (diags : List (Option Lam.Prim × String)) (layout : X86.Exe.Layout)
    (imageBytes : ByteArray) (ll : ListLayout := {}) : Except Err CellsVerified := do
  let (_, certBytes) ← (X86.Exe.Cert.extractTrailer imageBytes).mapError fun e =>
    { stage := .exe, code := "exe.trailer", message := e.render }
  let cert ← decodeCells certBytes
  let art ← runCells cfg P cert E nUser diags ll
  let input ← art.exeInput layout
  let ce ← (X86.Exe.Cells.writeChecked input).mapError fun e =>
    { stage := .exe, code := "exe.write", message := e.render }
  unless X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes imageBytes do
    throw { stage := .exe, code := "exe.trailer",
            message := X86.Exe.Cert.CertError.trailerMismatch.render }
  pure { cert, art, input }

/-- **Standalone verifier for a self-contained `.ix.cert`-trailed optimized counted-cells ELF
image**: extracts the `.ix.cert` payload via `X86.Exe.Cert.extractTrailer`, decodes
`CellsOptCert`, replays `runOptCells`, re-assembles via `X86.Exe.Cells.writeChecked`, and verifies
the entire trailed image bit-for-bit via `X86.Exe.Cert.checkTrailer`. -/
def verifyCellsOptTrailedExeBytes (cfg : Config) (P : Src.Program) (E : List NatLib.Entry)
    (nUser : Nat) (diags : List (Option Lam.Prim × String)) (layout : X86.Exe.Layout)
    (imageBytes : ByteArray) (ll : ListLayout := {}) : Except Err CellsOptVerified := do
  let (_, certBytes) ← (X86.Exe.Cert.extractTrailer imageBytes).mapError fun e =>
    { stage := .exe, code := "exe.trailer", message := e.render }
  let cert ← decodeCellsOpt certBytes
  let art ← runOptCells cfg P cert E nUser diags ll
  let input ← art.exeInput layout
  let ce ← (X86.Exe.Cells.writeChecked input).mapError fun e =>
    { stage := .exe, code := "exe.write", message := e.render }
  unless X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes imageBytes do
    throw { stage := .exe, code := "exe.trailer",
            message := X86.Exe.Cert.CertError.trailerMismatch.render }
  pure { cert, art, input }

end IxCC.Exe.Cert
