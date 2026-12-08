import Cli
import Ix.Cli.AiurCompression
import Ix.Cli.AiurStages
import Ix.Cli.CompressionCmd
import Ix.Cli.VerifyCmd

/-!
  `ix legacy <subcommand>`: grouped legacy pairing-based proof compression,
  setup, and verification commands.

  All BN254 (~100b classical, 0b PQ) and BLS12-381 (~113b classical limited by
  Cheon on Filecoin setup, 0b PQ) KZG/PLONK endpoints are academic
  demonstrations, not supported in production (see `docs/legacy-pairing.md`).
  The supported compressed output is the transparent Endpoint 1 STARK
  (`ix compress --stark` / `--stark-zk`).
-/

namespace Ix.Cli.LegacyCmd

def runLegacy (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return 0

private def legacyCompressCmd : Cli.Cmd :=
  let c := Ix.Cli.AiurStages.compressCmd
  .init { c.meta with
      description :=
        "Legacy pairing compression alias (not supported in production; see docs/legacy-pairing.md): \
         runs `ix compress` for pairing endpoints (--aiur-stages, --aiur-gl, --aiur-chain). \
         For production proofs use `ix compress --stark` or `--stark-zk`." }
    (fun p => do
      IO.eprintln Ix.Cli.AiurCompression.legacyPairingNotice
      c.run p)
    c.subCmds
    c.extension?

private def legacyVerifyCmd : Cli.Cmd :=
  let c := _root_.verifyCmd
  .init { c.meta with
      description :=
        "Legacy pairing verification alias (not supported in production; see docs/legacy-pairing.md): \
         runs `ix verify` (pass --allow-legacy together with --l3-verifier, --aiur-gl, or --aiur-chain)." }
    (fun p => do
      IO.eprintln Ix.Cli.AiurCompression.legacyPairingNotice
      c.run p)
    c.subCmds
    c.extension?

end Ix.Cli.LegacyCmd

open Ix.Cli.LegacyCmd in
def legacyCmd : Cli.Cmd := `[Cli|
  legacy VIA runLegacy;
  "Legacy pairing-based commands (BN254 ~100b / BLS12-381 ~113b classical, 0b PQ; not supported in production — see docs/legacy-pairing.md). Production proofs use `ix compress --stark` / `--stark-zk`."

  SUBCOMMANDS:
    Ix.Cli.CompressionCmd.setupCmd;
    Ix.Cli.AiurCompression.keyCmd;
    Ix.Cli.AiurCompression.checkCmd;
    Ix.Cli.AiurCompression.chainKeyCmd;
    Ix.Cli.AiurStages.runStagesCmd;
    legacyCompressCmd;
    legacyVerifyCmd
]
