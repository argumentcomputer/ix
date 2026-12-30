import Cli
import Ix.Cli.Options
import Ix.Cli.AiurCompression
import Ix.Cli.AiurStages
import Ix.Cli.CompressionCmd
import Ix.Cli.VerifyCmd

/-! # `ix legacy <subcommand>`: Legacy BLS12-381 Pairing Compression & Verification

The BLS12-381 (`EP2`, ~113.4b classical limited by Cheon on Filecoin setup, 0b PQ)
KZG/PLONK endpoint is an academic demonstration, not supported in production (see
`docs/legacy-pairing.md`). Legacy BN254 (`EP3`) was removed in Ix 0.6.0. All legacy
pairing commands are confined strictly under `ix legacy` and never exposed on
top-level `ix compress` or `ix verify`. -/

open Ix.Cli.Options in
def legacyCmd : Cli.Cmd :=
  mkGroupCmd
    "legacy"
    "Legacy BLS12-381 pairing commands (~113b classical, 0b PQ; BN254/EP3 removed in Ix 0.6.0; not supported in production — see docs/legacy-pairing.md). Production proofs use `ix compress` and `ix verify`."
    #[
      Ix.Cli.CompressionCmd.setupCmd,
      Ix.Cli.AiurCompression.keyCmd,
      Ix.Cli.AiurCompression.checkCmd,
      Ix.Cli.AiurCompression.chainKeyCmd,
      Ix.Cli.AiurStages.runStagesCmd,
      Ix.Cli.AiurStages.legacyCompressCmd,
      legacyVerifyCmd
    ]
