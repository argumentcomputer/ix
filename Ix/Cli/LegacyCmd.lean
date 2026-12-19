import Cli
import Ix.Cli.Options
import Ix.Cli.AiurCompression
import Ix.Cli.AiurStages
import Ix.Cli.CompressionCmd
import Ix.Cli.VerifyCmd

/-! # `ix legacy <subcommand>`: Legacy Pairing-Based Compression & Verification

All BN254 (~100b classical, 0b PQ) and BLS12-381 (~113.4b classical limited by
Cheon on Filecoin setup, 0b PQ) KZG/PLONK endpoints are academic demonstrations,
not supported in production (see `docs/legacy-pairing.md`). They are confined
strictly under `ix legacy` and never exposed on top-level `ix compress` or `ix verify`. -/

open Ix.Cli.Options in
def legacyCmd : Cli.Cmd :=
  mkGroupCmd
    "legacy"
    "Legacy pairing-based commands (BN254 ~100b / BLS12-381 ~113b classical, 0b PQ; not supported in production — see docs/legacy-pairing.md). Production proofs use `ix compress` and `ix verify`."
    #[
      Ix.Cli.CompressionCmd.setupCmd,
      Ix.Cli.AiurCompression.keyCmd,
      Ix.Cli.AiurCompression.checkCmd,
      Ix.Cli.AiurCompression.chainKeyCmd,
      Ix.Cli.AiurStages.runStagesCmd,
      Ix.Cli.AiurStages.legacyCompressCmd,
      legacyVerifyCmd
    ]
