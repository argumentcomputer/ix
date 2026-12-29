import Lake
open System Lake DSL

package multiStark where
  version := v!"0.5.0"
  allowNonModules := true

require aiur from "../Aiur"

require cryptix from "../../Cryptix"

/- Program digests (`programDigest`) hash with the same pinned BLAKE3 as the root package. -/
require Blake3 from "../vendor/Blake3"

@[default_target]
lean_lib MultiStark where
  globs := #[.andSubmodules `MultiStark]
  -- Pure static `aiur⟦...⟧` AST literals (175 MB `.c`), matching `IxVM_A`.
  moreLeancArgs := #["-O0"]

lean_exe «stark-export» where
  root := `MultiStark.Main
  supportInterpreter := true

lean_exe compress_gl_bls_export where
  root := `Examples.CompressGLBLS
lean_exe compress_final_narrow_bls_export where
  root := `Examples.CompressFinalNarrowBLS
lean_exe tiling_export2 where
  root := `Examples.TilingExport2
lean_exe compress_narrow_fixed_bls_export where
  root := `Examples.CompressNarrowFixedBLS
lean_exe wide_export where
  root := `Examples.WideExport
lean_exe plonk_check_stage where
  root := `Examples.PlonkCheckStage
lean_exe plonk_beta_test where
  root := `Examples.PlonkBetaTest
lean_exe plonk_export where
  root := `Examples.PlonkExport
