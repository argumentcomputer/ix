import Lake
open System Lake DSL

package ixvm_a where
  version := v!"0.5.0"
  allowNonModules := true

require aiur from "../Aiur"

/- Program digests (`programDigest`) hash with the same pinned BLAKE3 as the root package. -/
require Blake3 from "../vendor/Blake3"

@[default_target]
lean_lib IxVM_A where
  roots := #[`IxVM_A, `IxVM_A.CompiledCert]
  moreLeancArgs := #["-O0"]

lean_exe «ixvm-a» where
  root := `IxVM_A.Main
  supportInterpreter := true
