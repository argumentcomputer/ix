import Lake
open System Lake DSL

package ixvm_a where
  version := v!"0.5.0"

require aiur from "../Aiur"

/- Program digests (`programDigest`) hash with the same pinned BLAKE3 as the root package. -/
require Blake3 from git
  "https://github.com/argumentcomputer/Blake3.lean" @ "3f8b805614a0bae1c033469ff893a8f0ee85f601"

@[default_target]
lean_lib IxVM_A where
  roots := #[`IxVM_A, `IxVM_A.CompiledCert]

lean_exe «ixvm-a» where
  root := `IxVM_A.Main
  supportInterpreter := true
