import Ix.Prover.FormalProver
import Ix.Prover.Compiler.Identity
import IxVM_A.Package
import MultiStark.Modules.V7.AggregateV7Package
import MultiStark.FixedIxvmKeyV7

/-!
The certified Aiur compiler linked into `ix` (Pure Protocol `v7` + `IxVM-A`). On a cache
miss a command compiles the selected program here, in process, with the functions the
standalone exporters run (`IxVM_A.compilePackage`, `MultiStark.V7.compileAggregateV7Package`,
`MultiStark.FixedIxvmKey.compileAggregateV7WithIxvmKeyPackage`). Legacy Protocol `v6`
recursive verifier compilation (`Target.verifier`) was retired in Ix 0.6.0.
-/

namespace Ix.FormalCompiler
open Lean

/-- The identity of a target's program. -/
def digest : FormalProver.Target → String
  | .ixvm => IxVM_A.programDigest
  | .verifier => "retired-v6-verifier"
  | .aggregation => MultiStark.V7.aggregateV7CompactDigest

/-- Compile `target` into its package bytes, with its circuits. -/
def compile : FormalProver.Target → IO ByteArray
  | .ixvm => IxVM_A.compilePackage
  | .verifier =>
    throw (IO.userError "Protocol v6 recursive verifier was retired in Ix 0.6.0; use Pure v7 (aggregation-v7)")
  | .aggregation => MultiStark.V7.compileAggregateV7Package

/-- The identity of the compiler code linked here: everything `compile`
reaches, programs and function groups included. -/
def identity : String :=
  compiler_identity% [Ix.FormalCompiler.compile] []

/-- Identity digest of a Pure `v7` fixed-`IxVM`-VK aggregation program specialized to `vkBytes`. -/
def fixedIxvmDigest (vkBytes : ByteArray) : Except String String :=
  MultiStark.FixedIxvmKey.aggregateV7DigestWithIxvmKey vkBytes

/-- Compile a Pure `v7` `{16, 12}` grid-aligned fixed-`IxVM`-VK aggregation package specialized to `vkBytes`. -/
def compileFixedIxvm (vkBytes : ByteArray) : IO ByteArray :=
  MultiStark.FixedIxvmKey.compileAggregateV7WithIxvmKeyPackage vkBytes

/-- Separate compiler identity for Pure `v7` fixed-`IxVM`-VK aggregation. -/
def fixedIxvmIdentity : String :=
  compiler_identity% [Ix.FormalCompiler.compileFixedIxvm] []

initialize FormalProver.compilerRef.set (some {
  identity, digest, compile
  fixedIxvmIdentity := some fixedIxvmIdentity
  fixedIxvmDigest
  compileFixedIxvm
})

end Ix.FormalCompiler
