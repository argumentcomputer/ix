import Ix.Prover.FormalProver
import Ix.Prover.Compiler.Identity
import IxVM_A.Package
import MultiStark.Package
import MultiStark.FixedIxvmKey

/-!
The certified Aiur compiler linked into `ix`. On a cache miss a command
compiles the selected program here, in process, with the functions the
standalone exporters run (`IxVM_A.compilePackage`,
`MultiStark.compilePackage`): the same entries, function groups, parallel
export and package encoding, so the bytes equal the exporter's for the same
program and compiler. The caller caches them like an exported artifact
(`Ix.AiurArtifact.cached`) and hands the file to the prover.

Importing this module registers the compiler with `Ix.FormalProver`, so the
command code, which cannot import the compiler's packages, reaches it
through `FormalProver.compiler?`.
-/

namespace Ix.FormalCompiler
open Lean

/-- The identity of a target's program. -/
def digest : FormalProver.Target → String
  | .ixvm => IxVM_A.programDigest
  | .verifier => MultiStark.recursionDigest
  | .aggregation => MultiStark.aggregateDigest

/-- Compile `target` into its package bytes, with its circuits. -/
def compile : FormalProver.Target → IO ByteArray
  | .ixvm => IxVM_A.compilePackage
  | .verifier => MultiStark.compilePackage false
  | .aggregation => MultiStark.compilePackage true

/-- The identity of the compiler code linked here: everything `compile`
reaches, programs and function groups included. -/
def identity : String :=
  compiler_identity% [Ix.FormalCompiler.compile] []

/-- Identity digest of a fixed-`IxVM`-VK aggregation program specialized to `vkBytes`. -/
def fixedIxvmDigest (vkBytes : ByteArray) : Except String String :=
  MultiStark.FixedIxvmKey.aggregateDigestWithIxvmKey vkBytes

/-- Compile a fixed-`IxVM`-VK aggregation package specialized to `vkBytes`. -/
def compileFixedIxvm (vkBytes : ByteArray) : IO ByteArray :=
  MultiStark.FixedIxvmKey.compileAggregateWithIxvmKeyPackage vkBytes

/-- Separate compiler identity for fixed-`IxVM`-VK aggregation so `identity`
and existing `.lake/aiur` cache keys for `ixvm`/`verifier`/`aggregation` stay
unchanged. -/
def fixedIxvmIdentity : String :=
  compiler_identity% [Ix.FormalCompiler.compileFixedIxvm] []

initialize FormalProver.compilerRef.set (some {
  identity, digest, compile
  fixedIxvmIdentity := some fixedIxvmIdentity
  fixedIxvmDigest
  compileFixedIxvm
})

end Ix.FormalCompiler
