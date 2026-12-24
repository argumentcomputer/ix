import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.Blake3Prelude
import IxCCAiur.SmartContract.FrontendIxe
import IxCCAiur.SmartContract.KeyBridge
import IxCCAiur.SmartContract.Pipeline
import IxCCAiur.SmartContract.ProbSoundness
import IxCCAiur.SmartContract.Soundness
import IxCCAiur.SmartContract.Blake3Soundness
import IxCCAiur.SmartContract.Smoke
import IxCCAiur.SmartContract.Verify
import IxCCAiur.SmartContract.Manifest
import IxCCAiur.SmartContract.Store

/-! # Certified Smart Contract Pipeline (`IxCCAiur.SmartContract`)

Composes the already-certified Lean components of Ix — zero rewrites, zero `sorry`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and 0/0 `IxVM_A`
TCB-disjoint — to compile UTF-8 `.ix` smart contract source strings all the way to
CertiFRI Multi-STARK verifying keys (`Key`, `vkBytes`, `vkDigest`) and `.ixa` packages,
with machine-checked theorems binding contract source code to its verifying key:

1. `IxCCAiur.SmartContract.Types`: canonical `ContractAbi`, `PreludeMode`, `CompileOptions`,
   `ContractBinding`, `ContractArtifact`, and pure-Lean BLAKE3 address bridges.
2. `IxCCAiur.SmartContract.FrontendIxe`: pure `String` → `Ix.Frontend` (with an axiom-free
   certified `Nat`/`Bool` prelude hydrated from `IxCK`'s `defaultTableSupport`) →
   `Ix.Cert.compileReport` → minimal pinned role-binding (`0xE5` `.ixe`) →
   `Driver.frontAutoGrounded` (`IxCK` + `IxCK.Resource.check` + `Recheck.runFir`) →
   `GroundCompose.groundShapeCheckFir`.
3. `IxCCAiur.SmartContract.KeyBridge`: 0/0 TCB-clean bridge covering fixed-table and
   table-free (`noFixedOk`) `FormalKey` derivation (`formalKeyOfCertOfAny`), input-dependent
   outputs (`ContractProgramLink`, `memoFacts_of_fieldPlainBase`, `accepted_of_fieldPlainBase`,
   `factsOf_accepted_{fixed,noFixed}`), and runnable scalar-field `Nat`/`Enum`/`Unit` root checks.
4. `IxCCAiur.SmartContract.Pipeline`: proof-carrying `CertifiedContractCore` / `CertifiedContract`
   and pure executable entrypoints `compileStringToCertifiedContract`, `compileStringToVk`,
   `compileIxeToCertifiedCore`, and `compileContractFunctionsFromString`.
5. `IxCCAiur.SmartContract.ProbSoundness`, `IxCCAiur.SmartContract.Soundness`, and
   `IxCCAiur.SmartContract.Blake3Soundness`: deterministic trace-to-kernel (`StrongModel` /
   `VSet.{u}` / `DefEq`) and ~124-bit CertiFRI Byte-ROM probabilistic soundness theorems
   covering both unlinked and `PreludeMode.certifiedBlake3` intrinsic-linked contracts.
6. `IxCCAiur.SmartContract.Smoke`: executable verification suite covering constant-product AMM,
   payment-channel escrow, rate-limited treasury, multi-function, table-free, and negative-control
   contracts.
7. `IxCCAiur.SmartContract.Verify`, `Manifest`, `Store`, and the standalone executable root
   `IxCCAiur.SmartContract.Cli` (`ix-contract`, listed in `lakefile.toml` because `Smoke`
   already defines `_root_.main`): pure-Lean Multi-STARK call and state-transition verifier
   with machine-checked soundness bridges, canonical JSON bundle manifests, trustless local
   store and source re-verification, and the standalone `ix-contract` native CLI. -/
