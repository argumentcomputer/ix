import Ix.Address.Pure
import Ix.Frontend.Elab.Monad
import Ix.Frontend.Parser.Term
import IxCK.Kernel.Admission
import IxCC.Ixon.Address
import IxCC.Ixon.PureHash
import IxCC.Ixon.V3.Support
import IxCC.Src.Syntax
import IxCC.Ground.Claim
import IxCCAiur.Schedule
import IxCCAiur.Driver
import Ix.Cert.MultiStark.FixedTablesCore

/-! # Certified Smart-Contract Pipeline Types (`IxCCAiur.SmartContract.Types`)

Core data structures and pure content-addressing helpers for the certified
`.ix` smart-contract pipeline (`String → Ixon (.ixe) → IxCK/IxCC FrontFir → Aiur (.ixa) → MultiStark VK`).

Every type here is pure, total, and strictly free of non-TCB-clean imports
(no `IxVM_A*`, no `ProgramBridge`, no `RuntimeAudit`). All content digests are
defined via pure-Lean BLAKE3 (`IxCC.Ixon.Address.blake3Pure` / `Blake3.Pure.hash`).
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract

/-! ## Pure Content-Address Conversions & BLAKE3 Helpers -/

/-- Convert a length-indexed `IxCC.Ixon.Address` (32 bytes) to a root `_root_.Address`. -/
def toRootAddr (a : IxCC.Ixon.Address) : _root_.Address :=
  ⟨a.hash⟩

/-- Convert a root `_root_.Address` to a length-indexed `IxCC.Ixon.Address`,
failing (`none`) if its byte length is not 32. -/
def ofRootAddr? (a : _root_.Address) : Option IxCC.Ixon.Address :=
  IxCC.Ixon.Address.ofBytes? a.hash

/-- Compute the pure-Lean 32-byte BLAKE3 content address of `bs`. -/
def blake3Addr (bs : ByteArray) : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure bs

/-- Parse a 64-character lowercase/uppercase hexadecimal string into an `IxCC.Ixon.Address`. -/
def hexAddr? (s : String) : Option IxCC.Ixon.Address :=
  IxCC.Ixon.Address.fromString s

/-- `blake3Addr` matches `Blake3.Pure.hash` byte-for-byte. -/
theorem blake3Addr_hash_eq (bs : ByteArray) :
    (blake3Addr bs).hash = (Blake3.Pure.hash bs).val :=
  rfl

/-- `toRootAddr (blake3Addr bs)` agrees definitionally with `_root_.Address.blake3Pure bs`. -/
theorem toRootAddr_blake3Addr (bs : ByteArray) :
    toRootAddr (blake3Addr bs) = _root_.Address.blake3Pure bs :=
  rfl

/-- Roundtrip from `IxCC.Ixon.Address` through `_root_.Address` succeeds identically. -/
theorem ofRootAddr?_toRootAddr (a : IxCC.Ixon.Address) :
    ofRootAddr? (toRootAddr a) = some a := by
  cases a with
  | mk h hs =>
    simp [ofRootAddr?, toRootAddr, IxCC.Ixon.Address.ofBytes?, hs]

/-- Any `IxCC.Ixon.Address` parsed via `ofRootAddr?` converts back to the original `_root_.Address`. -/
theorem toRootAddr_ofRootAddr? {a : _root_.Address} {b : IxCC.Ixon.Address}
    (h : ofRootAddr? a = some b) :
    toRootAddr b = a := by
  unfold ofRootAddr? IxCC.Ixon.Address.ofBytes? at h
  split at h
  · cases h
    cases a
    rfl
  · cases h

/-- `toRootAddr` is injective. -/
theorem toRootAddr_injective {a b : IxCC.Ixon.Address}
    (h : toRootAddr a = toRootAddr b) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-! ## Smart-Contract ABI, Prelude, Options, and Binding Records -/

/-- First-order ABI classification of a compiled smart-contract entry point. -/
inductive ContractAbi where
  /-- Returns a canonical unboxed `Nat` from `arity` `Nat` arguments. -/
  | nat (arity : Nat)
  /-- Returns a fieldless constructor of enumeration `ind` (identified by constructor
      names and canonical Ixon constructor addresses) from `arity` `Nat` arguments. -/
  | enum (arity : Nat) (ind : IxCC.Src.CId) (ctorNames : List String)
      (ctorAddrs : List IxCC.Ixon.Address)
  /-- Unit-returning predicate contract (`--assert-ok` ABI) taking `arity` `Nat` arguments. -/
  | predicate (arity : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Number of top-level `Nat` arguments expected by `abi`. -/
def ContractAbi.arity : ContractAbi → Nat
  | .nat n => n
  | .enum n _ _ _ => n
  | .predicate n => n

/-- Prelude hydration mode for compiling `.ix` smart-contract source text. -/
inductive PreludeMode where
  /-- Self-contained `.ix` source (`seedPrelude := false`, empty initial `IxElabEnv`). -/
  | none
  /-- Pure certified axiom-free prelude hydrated from `IxVM.ClaimHarness.defaultTableSupport`
      and `Ix.Kernel.Reader.defaultTable` (`Nat`, `Nat.*`, `Bool`, `Bool.*`, `Eq`, `True`,
      `False`, `Unit`, `PUnit`, `Empty`, `And`, `Quot`) with zero non-standard axioms. -/
  | certifiedNatBool
  /-- Pure certified axiom-free `Nat`/`Bool` prelude extended with pinned BLAKE3-256 types
      (`Digest8`, `ByteList`), intrinsic-linked primitives (`digestEq`, `hashLeaf33`,
      `hashNode65`, `blake3Words`), and standard domain-separated helpers backed by
      `Aiur.Library.Blake3` and `IxCCAiur.BytesPrimSpec`. -/
  | certifiedBlake3
  /-- Caller-provided pre-hydrated `IxElabEnv`. -/
  | custom (initElabEnv : Ix.Frontend.Elab.IxElabEnv)
  deriving Inhabited

/-- Configuration options for compiling a `.ix` smart contract end-to-end. -/
structure CompileOptions where
  /-- Logical filename attached to parser diagnostics. -/
  fileName : String := "<contract.ix>"
  /-- Initial elaboration environment mode (defaults to `.certifiedNatBool`). -/
  prelude : PreludeMode := .certifiedNatBool
  /-- Initial parser environment (operators, macros, syntax categories). -/
  initParserEnv : Ix.Frontend.Parser.IxParserEnv := Ix.Frontend.Parser.defaultParserEnv
  /-- Compile `IxElabEnv` through `Ix.Frontend.compileElabEnvCertified` (`Ix.Cert.compileReport`). -/
  useCertifiedIxon : Bool := true
  /-- Run `Driver.frontAutoGrounded` (enforcing zero opaque/csimp/guess entries) when `true`,
      falling back to `Driver.frontAutoCertified` only when explicitly disabled. -/
  groundedFront : Bool := true
  /-- Kernel admission resource limits (`IxCK`). -/
  kernelLimits : Ix.Kernel.Admission.Limits :=
    IxCC.AiurBackend.Driver.admissionLimitsFor IxCC.AiurBackend.Driver.defaultMaxIxeBytes
  /-- Front-end ingress and ANF certificate-production budgets. -/
  frontOpts : IxCC.AiurBackend.Driver.FrontOptions := {}
  /-- Circuit lowering and inlining schedule. -/
  schedule : IxCC.AiurBackend.Schedule.CircuitSchedule := {}
  /-- Optional explicit chip grouping plan passed to the Aiur trace-plan exporter. -/
  groups : List (String × List String) := []
  /-- Enable the unit-returning predicate (`--assert-ok`) entry adapter. -/
  assertOk : Bool := false
  /-- Optional exported entry-point alias name. -/
  entryAlias? : Option String := none

instance : Inhabited CompileOptions := ⟨{}⟩

/-- Canonical cryptographic binding record tying source text, parsed AST, Ixon environment,
target declaration, compiled Aiur execution package, and Multi-STARK verifying key. -/
structure ContractBinding where
  /-- Pure BLAKE3 digest of the UTF-8 source text. -/
  sourceAddr : IxCC.Ixon.Address
  /-- Pure BLAKE3 digest of the canonical wire-encoded syntax tree (`Stx`). -/
  syntaxAddr : IxCC.Ixon.Address
  /-- Canonical Merkle root of the compiled role-bound Ixon environment (`decodedEnv.root`). -/
  envRoot : IxCC.Ixon.Address
  /-- Target declaration name (or 64-hex address) requested by the caller. -/
  targetName : String
  /-- Canonical 32-byte Ixon address of the target declaration inside the `.ixe` artifact. -/
  targetAddr : IxCC.Ixon.Address
  /-- Exported Aiur circuit entry-point name. -/
  entryName : String
  /-- Exported Aiur circuit entry-point index (`0`-based). -/
  entryIdx : Nat
  /-- Number of `Nat` input arguments accepted by the entry point. -/
  arity : Nat
  /-- Certified first-order ABI classification of the contract entry point. -/
  abi : ContractAbi
  /-- Pure BLAKE3 digest of the serialized `.ixa` execution package bytes. -/
  packageDigest : IxCC.Ixon.Address
  /-- Pure BLAKE3 digest of the serialized Multi-STARK verifying key bytes. -/
  vkDigest : IxCC.Ixon.Address
  /-- Whether the compiled circuit carries non-empty fixed lookup tables. -/
  hasFixedTables : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Complete compiled smart-contract artifact bundling its cryptographic binding record,
role-bound `.ixe` environment, `.ixa` execution package, Multi-STARK verifying key,
decoded `CertiFri.P3.Wire.Key`, fixed-table source, and kernel-grounded `IxCC.Correct.Abi`. -/
structure ContractArtifact where
  binding : ContractBinding
  ixeBytes : ByteArray
  ixaBytes : ByteArray
  vkBytes : ByteArray
  key : CertiFri.P3.Wire.Key
  fixedSource : Ix.Cert.MultiStark.FixedTables.Source
  correctAbi : IxCC.Correct.Abi

/-- State-transition interpretation for a public contract function.
- `predicate stateSlots acceptTag`: function takes `oldState ++ newState ++ actionArgs`
  (`oldState.length = stateSlots`, `newState.length = stateSlots`) and must return
  enum constructor tag `acceptTag` (default `1` for `inductive Verdict | reject | accept`).
- `directNat`: single-`Nat` state (`stateSlots = 1`); function takes `oldState :: actionArgs`
  and returns `newState : Nat`.
- `stateless`: pure call (`args → output`) that does not update contract state. -/
inductive StateMode where
  | predicate (stateSlots : Nat) (acceptTag : Nat := 1)
  | directNat
  | stateless
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Number of `Nat` state words a `StateMode` expects (`0` for `stateless`). -/
def StateMode.stateSlots : StateMode → Nat
  | .predicate k _ => k
  | .directNat => 1
  | .stateless => 0

/-- Decoded output of a single verified contract invocation. -/
inductive TransitionOutput where
  | nat (value : Nat)
  | enum (tag : Nat)
  | unit
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Axiom Audit -/

/-- info: 'IxCC.AiurBackend.SmartContract.blake3Addr_hash_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3Addr_hash_eq

/-- info: 'IxCC.AiurBackend.SmartContract.toRootAddr_blake3Addr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toRootAddr_blake3Addr

/-- info: 'IxCC.AiurBackend.SmartContract.ofRootAddr?_toRootAddr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ofRootAddr?_toRootAddr

/-- info: 'IxCC.AiurBackend.SmartContract.toRootAddr_ofRootAddr?' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms toRootAddr_ofRootAddr?

/-- info: 'IxCC.AiurBackend.SmartContract.toRootAddr_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms toRootAddr_injective

end IxCC.AiurBackend.SmartContract
