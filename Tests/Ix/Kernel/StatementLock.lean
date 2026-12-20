import Lean
import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Admission.UniformProof
import Tests.Ix.Kernel.StatementSpec
import Tests.Ix.Kernel.KernelLayout

/-!
# The statement lock of the host kernel's capstones

The capstone statements live in a specification-only module,
`Tests.Ix.Kernel.StatementSpec`, as definitions over an arbitrary entry. This
module locks them in three ways, each checked when the module is built:

1. **The statements hold at the shipped entries.** Each `lock_*` theorem states
   a specification definition at `Ix.Kernel.Admission.checkBytes` or
   `checkBytesWith`, or the uniform entry `checkUniformWith` and proves it from the shipped theorem. Weakening a shipped
   theorem breaks its lock; the lock statements' text is pinned below.
2. **The fence.** The specification's import closure holds no module of the
   entry or Ix's boundary, the checker's fold, the capstone assembly, the model
   lane or the verifier (`forbiddenPrefixes`): an error. Two kinds of module
   it does hold are pinned by name, so that a new one or a removed one changes
   the pinned output: the checker modules (the term language `Model` and
   `Denotes` are stated over, classified by `Tests.Ix.Kernel.KernelLayout`)
   and the theory's `Verify` modules (`Denotes` uses the level semantics of
   `Verify.Level`). Both are doors to close, not to widen: the fence is to
   hold only the term language and its semantics.
3. **The digest.** Every constant the specification's definitions reach outside
   `Init`, `Std` and `Lean` is hashed, its type and, for a definition, its
   value (a theorem contributes its type only), in name order. The count and
   the digest are pinned. A change to the body of `Model`, `Denotes` or any
   definition they unfold to changes the digest even when no statement's text
   changes.

A changed pin is a statement change: update the expected output in this file
in the same commit as the change, and review it as one. The digest is Lean's
structural `Expr` hash: it detects changes; it is not a cryptographic commitment.
-/

namespace Tests.Ix.Kernel.StatementLock

open Lean Elab Command

/-! ## The locks -/

universe u

/-- The inputs of `Ix.Kernel.Admission.checkBytes`. -/
structure BytesInput where
  hash : ByteArray → Address
  binding : Ix.Kernel.Admission.Binding
  limits : Ix.Kernel.Admission.Limits
  records : Ix.Kernel.Admission.Records
  blobs : Ix.Kernel.Ingress.Blobs
  hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint

/-- The inputs of `Ix.Kernel.Admission.checkBytesWith`. -/
structure BytesWithInput where
  hash : ByteArray → Address
  binding : Ix.Kernel.Admission.Binding
  pre : Ix.Kernel.Reader.Prelude .anon
  limits : Ix.Kernel.Admission.Limits
  records : Ix.Kernel.Admission.Records
  blobs : Ix.Kernel.Ingress.Blobs
  hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint

theorem lock_checkBytes_hasModel :
    Ix.Kernel.Spec.HasModel.{u} fun i : BytesInput =>
      Ix.Kernel.Admission.checkBytes i.hash i.binding i.limits i.records i.blobs i.hint :=
  fun V _ _ _ h => Ix.Kernel.Admission.checkBytes_has_model V h

theorem lock_checkBytesWith_hasModel :
    Ix.Kernel.Spec.HasModel.{u} fun i : BytesWithInput =>
      Ix.Kernel.Admission.checkBytesWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint :=
  fun V _ _ _ h => Ix.Kernel.Admission.checkBytesWith_has_model V h

theorem lock_checkUniformWith_hasModel :
    Ix.Kernel.Spec.HasModel.{u} fun i : BytesWithInput =>
      Ix.Kernel.Admission.checkUniformWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint := by
  intro V _ _ _ h
  obtain ⟨m⟩ := Ix.Kernel.Admission.checkUniformWith_strongModel V h
  exact ⟨m.model⟩

theorem lock_checkBytes_noProofOfFalse :
    Ix.Kernel.Spec.NoProofOfFalse.{u} fun i : BytesInput =>
      Ix.Kernel.Admission.checkBytes i.hash i.binding i.limits i.records i.blobs i.hint :=
  fun V _ _ _ h => Ix.Kernel.Admission.checkBytes_no_proof_of_False V h

theorem lock_checkBytesWith_noProofOfFalse :
    Ix.Kernel.Spec.NoProofOfFalse.{u} fun i : BytesWithInput =>
      Ix.Kernel.Admission.checkBytesWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint :=
  fun V _ _ _ h => Ix.Kernel.Admission.checkBytesWith_no_proof_of_False V h

theorem lock_checkUniformWith_noProofOfFalse :
    Ix.Kernel.Spec.NoProofOfFalse.{u} fun i : BytesWithInput =>
      Ix.Kernel.Admission.checkUniformWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint :=
  fun V _ _ _ h => Ix.Kernel.Admission.checkUniformWith_no_proof_of_False V h

/-! ## The fence -/

def specModule : Name := `Tests.Ix.Kernel.StatementSpec

/-- The specification definitions the digest starts from. -/
def specRoots : List Name := [``Ix.Kernel.Spec.HasModel, ``Ix.Kernel.Spec.NoProofOfFalse]

/-- Modules the specification's closure must not contain: the entry and Ix's
boundary, the checker's fold and frontend, the capstone assembly, the model
lane, the verifier. -/
def forbiddenPrefixes : List Name := [
  `IxCK.Kernel.Admission, `IxCK.Kernel.Audit, `IxCK.Kernel.Ingress, `IxCK.Kernel.Egress,
  `IxCK.Kernel.Ixon, `IxCK.Kernel.Ref, `IxCK.Kernel.Search, `IxCK.Kernel.Binding,
  `IxCK.Kernel.Cached, `IxCK.Kernel.Frontend, `IxCK.Kernel.Tier,
  `IxCK.Kernel.Checker, `IxCK.Kernel.CheckerBase, `IxCK.Kernel.CheckerSplit,
  `IxCK.Kernel.CheckDecl, `IxCK.Kernel.DeclCheck, `IxCK.Kernel.TypeChecker,
  `IxCK.Kernel.Verify.Cached, `IxCK.Kernel.MainTheorem, `IxCK.Kernel.MainTheoremU, `IxCK.Kernel.Model,
  `IxCK.Kernel.Rules,
  `IxCK.Kernel.PinGen, `IxCK.Resource, `Ix, `IxCC, `IxCCAiur]

/-- `IxCK.Kernel.X.Y` as the path `IxCK/Kernel/X/Y.lean`. -/
def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString)) ++ ".lean"

/-- The transitive imports of `m` in the current environment's header. -/
def importClosure (env : Environment) (m : Name) : Array Name := Id.run do
  let names := env.header.moduleNames
  let idx : Std.HashMap Name Nat := names.size.fold (init := {}) fun i _ acc =>
    acc.insert names[i] i
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[m]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some i := idx[n]? then
      for imp in env.header.moduleData[i]!.imports do stack := stack.push imp.module
  return seen.toArray.qsort Name.lt

elab "#statement_fence" : command => do
  let env ← getEnv
  let closure := importClosure env specModule
  let forbidden := closure.filter fun m => forbiddenPrefixes.any (·.isPrefixOf m)
  unless forbidden.isEmpty do
    throwError m!"the specification imports forbidden modules: {forbidden.toList}"
  let checker := closure.filter fun m =>
    (`IxCK.Kernel).isPrefixOf m &&
      Tests.Ix.Kernel.KernelLayout.part? (modulePath m) == some .checker
  let verify := closure.filter (`IxCK.Kernel.Verify).isPrefixOf
  let lines (ms : Array Name) := String.join (ms.toList.map (s!"\n  {·}"))
  let own := closure.filter fun m => ![`Init, `Std, `Lean].any (·.isPrefixOf m)
  logInfo m!"specification closure: {own.size} modules outside Init, Std and Lean\n\
    checker modules ({checker.size}):{lines checker}\n\
    Verify modules ({verify.size}):{lines verify}"

/-! ## The digest -/

def isToolchain (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    [`Init, `Std, `Lean].any (·.isPrefixOf m)
  | none => false

/-- The constants `roots` reach through types, definition values, an
inductive's constructors and a constructor's inductive, outside the toolchain. -/
def reach (env : Environment) (roots : List Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots.toArray
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n || isToolchain env n then continue
    let some ci := env.find? n | continue
    seen := seen.insert n
    let mut exprs := #[ci.type]
    match ci with
    | .defnInfo v => exprs := exprs.push v.value
    | .opaqueInfo v => exprs := exprs.push v.value
    | .inductInfo v => stack := stack ++ v.ctors.toArray
    | .ctorInfo v => stack := stack.push v.induct
    | _ => pure ()
    for e in exprs do
      stack := stack ++ e.getUsedConstants
  return seen.toArray.qsort Name.lt

def constDigest (ci : ConstantInfo) : UInt64 :=
  let value := match ci with
    | .defnInfo v => v.value.hash
    | .opaqueInfo v => v.value.hash
    | _ => 0
  mixHash (mixHash (hash ci.name) ci.type.hash) value

elab "#statement_digest" : command => do
  let env ← getEnv
  let names := reach env specRoots
  let digest := names.foldl (init := (7 : UInt64)) fun acc n =>
    match env.find? n with
    | some ci => mixHash acc (constDigest ci)
    | none => acc
  let hex := String.ofList (Nat.toDigits 16 digest.toNat)
  logInfo m!"specification constants: {names.size}; digest {hex}"

end Tests.Ix.Kernel.StatementLock

/-! ## The pins -/

/-- info: specification closure: 41 modules outside Init, Std and Lean
checker modules (22):
  IxCK.Kernel.Basis
  IxCK.Kernel.Canon
  IxCK.Kernel.Core
  IxCK.Kernel.CoreDefs
  IxCK.Kernel.Env
  IxCK.Kernel.Exclusive
  IxCK.Kernel.Expr
  IxCK.Kernel.ExprOps
  IxCK.Kernel.Key
  IxCK.Kernel.Level
  IxCK.Kernel.LevelGeran
  IxCK.Kernel.Name
  IxCK.Kernel.PropRead
  IxCK.Kernel.PropWhen
  IxCK.Kernel.Basis.Builder
  IxCK.Kernel.Basis.Empty
  IxCK.Kernel.Basis.Eq
  IxCK.Kernel.Basis.False
  IxCK.Kernel.Basis.Names
  IxCK.Kernel.Basis.Nat
  IxCK.Kernel.Basis.PUnit
  IxCK.Kernel.Basis.Quot
Verify modules (2):
  IxCK.Kernel.Verify.Level
  IxCK.Kernel.Verify.LevelGeran -/
#guard_msgs in
#statement_fence

/-- info: specification constants: 600; digest ddf0a3a87608a040 -/
#guard_msgs in
#statement_digest

/-- info: Tests.Ix.Kernel.StatementLock.lock_checkBytes_hasModel :
  Ix.Kernel.Spec.HasModel fun i =>
  Ix.Kernel.Admission.checkBytes i.hash i.binding i.limits i.records i.blobs i.hint -/
#guard_msgs (whitespace := lax) in
#check @Tests.Ix.Kernel.StatementLock.lock_checkBytes_hasModel

/-- info: Tests.Ix.Kernel.StatementLock.lock_checkBytesWith_hasModel :
  Ix.Kernel.Spec.HasModel fun i =>
  Ix.Kernel.Admission.checkBytesWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint -/
#guard_msgs (whitespace := lax) in
#check @Tests.Ix.Kernel.StatementLock.lock_checkBytesWith_hasModel

/-- info: Tests.Ix.Kernel.StatementLock.lock_checkBytes_noProofOfFalse :
  Ix.Kernel.Spec.NoProofOfFalse fun i =>
  Ix.Kernel.Admission.checkBytes i.hash i.binding i.limits i.records i.blobs i.hint -/
#guard_msgs (whitespace := lax) in
#check @Tests.Ix.Kernel.StatementLock.lock_checkBytes_noProofOfFalse

/-- info: Tests.Ix.Kernel.StatementLock.lock_checkBytesWith_noProofOfFalse :
  Ix.Kernel.Spec.NoProofOfFalse fun i =>
  Ix.Kernel.Admission.checkBytesWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint -/
#guard_msgs (whitespace := lax) in
#check @Tests.Ix.Kernel.StatementLock.lock_checkBytesWith_noProofOfFalse

/-- info: Tests.Ix.Kernel.StatementLock.lock_checkUniformWith_hasModel :
  Ix.Kernel.Spec.HasModel fun i =>
  Ix.Kernel.Admission.checkUniformWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint -/
#guard_msgs (whitespace := lax) in
#check @Tests.Ix.Kernel.StatementLock.lock_checkUniformWith_hasModel

/-- info: Tests.Ix.Kernel.StatementLock.lock_checkUniformWith_noProofOfFalse :
  Ix.Kernel.Spec.NoProofOfFalse fun i =>
  Ix.Kernel.Admission.checkUniformWith i.hash i.binding i.pre i.limits i.records i.blobs i.hint -/
#guard_msgs (whitespace := lax) in
#check @Tests.Ix.Kernel.StatementLock.lock_checkUniformWith_noProofOfFalse
