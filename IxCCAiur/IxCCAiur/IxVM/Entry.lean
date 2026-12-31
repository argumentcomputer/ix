import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCK.Kernel.Checker

/-! # Single-Source `IxCK` → `IxVM::verify_claim` Entrypoint (`IxCCAiur.IxVM.Entry`)

Pure, Mathlib-free Lean 4 entrypoint invoking the **unmodified** certified kernel
(`Ix.Kernel.checkDeclsPure` and `Ix.Kernel.TypeChecker` core) under the exact
16-field `IxVM::verify_claim` public ABI (`d0 .. d15 : Nat`, all 16 little-endian
32-bit words of the B2M16 claim digest). The two diagnostic slices retain their
independent eight-word test inputs.

## Architecture
* Imports ONLY `IxCCAiur.IxVM.Wire` and `IxCK.Kernel.Checker` (zero
  `Ix.Compile.CircuitContract`, zero `Aiur`, zero `Mathlib`, zero `IxCC`, zero
  `IxCK.Kernel.Cached.*`, zero `IxCK.Kernel.Model.*`).
* Circuit scheduling directives (`@[circuit_inline]`, `@[circuit_noinline]`,
  `@[circuit_intrinsic ...]`) live in the sidecar `IxCCAiur/IxCCAiur/IxVM/Schedule.lean`,
  guaranteeing **0 Ixon content-address mutation** relative to this file.
* `entryCheckSlice` runs unmodified `Ix.Kernel.checkDeclsPure .verified
  (Ix.Kernel.fueledOps .verified sliceFuel) [] (buildSliceDecls d0..d7)` and
  returns `1` iff the kernel accepts (`0` otherwise), composing directly in
  `IxCCAiur.IxVM.Soundness` with `Ix.Kernel.Cached.AcceptsRef.{strongModel,
  model_values, no_proof_of_False}`.
* `entryCheckCoreSlice` runs unmodified `Ix.Kernel.{annotateCore, inferTypeCore,
  ensureSortCore, isDefEqCore}` directly on the same polymorphic identity slice
  (smaller closure without `checkDecl`'s inductive/evidence dispatch) as an
  additional diagnostic target. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.Entry

open Ix.Kernel
open IxCCAiur.IxVM.Wire

/-- Default pure-kernel fuel for diagnostic slice verification. -/
def sliceFuel : Nat := 64

/-- Universe-polymorphic identity type `∀ (α : Sort (u + 1)), α → α` at `u = 0`. -/
def polyIdType : Expr .anon :=
  let sortU1 : Expr .anon := .sort (.succ (.param 0))
  .forallE sortU1 (.forallE (.bvar 0) (.bvar 1) .leanNever) .leanNever

/-- Valid universe-polymorphic identity term `fun (α : Sort (u + 1)) (x : α) => x`. -/
def polyIdVal : Expr .anon :=
  let sortU1 : Expr .anon := .sort (.succ (.param 0))
  .lam sortU1 (.lam (.bvar 0) (.bvar 0) .leanNever) .leanNever

/-- Ill-typed negative-control term `fun (α : Sort (u + 1)) (_ : α) => α`. -/
def polyIdBadVal : Expr .anon :=
  let sortU1 : Expr .anon := .sort (.succ (.param 0))
  .lam sortU1 (.lam (.bvar 0) (.bvar 1) .leanNever) .leanNever

/-- Construct the diagnostic declaration slice keyed by the 8 digest words:
* `d0 = 1`: valid universe-polymorphic identity definition (`id.{u} : ∀ α, α → α`).
* `d0 = 2`: pinned `False` basis block + valid theorem `False → False`.
* `d0 = 3`: negative control — pinned `False` basis block + ill-typed proof of `False`.
* otherwise (`d0 = 0`, ...): negative control — ill-typed polymorphic definition. -/
def buildSliceDecls (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : List (Declaration .anon) :=
  let key : Key .anon := .id (addressOfWords d0 d1 d2 d3 d4 d5 d6 d7)
  if d0 == 1 then
    [.defnDecl ⟨key, [0], polyIdType⟩ polyIdVal (.regular 1)]
  else if d0 == 2 then
    let falseTy : Expr .anon := .const falseName []
    let impFalse : Expr .anon := .forallE falseTy falseTy .leanNever
    let idFalse : Expr .anon := .lam falseTy (.bvar 0) .leanNever
    [.basisDecl .falseK, .thmDecl ⟨key, [], impFalse⟩ idFalse]
  else if d0 == 3 then
    [.basisDecl .falseK, .thmDecl ⟨key, [], .const falseName []⟩ (.sort .zero)]
  else
    [.defnDecl ⟨key, [0], polyIdType⟩ polyIdBadVal (.regular 1)]

/-- **Full-kernel diagnostic slice entrypoint**:
runs the certified kernel `Ix.Kernel.checkDeclsPure` in `.verified`
mode on `buildSliceDecls d0..d7`. Returns `1` iff accepted, `0` otherwise. -/
def entryCheckSlice (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let ds := buildSliceDecls d0 d1 d2 d3 d4 d5 d6 d7
  match checkDeclsPure .verified (fueledOps .verified sliceFuel) [] ds with
  | .ok _ => 1
  | .error _ => 0

/-- **Pure typing-core micro-slice**:
runs `annotateCore` + `inferTypeCore` + `ensureSortCore` + `isDefEqCore`
directly on the polymorphic identity slice (`d0 = 1` valid, else ill-typed). -/
def entryCheckCoreSlice (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Nat :=
  let _ := d1 + d2 + d3 + d4 + d5 + d6 + d7
  let val : Expr .anon := if d0 == 1 then polyIdVal else polyIdBadVal
  let env : Env .anon := Env.empty
  match annotateCore .verified env sliceFuel 0 polyIdType with
  | .error _ => 0
  | .ok tyA =>
    match inferTypeCore .verified env sliceFuel 0 tyA with
    | .error _ => 0
    | .ok stype =>
      match ensureSortCore .verified env sliceFuel 0 stype with
      | .error _ => 0
      | .ok _ =>
        match annotateCore .verified env sliceFuel 0 val with
        | .error _ => 0
        | .ok valA =>
          match inferTypeCore .verified env sliceFuel 0 valA with
          | .error _ => 0
          | .ok vtype =>
            match isDefEqCore .verified env sliceFuel 0 vtype tyA with
            | .ok true => 1
            | _ => 0

/-- **Unified pure `VerifyParams` entrypoint (`IxCCAiur.IxVM.verify`)**:
re-exports the IO-placeholder-free, pure-B2M16 verifier over explicit `VerifyParams`
paired with `ParamsEntrySound.paramsEntryFn` for `IxVM::verify_claim` compilation. -/
def verifyPure (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat) : Nat :=
  IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15

/-! ## Pure `#guard` Equivalence & Negative-Control Tests -/

#guard entryCheckSlice 1 0 0 0 0 0 0 0 == 1
#guard entryCheckSlice 2 0 0 0 0 0 0 0 == 1
#guard entryCheckSlice 3 0 0 0 0 0 0 0 == 0
#guard entryCheckSlice 0 0 0 0 0 0 0 0 == 0

#guard entryCheckCoreSlice 1 0 0 0 0 0 0 0 == 1
#guard entryCheckCoreSlice 0 0 0 0 0 0 0 0 == 0

#guard verifyPure default 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 == 0
#guard
  let claim : ByteList := .cons 9 .nil
  let d := IxCCAiur.IxVM.b2m16PureAddr64 claim
  verifyPure { claim } d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
    d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 == 0

-- Authentication is independent of the subsequent header and kernel checks.
#guard
  let p : VerifyParams := { claim := .cons 9 .nil }
  let d := b2m16PureAddr64 p.claim
  (p.index.readClaim d).isSome &&
    (p.index.readClaim { d with lo.w0 := d.lo.w0 ^^^ 1 }).isNone &&
    (p.index.readClaim { d with hi.w0 := d.hi.w0 ^^^ 1 }).isNone &&
    (p.index.readClaim { d with hi.w7 := d.hi.w7 ^^^ 1 }).isNone &&
    (p.index.readClaim { d with hi.w7 := d.hi.w7 + 2^32 }).isNone

end IxCCAiur.IxVM.Entry
