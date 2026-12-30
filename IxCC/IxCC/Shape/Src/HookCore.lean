import IxCC.Shape.Src.CheckCore
import IxCC.Recheck.View
import IxCC.Recheck.Rc.Replay
import IxCC.Lam.Erase.Proof.Correct

/-!
# Executable core of the recheck shape hooks (`IxCC.Shape.Src.HookCore`)

Executable root checks (`natRootOk`, `natRootMiss`, `rootsOk`, `enumRootOk`, `rootOk`,
`frontRootsOk`, `Refusal`, `checkShaped`, `runShaped`, `rcRunShaped`, `structRootOk`,
`structRootsOk`), separated from soundness proofs (`IxCC.Shape.Src.Hook`) so production binaries
do not import `IxCC.Shape.Src.Judgment` or `IxCC.Exe.Plain.Exe`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Shape (Shape arrows)

/-- **A `Nat` root of the certificate**: root `r` has the instance of `n` `Nat`
parameters and a `Nat` result, and its declared result type is `Nat`. -/
def natRootOk (src : Src.Program) (sc : Cert) (r n : Nat) : Bool :=
  match src.roots[r]? with
  | some (_, c) =>
    decide ((c, ([] : Levels), arrows (List.replicate n .nat) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src c = some .nat)
  | none => false

/-- Diagnostic text for a refused `natRootOk src sc r n`: which conjunct failed. Not read by
any check. -/
def natRootMiss (src : Src.Program) (sc : Cert) (r n : Nat) : String :=
  match src.roots[r]? with
  | none => s!"there is no root {r}"
  | some (_, c) =>
    if Recheck.resultTy src c != some .nat then
      "its declared result type is not Nat"
    else
      match (sc.insts.filter (·.1 == c)).length with
      | 0 => "the shape producer proposed no instance for it"
      | k => s!"the shape producer proposed {k} instance(s) for it, none at {n} Nat parameters"

/-- Each root from `r` on is a `Nat` root at its stated parameter count. -/
def rootsOk (src : Src.Program) (sc : Cert) : Nat → List Nat → Bool
  | _, [] => true
  | r, n :: rest => natRootOk src sc r n && rootsOk src sc (r + 1) rest

/-- **An enumeration root of the certificate, on a front**: root `r` has the instance of
`n` `Nat` parameters and a result that is an enumeration of the certificate, none of
whose constructors has a universe parameter and each of which the root's view reads
back (finitely many evaluations of the view). -/
def enumRootOk (f : Recheck.Front) (sc : Cert) (r n : Nat) : Bool :=
  match f.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (List.replicate n .nat) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- A root the corollaries read: a `Nat` root or an enumeration root. -/
def rootOk (f : Recheck.Front) (sc : Cert) (r n : Nat) : Bool :=
  natRootOk f.src sc r n || enumRootOk f sc r n

/-- Each root from `r` on is a `Nat` or enumeration root at its stated parameter count. -/
def frontRootsOk (f : Recheck.Front) (sc : Cert) : Nat → List Nat → Bool
  | _, [] => true
  | r, n :: rest => rootOk f sc r n && frontRootsOk f sc (r + 1) rest

/-- What the shaped recheck path refuses with. -/
inductive Refusal where
  /-- the recheck path declined or rejected the program -/
  | recheck (e : Recheck.Err)
  /-- the shape certificate does not check, or a root is not a `Nat` root of its stated
  parameter count -/
  | shape

/-- **The shape check on an artifact the recheck path made**: the certificate checks on
its checked source, and each root is a `Nat` or enumeration root at its stated parameter
count. This is what `compile` calls, having run the replay itself. -/
def checkShaped (a : Recheck.Artifact) (sc : Cert) (arities : List Nat) : Bool :=
  certOk a.src sc && frontRootsOk a.front sc 0 arities

/-- **The recheck path with the shape check.** `arities` states, root by root from root
0, how many `Nat` parameters the root takes; each must be a `Nat` root or an enumeration
root (`rootOk`). The shape certificate `sc` is only checked. -/
def runShaped (cfg : Recheck.Config) (P : Src.Program) (c : Recheck.Cert) (sc : Cert)
    (arities : List Nat) : Except Refusal Recheck.Artifact :=
  match Recheck.run cfg P c with
  | .error e => .error (.recheck e)
  | .ok a =>
    if certOk a.src sc && frontRootsOk a.front sc 0 arities then .ok a else .error .shape

/-- **The reference-counted recheck path with the shape check.** As `runShaped`. -/
def rcRunShaped (cfg : Recheck.Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) (sc : Cert)
    (arities : List Nat) : Except Refusal Recheck.RcReplay.Artifact :=
  match Recheck.RcReplay.runUnified cfg P c with
  | .error e => .error (.recheck e)
  | .ok a =>
    if certOk a.front.src sc && rootsOk a.front.src sc 0 arities then .ok a else .error .shape

/-- **A structured root of the certificate**: root `r` resolves to some constant `c`
that has the instance `arrows argTys retTy` at no universe levels in `sc.insts`. -/
def structRootOk (src : Src.Program) (sc : Cert) (r : Nat) (argTys : List Shape)
    (retTy : Shape) : Bool :=
  match src.roots[r]? with
  | some (_, c) => decide ((c, ([] : Levels), arrows argTys retTy) ∈ sc.insts)
  | none => false

/-- Each root from `r` on is a structured root at its stated argument and result shapes. -/
def structRootsOk (src : Src.Program) (sc : Cert) : Nat → List (List Shape × Shape) → Bool
  | _, [] => true
  | r, (argTys, retTy) :: rest =>
    structRootOk src sc r argTys retTy && structRootsOk src sc (r + 1) rest

end IxCC.SrcShape
