import IxCC.Rt.Readback
import IxCC.Fir.Syntax

/-!
# Executable source-observation views at readback types (`IxCC.Rt.View`)

`tagify`, `viewOf`, `treeTagify`, `treeTagifyList`, and `treeViewOf`, separated
from `IxCC.Rt.Proof.Lang` so production binaries and executable shape hooks do
not import runtime simulation proofs.
-/

set_option autoImplicit false

namespace IxCC.Rt

open IxCC.Sem (Obs)

/-- A source observation at a readback type, as the runtime reads it back:
a `Nat`, or a constructor without fields whose table tag the signature lists
without fields (`none` otherwise: Phase 1 reads back nothing else). -/
def tagify (T : List Lam.CtorInfo) (sig : Sig) : FoTy → Obs → Option Obs
  | .nat, .nat n => some (.nat n)
  | .ind i, .ctor cid [] =>
    match Fir.CtorInfo.ofKey T (.src cid) with
    | some c => if sig.ctor? i c.tag = some [] then some (.ctor c.tag []) else none
    | none => none
  | _, _ => none

/-- The view of the front half: at a root with a readback type, the source
observation relabelled by `tagify` (a result it rejects is stuck); at a root
without one, nothing. -/
def viewOf (T : List Lam.CtorInfo) (tys : Nat → Option (Sig × FoTy)) (r : Nat) (o : Option Obs) :
    Option (Option Obs) :=
  match tys r with
  | none => some none
  | some (sig, ty) => (o.bind (tagify T sig ty)).map some

mutual

/-- A first-order source observation tree at a readback type, relabelled by
constructor tag: a `Nat`, or a constructor whose table entry and signature
field types recursively relabel its fields. -/
def treeTagify (T : List Lam.CtorInfo) (sig : Sig) : FoTy → Obs → Option Obs
  | .nat, .nat n => some (.nat n)
  | .ind i, .ctor cid fs =>
    match Fir.CtorInfo.ofKey T (.src cid) with
    | some c =>
      match sig.ctor? i c.tag with
      | some tys => (treeTagifyList T sig tys fs).map (.ctor c.tag)
      | none => none
    | none => none
  | _, _ => none

/-- Recursive field-list relabelling for `treeTagify`. -/
def treeTagifyList (T : List Lam.CtorInfo) (sig : Sig) : List FoTy → List Obs → Option (List Obs)
  | [], [] => some []
  | ty :: tys, o :: os =>
    match treeTagify T sig ty o, treeTagifyList T sig tys os with
    | some o', some os' => some (o' :: os')
    | _, _ => none
  | _, _ => none

end

/-- The tree view of the front half: at a root with a readback type, the
source observation tree relabelled by `treeTagify` (a result it rejects is
stuck); at a root without one, nothing. -/
def treeViewOf (T : List Lam.CtorInfo) (tys : Nat → Option (Sig × FoTy)) (r : Nat) (o : Option Obs) :
    Option (Option Obs) :=
  match tys r with
  | none => some none
  | some (sig, ty) => (o.bind (treeTagify T sig ty)).map some

end IxCC.Rt
