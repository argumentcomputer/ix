import IxCC.Recheck.Run
import IxCC.Rt.View

/-!
# Executable front projections and views (`IxCC.Recheck.View`)

`Artifact.front`, `Front.tys`, `Front.view`, and `Front.treeView`, separated
from `IxCC.Recheck.Linked` and `IxCC.Recheck.Proof.Front` so executable shape
hooks do not import proof modules.
-/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Obs)

/-- The artifact's levels from the checked source to Lir. -/
def Artifact.front (a : Artifact) : Front :=
  { src := a.src, checked := a.checked, lam := a.lam, anf := a.anf, fir := a.fir, own := a.own, cfg := a.cfg
    lowered := a.lowered }

/-- The roots' readback types, by root index (`rootTy`, as `rootsOf`). -/
def Front.tys (f : Front) (r : Nat) : Option (Rt.Sig × Rt.FoTy) :=
  (f.src.roots[r]?).bind fun p => rootTy f.src f.cfg p.2

/-- The view of the front half's results: by tag at the roots' readback
types (`Rt.viewOf`). -/
def Front.view (f : Front) : Nat → Option Obs → Option (Option Obs) := Rt.viewOf f.cfg.ctors f.tys

/-- The tree view of the front half's results: by constructor tag across
recursive first-order constructor trees at the roots' readback types
(`Rt.treeViewOf`). -/
def Front.treeView (f : Front) : Nat → Option Obs → Option (Option Obs) :=
  Rt.treeViewOf f.cfg.ctors f.tys

end IxCC.Recheck
