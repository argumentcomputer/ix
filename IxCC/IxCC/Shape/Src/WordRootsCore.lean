import IxCC.Shape.Src.WordArgsCore
import IxCC.Shape.Src.TreeCore

/-!
# Executable root checks at word parameters (`IxCC.Shape.Src.WordRootsCore`)

Executable checks (`wordsOkB`, `natRootOkW`, `rcEnumRootOkW`, `treeRootOkOnW`, `rcDataRootOkW`),
separated from soundness proofs (`IxCC.Shape.Src.WordRoots`) so production binaries do not import
`IxCC.Shape.Src.CheckT` or `IxCC.Shape.Src.WordArgs`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Shape (Shape arrows)

/-- Every width among the kinds has the certificate's tower entry. -/
def wordsOkB (sc : Cert) (ts : List (Option Width)) : Bool :=
  ts.all fun t => t.all fun w => (sc.sig.words w).isSome

/-- **A `Nat`-result root at word-or-`Nat` parameters**: `natRootOk` at `paramShapes ts`. -/
def natRootOkW (src : Src.Program) (sc : Cert) (r : Nat) (ts : List (Option Width)) : Bool :=
  match src.roots[r]? with
  | some (_, c) =>
    decide ((c, ([] : Levels), arrows (paramShapes ts) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src c = some .nat)
  | none => false

/-- **An enumeration root at word-or-`Nat` parameters**: `rcEnumRootOk` at `paramShapes ts`. -/
def rcEnumRootOkW (f : Recheck.RcReplay.Front) (sc : Cert) (r : Nat) (ts : List (Option Width)) :
    Bool :=
  match f.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (paramShapes ts) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- **A tree root at word-or-`Nat` parameters**: `treeRootOkOn` at `paramShapes ts`. -/
def treeRootOkOnW (src : Src.Program) (checked : Src.Relevance.Checked) (T : List Lam.CtorInfo)
    (tys : Nat → Option (Rt.Sig × Rt.FoTy)) (sc : Cert) (m : List (Nat × Nat)) (r : Nat)
    (ts : List (Option Width)) : Bool :=
  match src.roots[r]?, tys r with
  | some (_, c), some (G, ty) =>
    sc.insts.any fun e =>
      decide (e.1 = c) && decide (e.2.1 = ([] : Levels)) &&
      decide (e.2.2 = arrows (paramShapes ts) (resAfter ts.length e.2.2)) &&
      readsOk src (IxCC.Lam.Erase.Input.ofProgram src checked) sc.datas m
        (resAfter ts.length e.2.2) ty &&
      mapReads src (IxCC.Lam.Erase.Input.ofProgram src checked) T G sc.datas m
  | _, _ => false

/-- **A root of the plain-RC shape checkers at word-or-`Nat` parameters**: every listed width
has its tower entry, and root `r` is a `Nat`, enumeration or tree root at `paramShapes ts`. -/
def rcDataRootOkW (f : Recheck.RcReplay.Front) (sc : Cert) (r : Nat) (ts : List (Option Width)) :
    Bool :=
  wordsOkB sc ts &&
    (natRootOkW f.src sc r ts || rcEnumRootOkW f sc r ts ||
      treeRootOkOnW f.src f.checked f.anf.ctors f.tys sc
        (treeMapOn f.src f.checked f.anf.ctors f.tys sc r ts.length) r ts)

end IxCC.SrcShape
