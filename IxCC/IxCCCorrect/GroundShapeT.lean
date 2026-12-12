import IxCCCorrect.GroundShape
import IxCC.Shape.Src.CheckT

/-!
# Canonical results from the shape decision with arrays (`IxCCCorrect.GroundShapeT`)

`returnsCanon_of_shape` (`IxCCCorrect.GroundShape`) with `SrcShape.certOkT` (arrays and the limb
components; `IxCC.Shape.Src.CheckT`) in place of `certOk`: whatever SrcEval **returns** at root 0 on
literals is a canonical form of the root's first-order result type. A trap is not a return, so the
statement is the same as with `certOk`; what `certOkT` does not exclude is a trap, which
`IxCC.Exe.Plain.Trap` reports. This module imports `IxCCCorrect.GroundShape` and nothing of the
verifier, so the verifier's integration can import it.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value CId Program Levels)
open IxCC.Grounding (FoTy)

/-- **SrcEval returns canonical forms, from the shape decision with arrays.** A certificate that
passes `certOkT` and lists root 0's instance at its result type (`shapeRootB`, unchanged): whatever
SrcEval returns at root 0 on literals is a literal (at `Nat`) or a field-less value of a constructor
the program declares for the result enumeration (`run_okT`, `ValOkT.nat_inv`, `ValOkT.enum_inv`,
`SigOkT.enums`). -/
theorem returnsCanon_of_shapeT {src : Program} {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT src sc = true) {addr : Ixon.Address} {root : CId} {res : FoTy}
    (hroot : src.roots.head? = some (addr, root)) (hres : resTy src root = some res)
    {ns : List Nat} (hs : shapeRootB src sc root ns.length res = true) :
    ReturnsCanon src ns := by
  intro addr' root' k v hroot' hrun
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  rw [hrr] at hrun ⊢
  have hsig := SrcShape.sigOkT_of_certT hc
  refine ⟨res, hres, ?_⟩
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases SrcShape.run_okT hsig ns hs.1 k with h | h | ⟨w, h, hw⟩
    · rw [hrun] at h
      cases h
    · rw [hrun] at h
      cases h
    · rw [hrun] at h
      cases h
      exact hw.nat_inv
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases SrcShape.run_okT hsig ns hs.1 k with h | h | ⟨w, h, hw⟩
    · rw [hrun] at h
      cases h
    · rw [hrun] at h
      cases h
    · rw [hrun] at h
      cases h
      obtain ⟨c, ls, cs, rfl, hI, hcm⟩ := hw.enum_inv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs hI i c hi
      exact ⟨c, ls, [], s, lv, i, ty, rfl, hd⟩

end IxCC.Correct

/-! ## Axiom fence (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.returnsCanon_of_shapeT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.returnsCanon_of_shapeT
