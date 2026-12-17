import IxCCCorrect.GroundExtRes
import IxCCCorrect.GroundArrayExt
import IxCCCorrect.ExtRead
import IxCCCorrect.ExtShape

/-!
# Direct data-result object theorems (`IxCCCorrect.GroundExtDirect`)

The data-result object theorems (`checkGroundReplayExt_object_sound` and the artifact-path ones)
conclude for a kernel reading `eo` of SrcEval's value with `foValExtRPB … sv eo = true`. Here
the reading is taken off what the object returns: when `dataResShapeB` holds of the shape
certificate the shape check produced, every value the object returns is `some o`, `kreadExt`
reads a kernel term `eo` off `o`, and in every model and at every level and variable assignment the
root applied to the inputs' literals and `eo` denote one and the same set (the form of
`SameDenotation`, which the scalar `Agrees` uses; `Denotes` is functional, so that set is the
denotation of each). The source value does not appear in the statements.

The proof composes the object theorem, lemma (i) (`ExtShape.dataRes_reads`: a reading of the
source value exists) and lemma (ii) (`ExtRead.kreadExt_of_view`: that reading is the one read
off the object's observation).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding

universe w

namespace ExtDirect

theorem foArgsExtPB_nat (p : Program) (sch : ExtSchemaP) (κ : CId → KKey) :
    ∀ ns : List Nat, foArgsExtPB p sch κ (List.replicate ns.length .nat) (ns.map .lit)
      (ns.map litE) = true
  | [] => rfl
  | n :: ns => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, foArgsExtPB, foValExtPB,
      decide_true, Bool.true_and]
    exact foArgsExtPB_nat p sch κ ns


/-- What the composed theorems conclude of one run, from the object theorem's conclusion for
that run, the reading facts and lemma (i)'s hypotheses. -/
theorem read_of_parts {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {checked : Src.Relevance.Checked} {T : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {sch : ExtSchemaP}
    {κ : CId → KKey} {res : FoTyExtP} {n : Nat} {target : Ixon.Address} {root : CId}
    (hc : SrcShape.certOk src sc = true) (hw : dataResShapeB src sc res n = true)
    (hroot : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch)
    (hR : extReadOkB (Lam.Erase.Input.ofProgram src checked) T src (tys 0) res = true)
    {ns : List Nat} (hns : ns.length = n) {k : Nat} {sv : Value} {w : Option Sem.Obs}
    (hsv : IxCC.Src.run src k root (ns.map .lit) = .ok sv)
    (hview : Recheck.RcReplay.treeViewOf T tys 0 ((Lam.Erase.eraseVal
      (Lam.Erase.Input.ofProgram src checked) sv).bind Lam.Erase.Proof.obsV) = some w)
    (happ : ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
      Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X)
    (hden : ∀ (M : Model V env) {es : List KExpr} {eo : KExpr},
      foArgsExtPB src sch κ (List.replicate n .nat) (ns.map .lit) es = true →
      foValExtRPB src sch κ res sv eo = true →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
        Denotes M.cval env φ ρ eo X) :
    ∃ o eo, w = some o ∧
      kreadExt (Lam.Erase.Input.ofProgram src checked) T src sch κ res o = some eo ∧
      ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ
          (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
        Denotes M.cval env φ ρ eo X := by
  obtain ⟨eo, hO⟩ := ExtShape.dataRes_reads hc hw hroot hsch κ ns hns hsv
  unfold extReadOkB at hR
  rw [hroot] at hR
  simp only [hsch, Bool.and_eq_true] at hR
  obtain ⟨hty, hF⟩ := hR
  obtain ⟨⟨G, ty⟩, hty⟩ := Option.isSome_iff_exists.1 hty
  unfold Recheck.RcReplay.treeViewOf at hview
  rw [hty] at hview
  cases hE : (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram src checked) sv).bind
      Lam.Erase.Proof.obsV with
  | none => rw [hE] at hview; simp at hview
  | some o =>
    rw [hE] at hview
    cases hW : IxCC.Rt.Rc.Procs.Readback.treeView T G ty o with
    | none => simp [hW] at hview
    | some w' =>
      simp only [Option.bind_some, hW, Option.map_some, Option.some.injEq] at hview
      subst hview
      refine ⟨w', eo, rfl, ExtRead.kreadExt_of_view hF hO hE hW, fun M φ ρ => ?_⟩
      have hA := foArgsExtPB_nat src sch κ ns
      rw [hns] at hA
      obtain ⟨X, hX⟩ := happ M φ ρ
      exact ⟨X, hX, hden M hA hO φ ρ X hX⟩

end ExtDirect

/-! ## The trap-allowing (array) route -/

namespace ExtDirect

/-- `read_of_parts` on the trap-allowing judgment, with the array route's kernel half. -/
theorem read_of_partsT {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {checked : Src.Relevance.Checked} {T : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {sch : ExtSchemaP}
    {κ : CId → KKey} {res : FoTyExtP} {n : Nat} {target : Ixon.Address} {root : CId}
    (hc : SrcShape.certOkT src sc = true) (hw : dataResShapeB src sc res n = true)
    (hroot : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch)
    (hR : extReadOkB (Lam.Erase.Input.ofProgram src checked) T src (tys 0) res = true)
    {ns : List Nat} (hns : ns.length = n) {k : Nat} {sv : Value} {w : Option Sem.Obs}
    (hsv : IxCC.Src.run src k root (ns.map .lit) = .ok sv)
    (hview : Recheck.RcReplay.treeViewOf T tys 0 ((Lam.Erase.eraseVal
      (Lam.Erase.Input.ofProgram src checked) sv).bind Lam.Erase.Proof.obsV) = some w)
    (hden : ∀ (M : Model V env) {eo : KExpr}, foValExtRPB src sch κ res sv eo = true →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))
          X ∧ Denotes M.cval env φ ρ eo X) :
    ∃ o eo, w = some o ∧
      kreadExt (Lam.Erase.Input.ofProgram src checked) T src sch κ res o = some eo ∧
      ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))
          X ∧ Denotes M.cval env φ ρ eo X := by
  obtain ⟨eo, hO⟩ := ExtShape.dataRes_readsT hc hw hroot hsch κ ns hns hsv
  unfold extReadOkB at hR
  rw [hroot] at hR
  simp only [hsch, Bool.and_eq_true] at hR
  obtain ⟨hty, hF⟩ := hR
  obtain ⟨⟨G, ty⟩, hty⟩ := Option.isSome_iff_exists.1 hty
  unfold Recheck.RcReplay.treeViewOf at hview
  rw [hty] at hview
  cases hE : (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram src checked) sv).bind
      Lam.Erase.Proof.obsV with
  | none => rw [hE] at hview; simp at hview
  | some o =>
    rw [hE] at hview
    cases hW : IxCC.Rt.Rc.Procs.Readback.treeView T G ty o with
    | none => simp [hW] at hview
    | some w' =>
      simp only [Option.bind_some, hW, Option.map_some, Option.some.injEq] at hview
      subst hview
      exact ⟨w', eo, rfl, ExtRead.kreadExt_of_view hF hO hE hW, fun M φ ρ => hden M hO φ ρ⟩

end ExtDirect


end IxCC.Correct
