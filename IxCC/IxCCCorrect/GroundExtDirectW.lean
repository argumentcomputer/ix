import IxCCCorrect.GroundExtDirect
import IxCCCorrect.GroundExtResW
import IxCC.Compile.WordArgs
import IxCC.Shape.Src.WordRoots

/-!
# Direct data-result object theorems at word parameters (`IxCCCorrect.GroundExtDirectW`)

`checkGroundReplayExt_direct` for a root whose parameters are `Nat`s or words. The machine
arguments are numbers, one per parameter, each passed as a full 64-bit argument word. SrcEval runs
on `argValsW` (the literal for a `Nat`, the canonical tower for a word) and the kernel application
is to `argKE` (the literal for a `Nat`, the width's `ofNat` of the literal for a word). The
conclusions hold for numbers that fit their widths (`ArgsFitW`: below `2^w` as a whole 64-bit
word); on other inputs nothing is claimed.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels Width)
open IxCC.Grounding
open IxCC.Shape (arrows)
open IxCC.Lam.Erase.Proof (argValsW ArgsFitW)

universe w

namespace ExtDirectW

/-- `ExtShape.dataRes_reads` at word-or-`Nat` parameters. -/
theorem dataRes_readsW {src : Program} {sc : SrcShape.Cert} {sch : ExtSchemaP} {res : FoTyExtP}
    {ts : List (Option Width)} (hc : SrcShape.certOk src sc = true)
    (h : dataResShapeBW src sc res ts = true)
    (hwd : ∀ w, some w ∈ ts → (sc.sig.words w).isSome) {target : Ixon.Address} {root : CId}
    (hr : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch) (κ : CId → KKey)
    (ns : List Nat) (hns : ns.length = ts.length) (hfit : ArgsFitW ts ns) {k : Nat} {sv : Value}
    (hrun : IxCC.Src.run src k root (argValsW src ts ns) = .ok sv) :
    ∃ eo, foValExtRPB src sch κ res sv eo = true := by
  unfold dataResShapeBW at h
  rw [hr] at h
  simp only [hsch] at h
  obtain ⟨⟨c, ls, σ⟩, hmem, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨rfl, rfl⟩, hσ⟩, hres⟩ := he
  have hinst : sc.sig.inst c [] (arrows (SrcShape.paramShapes ts)
      (SrcShape.resAfter ts.length σ)) := by
    show (c, [], _) ∈ sc.insts
    rw [← hσ]
    exact hmem
  have hsig := SrcShape.sigOk_of_cert hc
  rcases SrcShape.run_ok_vals hsig _ _ (SrcShape.valsOk_argValsW hsig ts ns hns hwd hfit) hinst k
    with ht | ⟨v, hv, hok⟩
  · rw [hrun] at ht; cases ht
  · rw [hrun] at hv
    cases hv
    exact ExtShape.foValExtRPB_exists hres hok

/-- `ExtDirect.read_of_parts` at word-or-`Nat` parameters. -/
theorem read_of_partsW {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {checked : Src.Relevance.Checked} {T : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {sch : ExtSchemaP}
    {κ : CId → KKey} {res : FoTyExtP} {ts : List (Option Width)} {target : Ixon.Address}
    {root : CId}
    (hc : SrcShape.certOk src sc = true) (hw : dataResShapeBW src sc res ts = true)
    (hwd : ∀ w, some w ∈ ts → (sc.sig.words w).isSome)
    (hroot : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch)
    (hR : extReadOkB (Lam.Erase.Input.ofProgram src checked) T src (tys 0) res = true)
    {ns : List Nat} (hns : ns.length = ts.length) (hfit : ArgsFitW ts ns)
    (hu : ∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram src checked).wordUnboxAtB w = true)
    {k : Nat} {sv : Value} {w : Option Sem.Obs}
    (hsv : IxCC.Src.run src k root (argValsW src ts ns) = .ok sv)
    (hview : Recheck.RcReplay.treeViewOf T tys 0 ((Lam.Erase.eraseVal
      (Lam.Erase.Input.ofProgram src checked) sv).bind Lam.Erase.Proof.obsV) = some w)
    (happ : ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
      Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X)
    (hden : ∀ (M : Model V env) {es : List KExpr} {eo : KExpr},
      foArgsExtPB src sch κ (ts.map paramTy) (argValsW src ts ns) es = true →
      foValExtRPB src sch κ res sv eo = true →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
        Denotes M.cval env φ ρ eo X) :
    ∃ o eo, w = some o ∧
      kreadExt (Lam.Erase.Input.ofProgram src checked) T src sch κ res o = some eo ∧
      ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
        Denotes M.cval env φ ρ eo X := by
  obtain ⟨eo, hO⟩ := dataRes_readsW hc hw hwd hroot hsch κ ns hns hfit hsv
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
      have hA := foArgsExtPB_argValsW src checked sch κ ts ns hns hfit hu
      obtain ⟨X, hX⟩ := happ M φ ρ
      exact ⟨X, hX, hden M hA hO φ ρ X hX⟩

end ExtDirectW


end IxCC.Correct
