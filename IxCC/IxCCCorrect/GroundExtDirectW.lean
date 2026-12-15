import IxCCCorrect.GroundExtDirect
import IxCCCorrect.GroundExtResW
import IxCC.Compile.WordArgs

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

/-- **A data-result object at word-or-`Nat` parameters, read directly** (plain RC,
`--no-opt`): the shape check `checkShapeRcW`, the data-result gate `checkGroundReplayExtW` and
`dataResShapeBW` accepted root 0 at the parameter kinds `ts` (`none` for `Nat`, `some w` for a
word of width `w`). On every covered input `ns` of one number per parameter, each word number
below `2^w` as a whole 64-bit argument (`ArgsFitW`), every value the linked object returns is an
observation `o`, `kreadExt` reads a kernel term `eo` off `o` at the grounded result type, and in
every kernel model `eo` and the root applied to `argKE` (a `Nat`'s literal, a word's
`ofNat` of its literal) denote one set; the object goes wrong at no clock. -/
theorem checkGroundReplayExtW_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {ts : List (Option Width)} {sc : SrcShape.Cert} (hs : Compile.checkShapeRcW a ts = .ok sc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {target : Ixon.Address}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayExtW inp (.plain c a art) ts target = .ok sig)
    (hw : dataResShapeBW a.front.src sc sig.2 ts = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → a.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.front.src a.front.checked) a.front.anf.ctors
              a.front.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  unfold Compile.checkGroundReplayExtW at hg
  dsimp only at hg
  obtain ⟨hg', hR, hu⟩ := groundCheckExtResRW_ok (mapError_eq_ok hg)
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hden⟩ :=
    groundCheckExtResW_sound (V := V) hg'
  rw [hargs] at hden
  obtain ⟨hc, hrw⟩ := Compile.checkShapeRcW_checks hs
  have hwd : ∀ w, some w ∈ ts → (sc.sig.words w).isSome := by
    unfold SrcShape.rcDataRootOkW at hrw
    rw [Bool.and_eq_true] at hrw
    exact SrcShape.wordsOkB_spec hrw.1
  obtain ⟨_, ⟨st, erased⟩, _⟩ :=
    Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts hrun).1
  have href := Recheck.RcReplay.object_refinesUnified_of hrun D hD _
    (Lam.Erase.Proof.erase_refinesW erased (fun _ => ts)
      (fun _ w hw => Lam.Erase.Proof.wordUnboxAt_of_B (hu w hw)))
  have hr0 : a.front.src.roots[0]? = some (target, root) := by
    cases hl : a.front.src.roots with
    | nil => rw [hl] at hroot; cases hroot
    | cons x xs => rw [hl] at hroot; simpa using hroot
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hfit hi => ?_⟩
  have hnw := SrcShape.rc_neverWrong_of_dataRootW hc ns hns hfit hrw
  refine ⟨fun k w hw' => ?_, fun k => href.safe hi (fun k' wrong => hnw k' wrong) k⟩
  rcases href.backward hi hw' with ⟨k', o', hsrc, same⟩ | ⟨k', stuck⟩
  · obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok hsrc
    change Lam.Erase.Proof.srcRunW ⟨a.front.src, a.front.checked, fun _ => ts⟩ (0, ns) k' =
      .ok v at hv
    unfold Lam.Erase.Proof.srcRunW at hv
    rw [hr0] at hv
    dsimp only at hv
    cases hsv : IxCC.Src.run a.front.src k' root (argValsW a.front.src ts ns) with
    | ok sv =>
      rw [hsv] at hv
      cases hv
      exact ExtDirectW.read_of_partsW hc hw hwd hroot hsch hR hns hfit hu hsv
        (hview.trans (congrArg some same)) (fun M φ ρ => happ M ns hfit φ ρ)
        (fun M {_} {_} hA hO => hden M hA hsv hO)
    | stuck => rw [hsv] at hv; cases hv
    | trap => rw [hsv] at hv; cases hv
    | timeout => rw [hsv] at hv; cases hv
    | resource r => rw [hsv] at hv; cases hv
  · exact (hnw k' (by unfold SrcShape.rcSourceW; rw [stuck]; trivial)).elim

end IxCC.Correct
