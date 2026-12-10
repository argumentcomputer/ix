import IxCCCorrect.GroundExtDirectW
import IxCC.Exe.CertShapedW

/-!
# Direct data-result object theorems at word parameters, artifact routes
(`IxCCCorrect.GroundExtDirectArtW`)

`checkArtifactGroundedExt_rc_direct` (`--equations`) and `checkArtifactGroundedExt_rcOpt_direct`
(`--opt`) for a root whose parameters are `Nat`s or words, with the conclusion of
`checkGroundReplayExtW_direct`: on numbers that fit their widths (`ArgsFitW`), every value the
linked object returns reads back as a kernel term denoting the root applied to `argKE`, and the
object goes wrong at no clock. Both routes share `ExtDirectW.direct_of_refines`, which takes the
front's refinement into the linked object at the word-parameter source.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels Width)
open IxCC.Grounding
open IxCC.Lam.Erase.Proof (argValsW ArgsFitW)

universe w

namespace ExtDirectW

/-- The composed conclusion on a reference-counted front `f` and a linked object `obj` that
refines `f`'s source at the parameter kinds `ts` (given that erasure unboxes every listed
width): from the shape facts `certOk`/`rcDataRootOkW`/`dataResShapeBW` and the gate
`groundCheckExtResRW` on `f`'s source. -/
theorem direct_of_refines {V : Type w} [Ix.Kernel.SetTheory V] {kern : Src.KernelFront.Kernel}
    {f : Recheck.RcReplay.Front} {ann : Src.Relevance.Ann} {ts : List (Option Width)}
    {target : Ixon.Address} {sig : List FoTyExtP × FoTyExtP} {sc : SrcShape.Cert}
    (hg : groundCheckExtResRW kern f.src ann ts target
      (Lam.Erase.Input.ofProgram f.src f.checked) f.anf.ctors (f.tys 0) = .ok sig)
    (hc : SrcShape.certOk f.src sc = true) (hrw : SrcShape.rcDataRootOkW f sc 0 ts = true)
    (hw : dataResShapeBW f.src sc sig.2 ts = true)
    {obj : X86.Linked} {Cov : Nat × List Nat → Prop}
    (href : (∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram f.src f.checked).wordUnboxAtB w = true) →
      Sem.RefinesOn Cov (SrcShape.rcSourceW f ts) obj) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      f.src.roots.head? = some (target, root) ∧
      keyOf kern.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → Cov (0, ns) →
        (∀ k w, Sem.Lang.run obj (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram f.src f.checked) f.anf.ctors
              f.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V kern.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval kern.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval kern.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run obj (0, ns) k).GoesWrong) := by
  obtain ⟨hg', hR, hu⟩ := groundCheckExtResRW_ok hg
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hden⟩ :=
    groundCheckExtResW_sound (V := V) hg'
  rw [hargs] at hden
  have hwd : ∀ w, some w ∈ ts → (sc.sig.words w).isSome := by
    unfold SrcShape.rcDataRootOkW at hrw
    rw [Bool.and_eq_true] at hrw
    exact SrcShape.wordsOkB_spec hrw.1
  have hr := href hu
  have hr0 : f.src.roots[0]? = some (target, root) := by
    cases hl : f.src.roots with
    | nil => rw [hl] at hroot; cases hroot
    | cons x xs => rw [hl] at hroot; simpa using hroot
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hfit hi => ?_⟩
  have hnw := SrcShape.rc_neverWrong_of_dataRootW hc ns hns hfit hrw
  refine ⟨fun k w hw' => ?_, fun k => hr.safe hi (fun k' wrong => hnw k' wrong) k⟩
  rcases hr.backward hi hw' with ⟨k', o', hsrc, same⟩ | ⟨k', stuck⟩
  · obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok hsrc
    change Lam.Erase.Proof.srcRunW ⟨f.src, f.checked, fun _ => ts⟩ (0, ns) k' = .ok v at hv
    unfold Lam.Erase.Proof.srcRunW at hv
    rw [hr0] at hv
    dsimp only at hv
    cases hsv : IxCC.Src.run f.src k' root (argValsW f.src ts ns) with
    | ok sv =>
      rw [hsv] at hv
      cases hv
      exact read_of_partsW hc hw hwd hroot hsch hR hns hfit hu hsv
        (hview.trans (congrArg some same)) (fun M φ ρ => happ M ns hfit φ ρ)
        (fun M {_} {_} hA hO => hden M hA hsv hO)
    | stuck => rw [hsv] at hv; cases hv
    | trap => rw [hsv] at hv; cases hv
    | timeout => rw [hsv] at hv; cases hv
    | resource r => rw [hsv] at hv; cases hv
  · exact (hnw k' (by rw [stuck]; trivial)).elim

end ExtDirectW

/-- **A data-result object at word-or-`Nat` parameters, read directly, artifact path** (plain
RC without `--opt`, under `--equations`): the conclusion of `checkGroundReplayExtW_direct`, from
`checkArtifactShapeW`, `checkArtifactGroundedExtW` and `dataResShapeBW` on the replayed
artifact at the parameter kinds `ts`. -/
theorem checkArtifactGroundedExtW_rc_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {art : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok art)
    {ts : List (Option Width)} {sc : SrcShape.Cert}
    (hs : Exe.Cert.checkArtifactShapeW ts art = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {rcert : Recheck.RouteCert}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedExtW inp target ts rcert art = .ok sig)
    (hw : dataResShapeBW art.src sc sig.2 ts = true)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      rc.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → rc.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (rc.linked D) (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) rc.front.anf.ctors
              rc.front.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (rc.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨hsrc, hchk, hanf, hcfg⟩ := Exe.Cert.rcToRecheck_fields hto
  obtain ⟨ann, hg'⟩ := Exe.Cert.checkArtifactGroundedExtW_ok hg
  have e : rc.front.tys = SrcShape.artTys art := by
    funext r
    simp only [Recheck.RcReplay.Front.tys, SrcShape.artTys, hsrc, hcfg]
  rw [← e, ← hsrc, ← hchk, ← hanf] at hg'
  obtain ⟨hc, hra⟩ := Exe.Cert.checkArtifactShapeW_checks hs
  rw [← hsrc] at hc hw
  obtain ⟨_, ⟨_, erased⟩, _⟩ :=
    Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts hrun).1
  exact ExtDirectW.direct_of_refines hg' hc
    (SrcShape.rcDataRootOkW_of_art hsrc hchk hanf hcfg hra) hw
    (fun hu => Recheck.RcReplay.object_refinesUnified_of hrun D hD _
      (Lam.Erase.Proof.erase_refinesW erased (fun _ => ts)
        (fun _ w hw => Lam.Erase.Proof.wordUnboxAt_of_B (hu w hw))))

/-- **A data-result object at word-or-`Nat` parameters, read directly, `--opt`** (plain RC):
the conclusion of `checkGroundReplayExtW_direct` for the optimized object, from
`checkArtifactShapeW`, `checkArtifactGroundedExtW` and `dataResShapeBW` on the optimized
replay's artifact at the parameter kinds `ts`. -/
theorem checkArtifactGroundedExtW_rcOpt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.OptReplay.RcOptReplayCert}
    {a : Recheck.OptReplay.RcOptArtifact} (hrun : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {ts : List (Option Width)} {sc : SrcShape.Cert}
    (hs : Exe.Cert.checkArtifactShapeW ts a.toRecheckArtifact = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {rcert : Recheck.RouteCert}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedExtW inp target ts rcert a.toRecheckArtifact = .ok sig)
    (hw : dataResShapeBW a.toRecheckArtifact.src sc sig.2 ts = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → a.front.Covered c.rc (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.front.src a.front.checked) a.front.anf.ctors
              a.front.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨ann, hg'⟩ := Exe.Cert.checkArtifactGroundedExtW_ok hg
  obtain ⟨hc, hra⟩ := Exe.Cert.checkArtifactShapeW_checks hs
  obtain ⟨_, ⟨_, erased⟩, _⟩ :=
    Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts hrun).1
  exact ExtDirectW.direct_of_refines (f := a.front) hg' hc
    (SrcShape.rcDataRootOkW_of_art rfl rfl rfl rfl hra) hw
    (fun hu => Recheck.OptReplay.runOpt_rc_refines_of hrun D hD _
      (Lam.Erase.Proof.erase_refinesW erased (fun _ => ts)
        (fun _ w hw => Lam.Erase.Proof.wordUnboxAt_of_B (hu w hw))))

end IxCC.Correct
