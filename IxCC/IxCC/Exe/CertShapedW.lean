import IxCC.Exe.CertShaped
import IxCC.Shape.Src.WordRoots
import IxCC.Ground.ExtResW

/-! # HOOK (a) and HOOK (b) at word parameters on a replayed `Recheck.Artifact`

`checkArtifactShape` and `checkArtifactGroundedExt` (plain-RC objects, the artifact routes
`--opt` and `--equations`) with root 0's parameter kinds `ts` (`none` for `Nat`, `some w` for a
word of width `w`) in place of `n` `Nat` parameters: `SrcShape.artDataRootOkW` is
`rcDataRootOkW` read through the view the artifact's front would have, and the gate is
`IxCC.Correct.groundCheckExtResRW`. The kinds are untrusted: both checks validate them. -/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Shape (arrows)

/-- `rcEnumRootOkW` on a replayed `Recheck.Artifact`, reading through the view its front would
have (`Recheck.RcReplay.treeViewOf` over the Anf constructors and `artTys`). -/
def artEnumRootOkW (a : Recheck.Artifact) (sc : Cert) (r : Nat) (ts : List (Option Width)) :
    Bool :=
  match a.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (paramShapes ts) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram a.src a.checked).lvls c' = 0) &&
        (Recheck.RcReplay.treeViewOf a.anf.ctors (artTys a) r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram a.src a.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- `rcDataRootOkW` on a replayed `Recheck.Artifact`. -/
def artDataRootOkW (a : Recheck.Artifact) (sc : Cert) (r : Nat) (ts : List (Option Width)) :
    Bool :=
  wordsOkB sc ts &&
    (natRootOkW a.src sc r ts || artEnumRootOkW a sc r ts ||
      treeRootOkOnW a.src a.checked a.anf.ctors (artTys a) sc
        (treeMapOn a.src a.checked a.anf.ctors (artTys a) sc r ts.length) r ts)

/-- On a front the artifact agrees with, `artDataRootOkW` is `rcDataRootOkW`. -/
theorem rcDataRootOkW_of_art {f : Recheck.RcReplay.Front} {a : Recheck.Artifact}
    (hs : f.src = a.src) (hc : f.checked = a.checked) (ha : f.anf = a.anf)
    (hcfg : f.cfg.base = a.cfg) {sc : Cert} {r : Nat} {ts : List (Option Width)}
    (h : artDataRootOkW a sc r ts = true) : rcDataRootOkW f sc r ts = true := by
  have e : f.tys = artTys a := by
    funext r
    simp only [Recheck.RcReplay.Front.tys, artTys, hs, hcfg]
  unfold rcDataRootOkW rcEnumRootOkW Recheck.RcReplay.Front.view
  unfold artDataRootOkW artEnumRootOkW at h
  rw [e, hs, hc, ha]
  exact h

end IxCC.SrcShape

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.Src (Width)

/-- **HOOK (a) on a replayed plain-RC artifact at word-or-`Nat` parameters**:
`checkArtifactShape .plainRc .plain` with `SrcShape.artDataRootOkW` at the kinds `ts`. -/
def checkArtifactShapeW (ts : List (Option Width)) (a : Recheck.Artifact) :
    Except Err SrcShape.Cert :=
  let sc := SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))
  if 4000 < sc.insts.length then
    .error { stage := .cert, code := "shape.large",
             message := s!"the shape producer proposed {sc.insts.length} instances (at most 4000)" }
  else if SrcShape.certOk a.src sc then
    if SrcShape.artDataRootOkW a sc 0 ts then .ok sc
    else .error { stage := .cert, code := "shape.root",
                  message := s!"root 0 is not a Nat or first-order data root of the plain-RC \
                    shape certificate at its word-or-Nat parameters {reprStr ts}" }
  else
    .error { stage := .cert, code := "shape.cert",
             message := "the shape certificate does not check" }

/-- What `checkArtifactShapeW` checked. -/
theorem checkArtifactShapeW_checks {ts : List (Option Width)} {a : Recheck.Artifact}
    {sc : SrcShape.Cert} (h : checkArtifactShapeW ts a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧ SrcShape.artDataRootOkW a sc 0 ts = true := by
  unfold checkArtifactShapeW at h
  try simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      split at h
      · rename_i hr
        cases h
        exact ⟨hc, hr⟩
      · cases h
    · cases h

/-- **HOOK (b) for a data result at word-or-`Nat` parameters** (plain-RC objects, with or
without `--opt`): `IxCC.Correct.groundCheckExtResRW` on the replayed artifact's source at the
kinds `ts`, under the certificate's relevance annotation. -/
def checkArtifactGroundedExtW (inp : Recheck.Input) (target : Ixon.Address)
    (ts : List (Option Width)) (certText : String) (a : Recheck.Artifact) :
    Except Err (List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP) := do
  if BigNatReplay.isBigNatCertText certText then
    throw (Exe.err "exe.cert.bignat" "HOOK (b) grounding refuses BigNat certificates")
  let ann ← relevanceOfCertText .plainRc certText
  (IxCC.Correct.groundCheckExtResRW inp.kernel a.src ann ts target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }

/-- What `checkArtifactGroundedExtW` checked: the gate at some relevance annotation. -/
theorem checkArtifactGroundedExtW_ok {inp : Recheck.Input} {target : Ixon.Address}
    {ts : List (Option Width)} {certText : String} {a : Recheck.Artifact}
    {sig : List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP}
    (h : checkArtifactGroundedExtW inp target ts certText a = .ok sig) :
    ∃ ann, IxCC.Correct.groundCheckExtResRW inp.kernel a.src ann ts target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0) = .ok sig := by
  unfold checkArtifactGroundedExtW at h
  by_cases hb : BigNatReplay.isBigNatCertText certText = true
  · simp [hb, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind, Except.bind] at h
  · cases hr : relevanceOfCertText .plainRc certText with
    | error e => simp [hb, hr, bind, Except.bind] at h
    | ok ann =>
      simp only [hb, hr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      exact ⟨ann, IxCC.Correct.mapError_eq_ok h⟩

end IxCC.Exe.Cert
