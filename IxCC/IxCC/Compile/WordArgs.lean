import IxCC.Compile
import IxCC.Shape.Src.WordRootsCore
import IxCC.Ground.ExtResW
import IxCC.Ground.ExtShape

/-!
# HOOK (a) and HOOK (b) at word parameters (plain-RC replay)

`checkShapeRc`, `checkGroundReplayExt` and `dataResShapeB` with root 0's parameter kinds `ts`
(`none` for `Nat`, `some w` for a word of width `w`) in place of `n` `Nat` parameters. The kinds
are read off the root's declared binder types (`paramKindsOfReplay`); every check validates them
(the shape instance at `paramShapes ts`, the kernel type at `ts.map paramTy`), so the reading is
untrusted.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Program CId Width)
open IxCC.Shape (arrows)

/-- `dataResShapeB` at the parameter kinds `ts`: the certificate types root 0 at
`arrows (paramShapes ts) σ` with a result shape `σ` whose values all read back at `res`. -/
def dataResShapeBW (src : Program) (sc : SrcShape.Cert) (res : FoTyExtP)
    (ts : List (Option Width)) : Bool :=
  match src.roots.head? with
  | some (_, root) =>
    match extSchemaOf? src (resTermOf src root) with
    | some sch =>
      sc.insts.any fun e =>
        decide (e.1 = root) && decide (e.2.1 = ([] : Src.Levels)) &&
        decide (e.2.2 = arrows (SrcShape.paramShapes ts) (SrcShape.resAfter ts.length e.2.2)) &&
        resShapeB src sc sch res (SrcShape.resAfter ts.length e.2.2)
    | none => false
  | none => false

end IxCC.Correct

namespace IxCC.Compile

open IxCC.Recheck
open IxCC.Src (Width)

/-- Root 0's parameter kinds, read off its declared binder types (`paramKindsOf?`), on a
plain-RC replay; other replays are refused. -/
def paramKindsOfReplay (rep : Replay) : Except Err (List (Option Width)) :=
  match rep with
  | .plain _ rc _ =>
    match rc.front.src.roots.head? with
    | some (_, root) =>
      (IxCC.Correct.paramKindsOf? rc.front.src root).mapError
        fun msg => { stage := .cert, code := "ground.args", message := msg }
    | none => .error { stage := .cert, code := "ground.args", message := "noRoot" }
  | _ =>
    .error { stage := .cert, code := "ground.args",
             message := "word parameters are grounded on the plain-RC route only" }

/-- The shapes of root 0's instances in a certificate, rendered for a refusal message. -/
def rootInstsOf (src : Src.Program) (sc : SrcShape.Cert) : List String :=
  match src.roots.head? with
  | some (_, root) =>
    sc.insts.filterMap fun (e : Src.CId × Src.Levels × IxCC.Shape.Shape) =>
      if e.1 == root then some (reprStr e.2.2) else none
  | none => []

/-- `SrcShape.wordPinsOk` at each listed width, rendered for a refusal message. -/
def wordPinsOf (a : Recheck.RcReplay.Artifact) (ts : List (Option Width)) : List Bool :=
  (ts.filterMap id).map fun w =>
    SrcShape.wordPinsOk a.front.src (Lam.Erase.Input.ofProgram a.front.src a.front.checked) w

/-- **HOOK (a) on a plain-RC replay artifact at word-or-`Nat` parameters**: `checkShapeRc` with
`SrcShape.rcDataRootOkW` at the kinds `ts`. -/
def checkShapeRcW (a : Recheck.RcReplay.Artifact) (ts : List (Option Width)) :
    Except Err SrcShape.Cert :=
  let sc := shapeCertOf a.front.src
  if maxShapeInsts < sc.insts.length then
    .error (shapeErr "shape.large"
      s!"the shape producer proposed {sc.insts.length} instances (at most {maxShapeInsts})")
  else if SrcShape.certOk a.front.src sc then
    if SrcShape.rcDataRootOkW a.front sc 0 ts then .ok sc
    else
      .error (shapeErr "shape.root"
        s!"root 0 is not a Nat or first-order data root of the plain-RC shape certificate at its \
          word-or-Nat parameters {reprStr ts} (tower entries for every width: \
          {SrcShape.wordsOkB sc ts}; root 0's instances: {rootInstsOf a.front.src sc}; readback \
          type: {reprStr ((a.front.tys 0).map (·.2))}; word pins: {wordPinsOf a ts})")
  else
    .error (shapeErr "shape.cert" "the shape certificate does not check")

/-- What `checkShapeRcW` checked. -/
theorem checkShapeRcW_checks {a : Recheck.RcReplay.Artifact} {ts : List (Option Width)}
    {sc : SrcShape.Cert} (h : checkShapeRcW a ts = .ok sc) :
    SrcShape.certOk a.front.src sc = true ∧ SrcShape.rcDataRootOkW a.front sc 0 ts = true := by
  unfold checkShapeRcW at h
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

/-- **HOOK (b) for a data result at word-or-`Nat` parameters** (plain-RC replay):
`IxCC.Correct.groundCheckExtResRW` on the replayed front's source at the kinds `ts`. -/
def checkGroundReplayExtW (inp : Recheck.Input) (rep : Replay) (ts : List (Option Width))
    (target : Ixon.Address) :
    Except Err (List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP) :=
  match rep with
  | .plain cert rc _ =>
    (IxCC.Correct.groundCheckExtResRW inp.kernel rc.front.src cert.base.relevance ts target
      (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) rc.front.anf.ctors
      (rc.front.tys 0)).mapError
      fun msg => { stage := .cert, code := "ground.ext", message := msg }
  | _ =>
    .error { stage := .cert, code := "ground.ext",
             message := "data-result grounding covers the plain-RC route only" }

end IxCC.Compile
