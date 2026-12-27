module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecBase
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecClassGen
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecKit
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecDefs
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecClassData
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecShiftRec
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecPrefix
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecIndFlat
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecIndNested
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecAlgebraLeaf
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecPinAgree
import IxCK.Kernel.Model.Open.Sound
import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.Inductives.StructRead
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Iota

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w

/-! ## Thin Join: Instantiating the 7 Parallel Modules -/

section JoinWrappers

variable {V : Type w} [SetTheory V] {md : Mode}

/-- Full `PrefixAndRecTyData` existence combining `classDatum_exists`, `ctorDatum_exists`,
and `recFieldSem_exists`. -/
theorem prefixAndRecTyData_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ) :
    Nonempty (PrefixAndRecTyData u h φ rb) :=
  prefixAndRecTyData_exists_of u h φ rb
    (fun hc => classDatum_exists u h φ rb hc)
    (fun {_} hc cd {_} hj => ctorDatum_exists u h φ rb hc cd (cd.hCtorsLen ▸ hj))
    (fun {_} hc cd {_} ctd {_ _ _} hi hkind cdT => recFieldSem_exists u h φ rb hc cd ctd hi hkind cdT)

end JoinWrappers

/-- **Unified block induction (`k ≤ K`)**: induction over all classes `c < w.g.cls.length`
(dispatched to `block_rec_induction_flat` when `K = k` and `block_rec_induction_nested` when `k < K`). -/
theorem block_rec_induction {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    (P : Nat → List V → V → Prop)
    (hStep : ∀ (c : Nat) (hc : c < w.g.cls.length)
        (j : Nat) (hj : j < (w.g.ctors.getD c []).length) (fs : List V),
      let cd := pr.cdOf c hc
      let ctd := pr.ctdOf c hc j hj
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs →
      (∀ (i t tl : Nat) (hi : i < ctd.x.nF) (ht : t < w.g.cls.length)
          (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl)),
        let rfs := pr.rfsOf c hc j hj i t tl hi ht hkind
        ∀ xs : List V, SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs →
          P t (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ)))))
            (appList (fs.getD i pt) xs)) →
      P c (ctd.resIdxAs.map (interp V (consList fs (consList pVals ρ))))
        (cd.D.inj ψ cd.mc j fs)) :
    ∀ (c : Nat) (hc : c < w.g.cls.length) (is : List V) (y : V),
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is →
      y ∈ˢ app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) →
      P c is y := by
  rcases Nat.eq_or_lt_of_le h.g_cls_ge with hEq | hLt
  · exact block_rec_induction_flat u h φ rb pr hEq.symm hpFit P hStep
  · exact block_rec_induction_nested u h φ rb pr hLt hpFit P hStep



section MainSoundness

variable {V : Type w} [SetTheory V] {md : Mode}

private noncomputable def rootBlockAt {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) : RootBlockData u h φ :=
  Classical.choice (rootBlock_exists u h φ)

private noncomputable def prefixRecTyAt {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) :
    PrefixAndRecTyData u h φ (rootBlockAt u h φ) :=
  Classical.choice (prefixAndRecTyData_exists u h φ (rootBlockAt u h φ))

private noncomputable def blockRecLeaf {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (c : Nat) (ψ : LevelParam → Nat) : AnnotTerm :=
  let φC := canonLvl spec w ψ
  blockRecLeafCore u h φC (rootBlockAt u h φC) (prefixRecTyAt u h φC) c

private theorem blockRecLeaf_closed {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (c : Nat) (ψ : LevelParam → Nat) :
    Term.Closed (blockRecLeaf u h c ψ).erase :=
  blockRecLeafCore_closed u h (canonLvl spec w ψ)
    (rootBlockAt u h (canonLvl spec w ψ)) (prefixRecTyAt u h (canonLvl spec w ψ)) c

private theorem blockRecLeaf_lvl_congr {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (c : Nat) {r : UniformRecSpec md} (hr : r ∈ spec.recs)
    {ψ₁ ψ₂ : LevelParam → Nat} (hag : ∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) :
    blockRecLeaf u h c ψ₁ = blockRecLeaf u h c ψ₂ := by
  unfold blockRecLeaf
  rw [canonLvl_eq_of_agree h hr hag]

private theorem blockRecLeaf_facts {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (ψ : LevelParam → Nat) (ρ : Nat → V) :
    let φC := canonLvl spec w ψ
    let pr := prefixRecTyAt u h φC
    let Kr := w.g.cls.length
    let ℓ := w.g.elim.eval φC
    (∀ c (hc : c < Kr),
      interp V ρ (blockRecLeaf u h c ψ) ∈ˢ interp V ρ (pr.gtyAOf c hc) ∧
      WellDenotedV V ρ (blockRecLeaf u h c ψ)) ∧
    (∀ c (hc : c < Kr) j (hj : j < (w.g.ctors.getD c []).length)
        (preVals fs : List V),
      let cd := pr.cdOf c hc
      let ctd := pr.ctdOf c hc j hj
      let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
      let pVals := preVals.take spec.nP
      let slotVs := preVals.drop spec.nP
      let σB := consList pVals ρ
      let s := pr.minSlotOf c hc j hj
      let recs := (List.range ctd.x.nF).filterMap fun i =>
        match ctd.x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      SpineFit ρ (pr.preBs.map (·.2.2)) preVals →
      SpineFit σB (ctd.fBs.map (·.2.2)) fs →
      appList (interp V ρ (blockRecLeaf u h c ψ))
        (preVals ++ ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) =
      appList (slotVs.getD s pt)
        (fs ++ recs.map fun (i, t, tl) =>
          if hRec : i < ctd.x.nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
            let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
            lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
              appList (interp V ρ (blockRecLeaf u h t ψ))
                (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                  [appList (fs.getD i pt) xs])
          else pt)) :=
  blockRecLeafCore_facts u h (canonLvl spec w ψ)
    (rootBlockAt u h (canonLvl spec w ψ)) (prefixRecTyAt u h (canonLvl spec w ψ))
    (fun hpFit P hStep => block_rec_induction u h (canonLvl spec w ψ)
      (rootBlockAt u h (canonLvl spec w ψ)) (prefixRecTyAt u h (canonLvl spec w ψ)) hpFit P hStep) ρ

private theorem nested_pin_agree {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    {c : Nat} (hc : c < w.g.cls.length) (hge : spec.members.length ≤ c)
    {r : UniformRecSpec md} {ci : TargetMajor md} {cvRi : ConstantVal md}
    {gty : Expr md}
    {rl : RecRule md} {lvls : List Level} {pins : List (Expr md)}
    (hr : spec.recs[c]? = some r)
    (hci : w.g.cls[c]? = some ci)
    (hrp : r.numRecParams = w.g.pre.length)
    (hmi : r.majorIdx = w.g.pre.length + ci.nIdx)
    (hccRi : ConstantValCheckJ (rulesJW (md := md)).toJudgements env ⟨r.cv.name, r.cv.levelParams, r.rawType⟩ cvRi)
    (hgt : Ix.Kernel.classGenRecTy w.g c = some gty)
    (htyArm :
      (∃ cvG, w.cvGs[c]? = some cvG ∧
        cvG.name = r.cv.name ∧ cvG.levelParams = r.cv.levelParams ∧
        ConstantValCheckJ (rulesJW (md := md)).toJudgements env ⟨r.cv.name, r.cv.levelParams, gty⟩ cvG ∧
        (ExprEqPW gty cvG.type ∨
         ((rulesJW (md := md)).defeq env 0 gty cvG.type ∧
          (ci.member = none → ∀ rl' ∈ r.rules, ∀ lvls' pins', rl'.fire = .nested lvls' pins' →
            lvls'.length = ci.lvls.length ∧
            (∀ χ : LevelParam → Nat, lvls'.map (Level.eval χ) = ci.lvls.map (Level.eval χ)) ∧
            pins'.length = ci.nPc ∧
            ∃ os restPre, openPisAtFvars r.numRecParams cvG.type 0 = some (os, restPre) ∧
              ∀ i, i < ci.nPc → ∃ d pin,
                ci.ds[i]? = some d ∧ pins'[i]? = some pin ∧
                (ExprEqPW (Expr.instSpine os (r.numRecParams - 1) pin) d ∨
                 (rulesJW (md := md)).defeq env r.numRecParams (Expr.instSpine os (r.numRecParams - 1) pin) d)))) ∧
        (rulesJW (md := md)).defeq env 0 cvRi.type cvG.type ∧
        r.cv.type = cvG.type) ∨
      (gty.hasFvar = false ∧ gty.looseBVarsBounded 0 = true ∧
        gty.allLevelParamsDefined r.cv.levelParams = true ∧
        gty.constsResolve env = true ∧
        Ix.Kernel.Semantics.WrapRel env.find? gty cvRi.type ∧
        Ix.Kernel.Semantics.letFree cvRi.type = true ∧
        r.cv.type = cvRi.type))
    (hrlMem : rl ∈ r.rules)
    (hfire : rl.fire = .nested lvls pins)
    (hpinWF : ∀ pin ∈ pins, pin.hasFvar = false ∧
      pin.allLevelParamsDefined r.cv.levelParams = true ∧
      pin.constsResolve env = true ∧
      pin.looseBVarsBounded r.numRecParams = true)
    (hstripR : ∃ pre dom body bm D,
      r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
          (List.range (r.majorIdx - r.numRecParams)).map
            (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i)))
    (φ : LevelParam → Nat) {us : List Level} (husLen : us.length = r.cv.levelParams.length) :
    let ψ := Level.substFn φ r.cv.levelParams us
    let φC := canonLvl spec w ψ
    let _rb := rootBlockAt u h φC
    let pr := prefixRecTyAt u h φC
    let cd := pr.cdOf c hc
    lvls.length = cd.ci.lvls.length ∧
    (∀ χ : LevelParam → Nat, lvls.map (Level.eval χ) = cd.ci.lvls.map (Level.eval χ)) ∧
    pins.length = cd.ci.nPc ∧
    ∀ i, i < cd.ci.nPc → ∃ vpa : AnnotTerm,
      denoteMeta u.mp.base2.acval env φ r.numRecParams
        (Ix.Kernel.Verify.openRev 0 r.numRecParams
          ((pins.getD i default).instantiateLevelParams r.cv.levelParams us)) = some vpa ∧
      (∀ (ρ : Nat → V) (zs : List AnnotTerm) (TVa restR : AnnotTerm),
        zs.length = r.numRecParams →
        (∀ z ∈ zs, WellDenotedV V ρ z) →
        denoteMeta u.mp.base2.acval env φ 0
          (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
        TeleFitPA V ρ TVa zs restR →
        WellDenotedV V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain zs vpa)) ∧
      (∀ (ρ : Nat → V) (xsPre : List AnnotTerm) (TVa restR : AnnotTerm),
        xsPre.length = r.numRecParams →
        denoteMeta u.mp.base2.acval env φ 0
          (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
        TeleFitPA V ρ TVa xsPre restR →
        SpineFit ρ (pr.preBs.map (·.2.2)) (xsPre.map (interp V ρ)) →
        interp V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain xsPre vpa) =
          interp V (consList ((xsPre.map (interp V ρ)).take spec.nP) ρ) (cd.dsAs.getD i default)) :=
  nested_pin_agree_of u h hc hge hr hci hrp hmi hccRi hgt htyArm hrlMem hfire hpinWF hstripR φ husLen
    (rootBlockAt u h (canonLvl spec w (Level.substFn φ r.cv.levelParams us)))
    (prefixRecTyAt u h (canonLvl spec w (Level.substFn φ r.cv.levelParams us)))

/-! ### 6.5: `genA0_facts` (canonical reading, typing, `WellDenotedV`, and β-evaluation of `classGenRule`) -/

omit [SetTheory V] in
private theorem findIdx_rec_eq :
    ∀ (recs : List (UniformRecSpec md)), (recs.map (·.cv.name)).Nodup →
      ∀ {t : Nat} {r : UniformRecSpec md},
      recs[t]? = some r →
      recs.findIdx (fun r' => r'.cv.name == r.cv.name) = t
  | [], _, _, _, h => nomatch h
  | r0 :: rest, hnd, 0, r, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [List.findIdx_cons]
  | r0 :: rest, hnd, t + 1, r, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at h
    have hne : r0.cv.name ≠ r.cv.name := fun heq =>
      hnd.1 (heq ▸ List.mem_map_of_mem (List.mem_of_getElem? h))
    simp only [List.findIdx_cons, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (· + 1) (findIdx_rec_eq rest hnd.2 h)

omit [SetTheory V] in
private theorem acvalWithList_lookup_rec :
    ∀ (recs : List (UniformRecSpec md)) (ac : Key md → (LevelParam → Nat) → AnnotTerm)
      (leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm),
      (recs.map (·.cv.name)).Nodup → ∀ {t : Nat} {r : UniformRecSpec md},
      recs[t]? = some r →
      acvalWithList ac (recs.map fun r' => (r'.cv.name, leaves r')) r.cv.name = leaves r
  | [], _, _, _, _, _, h => nomatch h
  | r0 :: rest, ac, leaves, hnd, 0, r, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.map_cons, acvalWithList_cons]
    rw [acvalWithList_ne _ _ (fun p hp => by
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hp
      intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hr'))]
    exact acvalWith_self
  | r0 :: rest, ac, leaves, hnd, t + 1, r, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, acvalWithList_cons]
    exact acvalWithList_lookup_rec rest (acvalWith ac r0.cv.name (leaves r0)) leaves hnd.2 h

omit [SetTheory V] in
private theorem rec_lps_eq_of_mem {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformRecsWitness md} (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    {r₁ r₂ : UniformRecSpec md} (h₁ : r₁ ∈ spec.recs) (h₂ : r₂ ∈ spec.recs) :
    r₁.cv.levelParams = r₂.cv.levelParams := by
  rw [recLevelParams_eq h h₁, recLevelParams_eq h h₂]

/-- **Canonical reading and semantics of `classGenRule` (`genA0_facts`)**:
at `φC := canonLvl spec w ψ` in `envBare := consRecsBare spec.recs env` with `acR` installing
`blockRecLeaf`, `gen` reads to `genA0`, which is globally `WellDenotedV`, inhabits the
`piTeleR ℓ` rule type, equals `pt` when `ℓ = 0`, and evaluates when `ℓ ≠ 0` to the exact RHS
of `blockRecLeaf_facts`! -/
private theorem genA0_facts {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    {c : Nat} (hc : c < w.g.cls.length)
    {j : Nat} (hj : j < (w.g.ctors.getD c []).length)
    {r : UniformRecSpec md} {gen : Expr md}
    (hr : spec.recs[c]? = some r)
    (hgen : Ix.Kernel.classGenRule w.g (fun t => (spec.recs[t]?).map (·.cv.name))
      (r.cv.levelParams.map .param) c ((w.g.ctors.getD c []).getD j default) = some gen)
    (ψ : LevelParam → Nat) :
    let φC := canonLvl spec w ψ
    let _rb := rootBlockAt u h φC
    let pr := prefixRecTyAt u h φC
    let cd := pr.cdOf c hc
    let ctd := pr.ctdOf c hc j hj
    let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
    let ℓ := w.g.elim.eval φC
    let Kr := w.g.cls.length
    let envBare := consRecsBare spec.recs env
    let leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm :=
      fun r' ψ' => blockRecLeaf u h (spec.recs.findIdx (fun r'' => r''.cv.name == r'.cv.name)) ψ'
    let acR := acvalWithList u.mp.base2.acval (spec.recs.map fun r' => (r'.cv.name, leaves r'))
    let recs := (List.range ctd.x.nF).filterMap fun i =>
      match ctd.x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    ∃ genA0 : AnnotTerm,
      denoteMeta acR envBare φC 0 gen = some genA0 ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ genA0) ∧
      (∀ ρ : Nat → V, interp V ρ genA0 ∈ˢ
        piTeleR ℓ (teleOfFields ρ (pr.preBs.map (·.2.2))) fun preVals =>
          let pVals := preVals.take spec.nP
          let slotVs := preVals.drop spec.nP
          let σB := consList pVals ρ
          piTeleR ℓ (teleOfFields σB (ctd.fBs.map (·.2.2))) fun fs =>
            appList (slotVs.getD cd.mSlot pt)
              (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs])) ∧
      (ℓ = 0 → ∀ ρ : Nat → V, interp V ρ genA0 = pt) ∧
      (ℓ ≠ 0 → ∀ (ρ : Nat → V) (preVals fs : List V),
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        let s := pr.minSlotOf c hc j hj
        SpineFit ρ (pr.preBs.map (·.2.2)) preVals →
        SpineFit σB (ctd.fBs.map (·.2.2)) fs →
        appList (interp V ρ genA0) (preVals ++ fs) =
        appList (slotVs.getD s pt)
          (fs ++ recs.map fun (i, t, tl) =>
            if hRec : i < ctd.x.nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
              let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
              lamTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                appList (interp V ρ (blockRecLeaf u h t ψ))
                  (preVals ++ rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                    [appList (fs.getD i pt) xs])
            else pt)) := by
  intro φC rb pr cd ctd ψC ℓ Kr envBare leaves acR recs
  let m := u.mp.base2
  let bit := pwBit φC (Ix.Kernel.Level.zeronessOf w.g.elim)
  have hbitIff : bit = 0 ↔ ℓ = 0 := pwBit_zeronessOf φC w.g.elim
  let rP := pr.preBs.length
  let Δ := w.g.slots.length
  let nF := ctd.x.nF
  have hrPEq : rP = spec.nP + Δ := pr.hPreLenEq
  have hxGetD : (w.g.ctors.getD c []).getD j default = ctd.x := by
    rw [List.getD_eq_getElem?_getD, ctd.hx, Option.getD_some]
  rw [hxGetD] at hgen
  -- `acR` closedness & lookup on `spec.recs`
  have hacRClosed : ∀ (n : Key md) (χ : LevelParam → Nat) (k : Nat), (acR n χ).liftN 1 k = acR n χ := by
    have go : ∀ (rs : List (UniformRecSpec md)) (ac : Key md → (LevelParam → Nat) → AnnotTerm),
        (∀ n χ k, (ac n χ).liftN 1 k = ac n χ) →
        ∀ n χ k, (acvalWithList ac (rs.map fun r' => (r'.cv.name, leaves r')) n χ).liftN 1 k =
          acvalWithList ac (rs.map fun r' => (r'.cv.name, leaves r')) n χ := by
      intro rs
      induction rs with
      | nil => intro ac hac; exact hac
      | cons r' rest ih =>
        intro ac hac
        refine ih (acvalWith ac r'.cv.name (leaves r')) fun n χ k => ?_
        by_cases hn : n = r'.cv.name
        · subst hn; rw [acvalWith_self]
          exact liftN_eq_self_of_closed (blockRecLeaf_closed u h _ χ) k
        · rw [acvalWith_ne hn]; exact hac n χ k
    exact go spec.recs m.acval m.acval_closed
  have hacRRec : ∀ t (ht : t < Kr) (rT : UniformRecSpec md) (χ : LevelParam → Nat),
      spec.recs[t]? = some rT → acR rT.cv.name χ = blockRecLeaf u h t χ := by
    intro t ht rT χ hrT
    dsimp only [acR]
    rw [acvalWithList_lookup_rec spec.recs m.acval leaves h.recs_nodup hrT]
    dsimp only [leaves]
    rw [findIdx_rec_eq spec.recs h.recs_nodup hrT]
  -- Minor slot `find?` equality from `h.minor_slots` uniqueness
  have hminFind : ∃ ihsSlot, ((List.range w.g.slots.length).zip w.g.slots).find? (fun p =>
      match p.2 with | .minor c' C _ => c' == c && C == ctd.x.cv.name | _ => false) =
      some (pr.minSlotOf c hc j hj, ClassSlot.minor c ctd.x.cv.name ihsSlot) := by
    obtain ⟨hsLt, ⟨ihs0, hsAt⟩, _, _⟩ := pr.hMinSlotOf c hc j hj
    obtain ⟨sU, ihsU, hsUAt, _, _, hsUniq⟩ := h.minor_slots c hc ctd.x (List.mem_of_getElem? ctd.hx)
    have hsEq : pr.minSlotOf c hc j hj = sU := hsUniq _ c ctd.x.cv.name ihs0 hsAt rfl rfl
    refine ⟨ihs0, ?_⟩
    let pred : Nat × ClassSlot md → Bool := fun p =>
      match p.2 with | .minor c' C _ => c' == c && C == ctd.x.cv.name | _ => false
    cases hf : ((List.range w.g.slots.length).zip w.g.slots).find? pred with
    | none =>
      have hmem : (pr.minSlotOf c hc j hj, ClassSlot.minor c ctd.x.cv.name ihs0) ∈
          (List.range w.g.slots.length).zip w.g.slots := by
        refine List.mem_iff_getElem.mpr ⟨pr.minSlotOf c hc j hj, by simp [hsLt], ?_⟩
        rw [List.getElem_zip, List.getElem_range]
        have := Option.some.inj ((List.getElem?_eq_getElem hsLt).symm.trans hsAt)
        rw [this]
      have hnot := List.find?_eq_none.mp hf _ hmem
      simp [pred] at hnot
    | some p =>
      have hpred := List.find?_some hf
      have hpmem := List.mem_of_find?_eq_some hf
      obtain ⟨idx, hidx, hpEq⟩ := List.mem_iff_getElem.mp hpmem
      rw [List.getElem_zip, List.getElem_range] at hpEq
      have hidxLt : idx < w.g.slots.length := by simp at hidx; exact hidx
      subst hpEq
      cases hsl : w.g.slots[idx] with
      | motive _ => simp [pred, hsl] at hpred
      | minor c' C' ihs' =>
        simp only [pred, hsl, Bool.and_eq_true, beq_iff_eq] at hpred
        have hidxU : idx = sU := hsUniq idx c' C' ihs' (hsl ▸ List.getElem?_eq_getElem hidxLt) hpred.1 hpred.2
        have hidxEq : idx = pr.minSlotOf c hc j hj := hidxU.trans hsEq.symm
        subst hidxEq
        have hslEq := Option.some.inj ((List.getElem?_eq_getElem hsLt).symm.trans hsAt)
        rw [hsl] at hslEq; cases hslEq
        rfl
  obtain ⟨ihsSlot, hminFindEq⟩ := hminFind
  -- Invoke `denoteMeta_classGenRule_rec`!
  obtain ⟨hkLen, _, ⟨bsN, resN, hstripN, hrecFb0⟩, _⟩ := ctd.hRecChecked
  have hmono := fun {d : Nat} {e : Expr md} {ea : AnnotTerm} (hden : denoteMeta m.acval env φC d e = some ea) =>
    denoteMeta_consInfos_recs_some_any spec.recs leaves h.recs_fresh h.recs_nodup hden
  obtain ⟨ihLams, hihLen, hihSpec, hgenDen⟩ := denoteMeta_classGenRule_rec
    (acR := acR) (envBare := envBare) (φ := φC) hacRClosed
    (fBs0 := ctd.fBs)
    (resA0 := AnnotTerm.mkAppN (m.acval cd.ci.ind ψC) (ctd.resParAs ++ ctd.resIdxAs))
    (dfvs0 := ctd.dfvs) (ws0 := ctd.ws) (dres0 := ctd.dres)
    (bsN := bsN) (resN := resN)
    (preBs := pr.preBs) (recsSpec := spec.recs) (ihsSlot := ihsSlot)
    (fun p hp => by
      have hp' : p < spec.nP := h.g_nP ▸ hp
      have hget := List.getElem?_eq_getElem (h.g_params_len.symm ▸ hp')
      obtain ⟨dom, hEq⟩ := (rb.hParamsFvs p _ (rb.paramAs[p]'(rb.hParamAsLen.symm ▸ hp'))
        hget (List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hp'))).1
      exact ⟨dom, hEq ▸ hget⟩)
    (by rw [h.g_nP, pr.hPreLen, pr.hPreLenEq]; omega)
    pr.hPreLen
    (fun i b p hb hp => by
      obtain ⟨_, hpw, _, hlb, hden⟩ := pr.hPreOk i b p hb hp
      exact ⟨hpw, hlb, hmono hden⟩)
    hminFindEq hgen
    (h.g_nP.symm ▸ ctd.hTyDW) ctd.hTyDLb
    (h.g_nP.symm ▸ hmono ctd.hTyDDen) ctd.hfBsLen
    (h.g_nP.symm ▸ ctd.hopD) ctd.hws
    hstripN
    (fun i t tl hkd => by
      have h0 := (hrecFb0 i t tl hkd).1
      rwa [h.g_nP])
    hkLen
    (fun t rName hrec => by
      simp only [Option.map_eq_some_iff] at hrec
      obtain ⟨rSpec, hrSpec, rfl⟩ := hrec
      refine ⟨rSpec, hrSpec, rfl, ?_, ?_⟩
      · have hndBare : ((spec.recs.map fun r' => UniformBlockSpec.recInfo { r' with rules := [] }).map
            ConstantInfo.name).Nodup := by
          simpa only [List.map_map, Function.comp_def, UniformBlockSpec.recInfo, ConstantInfo.name,
            ConstantInfo.toConstantVal] using h.recs_nodup
        exact find?_consInfos_mem_of_nodup' hndBare
          (List.mem_map.mpr ⟨rSpec, List.mem_of_getElem? hrSpec, rfl⟩)
      · rw [List.length_map, rec_lps_eq_of_mem h (List.mem_of_getElem? hr) (List.mem_of_getElem? hrSpec)])
    (fun i t tl hi hkd => by
      have hkdD : ctd.x.kinds.getD i .ordinary = .recursive t tl := by
        rw [List.getD_eq_getElem?_getD, hkd, Option.getD_some]
      have hok := ctorRecFieldsOk ctd hi hkdD
      let rfs := pr.rfsOf c hc j hj i t tl hi hok.2 hkd
      refine ⟨rfs.xs0, rfs.leaf0, rfs.xBs0, rfs.idxAs0, h.g_nP.symm ▸ rfs.hOpen, rfs.hxBsLen, ?_, ?_, ?_⟩
      · have hctEq : w.g.cls.getD t default = (pr.cdOf t hok.2).ci := by
          rw [List.getD_eq_getElem?_getD, (pr.cdOf t hok.2).hci, Option.getD_some]
        rw [hctEq, List.length_drop, rfs.hLeafArgsLen, rfs.hidxAsLen]; omega
      · intro q fv p hfv hp
        obtain ⟨hlb, hden⟩ := rfs.hxBsDen q fv p hfv hp
        exact ⟨hlb, h.g_nP.symm ▸ hmono hden⟩
      · intro q a aa ha haa
        have hctEq : w.g.cls.getD t default = (pr.cdOf t hok.2).ci := by
          rw [List.getD_eq_getElem?_getD, (pr.cdOf t hok.2).hci, Option.getD_some]
        rw [hctEq] at ha
        obtain ⟨hlb, hden⟩ := rfs.hidxAsDen q a aa ha haa
        exact ⟨hlb, h.g_nP.symm ▸ hmono hden⟩)
  -- Identify `genA0` and each element of `ihLams`
  have hΔEq : pr.preBs.length - spec.nP = Δ := by rw [pr.hPreLenEq]; omega
  let fBsSh : List (Nat × Nat × AnnotTerm) := ctd.fBs.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN Δ p.2)
  let s := pr.minSlotOf c hc j hj
  let genA0 : AnnotTerm := mkLamsAV (pr.preBs.map (fun p => (p.2.1, p.2.2)) ++ fBsSh.map (fun p => (bit, p.2.2)))
    (AnnotTerm.mkAppN (.bvar (rP + nF - 1 - (spec.nP + s)))
      ((List.range nF).map (fun i => AnnotTerm.bvar (nF - 1 - i)) ++ ihLams))
  have hgenA0Den : denoteMeta acR envBare φC 0 gen = some genA0 := by
    rw [pr.hPreLen, h.g_nP, hΔEq] at hgenDen
    exact hgenDen
  -- Characterize `ihLams[l]` explicitly using `blockRecLeaf`!
  have hihAt : ∀ (l : Nat) (i t tl : Nat), recs[l]? = some (i, t, tl) →
      ∃ (hRec : i < nF ∧ t < Kr ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl)),
        let rfs := pr.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
        ihLams[l]? = some (mkLamsAV
          (rfs.xBs0.zipIdx.map fun p =>
            (bit, (p.1.2.2.liftN Δ (i + p.2)).liftN (nF - i) p.2))
          (AnnotTerm.mkAppN (blockRecLeaf u h t ψ)
            ((List.range rP).map (fun q => AnnotTerm.bvar (rP + nF + tl - 1 - q)) ++
              rfs.idxAs0.map (fun a => (a.liftN Δ (i + tl)).liftN (nF - i) tl) ++
              [AnnotTerm.mkAppN (.bvar (nF - 1 - i + tl))
                ((List.range tl).map fun q => AnnotTerm.bvar (tl - 1 - q))]))) := by
    intro l i t tl hrecL
    have hlLt : l < ihLams.length := by
      rw [hihLen]; exact (List.getElem?_eq_some_iff.mp hrecL).1
    obtain ⟨i', hi'Mem, hi'Some⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hrecL)
    have hi' : i' < nF := List.mem_range.mp hi'Mem
    cases hkd : ctd.x.kinds.getD i' .ordinary with
    | ordinary => rw [hkd] at hi'Some; exact nomatch hi'Some
    | recursive t' tl' =>
      simp only [hkd, Option.some.injEq, Prod.mk.injEq] at hi'Some
      obtain ⟨rfl, rfl, rfl⟩ := hi'Some
      have hok := ctorRecFieldsOk ctd hi' hkd
      have hRec : i' < nF ∧ t' < Kr ∧ ctd.x.kinds[i']? = some (.recursive t' tl') := ⟨hi', hok.2, hok.1⟩
      let rfs := pr.rfsOf c hc j hj i' t' tl' hi' hok.2 hok.1
      have hctEq : w.g.cls.getD t' default = (pr.cdOf t' hok.2).ci := by
        rw [List.getD_eq_getElem?_getD, (pr.cdOf t' hok.2).hci, Option.getD_some]
      obtain ⟨rSpec, _, hrSpec, hihEq⟩ := hihSpec l (i', t', tl') (ihLams[l]'hlLt) hrecL
        (List.getElem?_eq_getElem hlLt) rfs.xs0 rfs.leaf0 rfs.xBs0 rfs.idxAs0
        (h.g_nP.symm ▸ rfs.hOpen) rfs.hxBsLen
        (by rw [hctEq, List.length_drop, rfs.hLeafArgsLen, rfs.hidxAsLen]; omega)
        (fun q fv p hfv hp => h.g_nP.symm ▸ hmono (rfs.hxBsDen q fv p hfv hp).2)
        (fun q a aa ha haa => h.g_nP.symm ▸ hmono (rfs.hidxAsDen q a aa (hctEq ▸ ha) haa).2)
      have hlpsEq : rSpec.cv.levelParams = r.cv.levelParams :=
        rec_lps_eq_of_mem h (List.mem_of_getElem? hrSpec) (List.mem_of_getElem? hr)
      have hAcLeaf : acR rSpec.cv.name (Level.substFn φC rSpec.cv.levelParams (r.cv.levelParams.map .param)) =
          blockRecLeaf u h t' ψ := by
        rw [hacRRec t' hok.2 rSpec _ hrSpec, hlpsEq, Ix.Kernel.Level.substFn_param_self]
        exact blockRecLeaf_lvl_congr u h t' (List.mem_of_getElem? hr) (fun p hp => by
          simp only [φC, canonLvl, ← recLevelParams_eq h (List.mem_of_getElem? hr), hp, ↓reduceIte])
      refine ⟨hRec, ?_⟩
      rw [List.getElem?_eq_getElem hlLt, hihEq, hAcLeaf, pr.hPreLen, h.g_nP, hΔEq]
  -- Shared helpers for `genA0`'s binder telescope `dsAll`
  let dsAll : List (Nat × AnnotTerm) :=
    pr.preBs.map (fun p => (p.2.1, p.2.2)) ++ fBsSh.map (fun p => (bit, p.2.2))
  have hdsAllBit : ∀ d ∈ dsAll, d.1 = 0 ↔ ℓ = 0 := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      obtain ⟨k, hpAt⟩ := List.mem_iff_getElem?.mp hp
      have hbAt : w.g.pre[k]? = some (w.g.pre[k]'(by rw [pr.hPreLen]; exact (List.getElem?_eq_some_iff.mp hpAt).1)) :=
        List.getElem?_eq_getElem (by rw [pr.hPreLen]; exact (List.getElem?_eq_some_iff.mp hpAt).1)
      rw [(pr.hPreOk k _ p hbAt hpAt).2.2.1]
      exact hbitIff
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact hbitIff
  have hPreBv : ∀ (k : Nat) (p : Nat × Nat × AnnotTerm), pr.preBs[k]? = some p →
      Term.bvarsBelow k p.2.2.erase := by
    have h0 := (pr.hRecTy c hc).2.2.2.2.1
    rw [pr.hGtyAShape c hc] at h0
    have h1 := (bvarsBelow_mkPisAV h0).1
    intro k p hp
    have hkLt : k < rP := (List.getElem?_eq_some_iff.mp hp).1
    simpa only [Nat.zero_add] using h1 k p (by
      rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_left hkLt]; exact hp)
  have hTyDBv : Term.bvarsBelow spec.nP (mkPisAV ctd.fBs (AnnotTerm.mkAppN
      (m.acval cd.ci.ind ψC) (ctd.resParAs ++ ctd.resIdxAs))).erase :=
    denoteMeta_bvarsBelow m ctd.hTyDW ctd.hTyDLb ctd.hTyDDen
  have hFbsBv : ∀ (k : Nat) (p : Nat × Nat × AnnotTerm), ctd.fBs[k]? = some p →
      Term.bvarsBelow (spec.nP + k) p.2.2.erase := (bvarsBelow_mkPisAV hTyDBv).1
  have hFbsIff : ∀ (ρ : Nat → V) (preVals : List V) (hpreL : preVals.length = rP)
      (k : Nat) (hk : k ≤ nF) (xs : List V),
      SpineFit (consList preVals ρ) ((fBsSh.take k).map (·.2.2)) xs ↔
        SpineFit (consList (preVals.take spec.nP) ρ) ((ctd.fBs.take k).map (·.2.2)) xs := by
    intro ρ preVals hpreL k hk xs
    have hpSplit : preVals = preVals.take spec.nP ++ preVals.drop spec.nP :=
      (List.take_append_drop _ _).symm
    have hslotLen : (preVals.drop spec.nP).length = Δ := by simp [hpreL, hrPEq]
    induction k generalizing xs with
    | zero => cases xs <;> simp [SpineFit]
    | succ k ih =>
      have hkLt : k < nF := by omega
      have htk1 : (fBsSh.take (k + 1)).map (·.2.2) =
          (fBsSh.take k).map (·.2.2) ++ [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2.liftN Δ k] := by
        rw [List.take_succ_eq_append_getElem (by simp [fBsSh, ctd.hfBsLen]; exact hkLt),
          List.map_append, List.map_singleton]; simp [fBsSh]
      have htk2 : (ctd.fBs.take (k + 1)).map (·.2.2) =
          (ctd.fBs.take k).map (·.2.2) ++ [(ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2] := by
        rw [List.take_succ_eq_append_getElem (ctd.hfBsLen.symm ▸ hkLt), List.map_append, List.map_singleton]
      rw [htk1, htk2]
      have hIntEq : ∀ (ys : List V), ys.length = k →
          interp V (consList ys (consList preVals ρ)) ((ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2.liftN Δ k) =
          interp V (consList ys (consList (preVals.take spec.nP) ρ))
            (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2 := fun ys hys => by
        have h1 := interp_liftN_consList_skip ys (preVals.drop spec.nP)
          (consList (preVals.take spec.nP) ρ) (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2
        rw [hys, hslotLen] at h1
        conv => lhs; rw [hpSplit, consList_append]
        exact h1
      constructor
      · intro hsp
        have hlen : xs.length = k + 1 := by
          have h0 := hsp.length_eq
          simp only [fBsSh, List.length_append, List.length_map, List.length_take,
            List.length_zipIdx, List.length_singleton, ctd.hfBsLen] at h0; omega
        have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
          rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
        rw [hxsplit] at hsp ⊢
        have hsp' := (spineFit_append_iff (by simp [fBsSh, ctd.hfBsLen, hlen]; omega)).mp hsp
        refine (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
        have hEq := hIntEq (xs.take k) (by simp [hlen])
        simpa [SpineFit, hEq] using hsp'.2
      · intro hsp
        have hlen : xs.length = k + 1 := by
          have h0 := hsp.length_eq
          simp only [List.length_append, List.length_map, List.length_take,
            List.length_singleton, ctd.hfBsLen] at h0; omega
        have hxsplit : xs = xs.take k ++ [xs[k]'(by omega)] := by
          rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
        rw [hxsplit] at hsp ⊢
        have hsp' := (spineFit_append_iff (by simp [ctd.hfBsLen, hlen]; omega)).mp hsp
        refine (spineFit_append_iff (by simp [fBsSh, ctd.hfBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
        have hEq := hIntEq (xs.take k) (by simp [hlen])
        simpa [SpineFit, hEq] using hsp'.2
  have hTakeFbsSh : fBsSh.take nF = fBsSh := List.take_of_length_le (by simp [fBsSh, ctd.hfBsLen, nF])
  have hTakeFbs : ctd.fBs.take nF = ctd.fBs := List.take_of_length_le (by rw [ctd.hfBsLen]; exact Nat.le_refl _)
  have hDsAllMap : dsAll.map (·.2) = pr.preBs.map (·.2.2) ++ fBsSh.map (·.2.2) := by
    simp [dsAll, List.map_append, List.map_map]; rfl
  have hSpAllIff : ∀ (ρ : Nat → V) (allVs : List V),
      SpineFit ρ (dsAll.map (·.2)) allVs ↔
        allVs.length = rP + nF ∧
        SpineFit ρ (pr.preBs.map (·.2.2)) (allVs.take rP) ∧
        SpineFit (consList ((allVs.take rP).take spec.nP) ρ) (ctd.fBs.map (·.2.2)) (allVs.drop rP) := by
    intro ρ allVs
    rw [hDsAllMap]
    constructor
    · intro hsp
      have hlen : allVs.length = rP + nF := by
        rw [hsp.length_eq, List.length_append, List.length_map, List.length_map]; simp [fBsSh, ctd.hfBsLen, rP, nF]
      have hspl : allVs = allVs.take rP ++ allVs.drop rP := (List.take_append_drop _ _).symm
      rw [hspl] at hsp
      have hsp' := (spineFit_append_iff (by simp [hlen, rP])).mp hsp
      have h2 := (hFbsIff ρ (allVs.take rP) (by simp [hlen]) nF (Nat.le_refl _) (allVs.drop rP)).mp
        (hTakeFbsSh.symm ▸ hsp'.2)
      exact ⟨hlen, hsp'.1, hTakeFbs ▸ h2⟩
    · rintro ⟨hlen, h1, h2⟩
      have hspl : allVs = allVs.take rP ++ allVs.drop rP := (List.take_append_drop _ _).symm
      rw [hspl]
      refine (spineFit_append_iff (by simp [hlen, rP])).mpr ⟨h1, ?_⟩
      have h0 := (hFbsIff ρ (allVs.take rP) (by simp [hlen]) nF (Nat.le_refl _) (allVs.drop rP)).mpr
        (hTakeFbs.symm ▸ h2)
      exact hTakeFbsSh ▸ h0
  -- Prove `WellDenotedV V ρ genA0` and membership in `piTeleR ℓ ...` via `wellDenotedV_mkLamsAV`!
  have hGenWdMem : ∀ ρ : Nat → V,
      WellDenotedV V ρ genA0 ∧
      interp V ρ genA0 ∈ˢ
        piTeleR ℓ (teleOfFields ρ (pr.preBs.map (·.2.2))) fun preVals =>
          let pVals := preVals.take spec.nP
          let slotVs := preVals.drop spec.nP
          let σB := consList pVals ρ
          piTeleR ℓ (teleOfFields σB (ctd.fBs.map (·.2.2))) fun fs =>
            appList (slotVs.getD cd.mSlot pt)
              (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) := by
    intro ρ
    let B_all : List V → V := fun allVs =>
      let preVals := allVs.take rP
      let fs := allVs.drop rP
      let pVals := preVals.take spec.nP
      let slotVs := preVals.drop spec.nP
      let σB := consList pVals ρ
      appList (slotVs.getD cd.mSlot pt)
        (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs])
    have hBvarWd : ∀ (σ : Nat → V) (idx : Nat), WellDenotedV V σ (.bvar idx) :=
      fun σ idx => ⟨WellDenoted_bvar V σ idx ▸ trivial, AnnotValid_bvar V σ idx ▸ trivial⟩
    have hLam := wellDenotedV_mkLamsAV (ds := dsAll)
      (body := AnnotTerm.mkAppN (.bvar (rP + nF - 1 - (spec.nP + s)))
        ((List.range nF).map (fun i => AnnotTerm.bvar (nF - 1 - i)) ++ ihLams))
      (ρ := ρ) (B := B_all)
      (fun q p hp pre hpre => by
        by_cases hq : q < rP
        · rw [List.getElem?_append_left (by simp; exact hq), List.getElem?_map] at hp
          cases hpr : pr.preBs[q]? with
          | none => simp [hpr] at hp
          | some p' =>
            simp only [hpr, Option.map_some, Option.some.injEq] at hp; subst hp
            have hpre0 : SpineFit ρ ((pr.preBs.take q).map (·.2.2)) pre := by
              have htk : (dsAll.take q).map (·.2) = (pr.preBs.take q).map (·.2.2) := by
                dsimp only [dsAll]
                rw [List.take_append_of_le_length (by simp; omega), List.map_take, List.map_map, List.map_take]; rfl
              rwa [htk] at hpre
            have hRecWd := (pr.hRecTy c hc).2.2.2.2.2.1 ρ
            rw [pr.hGtyAShape c hc] at hRecWd
            let gtyBs : List (Nat × Nat × AnnotTerm) :=
              pr.preBs ++ (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)) ++
                [(0, bit, AnnotTerm.mkAppN (m.acval cd.ci.ind ψC)
                  (cd.dsAs.map (·.liftN (Δ + cd.ci.nIdx) 0) ++
                    (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))]
            have hqAll : gtyBs[q]? = some p' := by
              dsimp only [gtyBs]
              rw [List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left hq]; exact hpr
            have htkAll : (gtyBs.take q).map (·.2.2) = (pr.preBs.take q).map (·.2.2) := by
              dsimp only [gtyBs]
              rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
                List.take_append_of_le_length (Nat.le_of_lt hq)]
            exact (wellDenotedV_mkPisAV_elim hRecWd).1 q p' hqAll pre (htkAll.symm ▸ hpre0)
        · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map] at hp
          simp only [List.length_map] at hp
          let q' := q - rP
          have hq'Eq : q - pr.preBs.length = q' := rfl
          rw [hq'Eq] at hp
          cases hf : fBsSh[q']? with
          | none => rw [hf] at hp; exact nomatch hp
          | some p' =>
            rw [hf, Option.map_some, Option.some.injEq] at hp; subst hp
            have hq'Lt : q' < nF := by
              have := (List.getElem?_eq_some_iff.mp hf).1; simp [fBsSh, ctd.hfBsLen] at this; exact this
            have hp'Eq : p'.2.2 = (ctd.fBs[q']'(ctd.hfBsLen.symm ▸ hq'Lt)).2.2.liftN Δ q' := by
              simp only [fBsSh, List.getElem?_map, List.getElem?_zipIdx] at hf
              rw [List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hq'Lt)] at hf
              simp only [Option.map_some, Nat.zero_add, Option.some.injEq] at hf
              rw [← hf]
            rw [hp'Eq]
            have htkEq : (dsAll.take q).map (·.2) = pr.preBs.map (·.2.2) ++ (fBsSh.take q').map (·.2.2) := by
              dsimp only [dsAll]
              rw [List.take_append, List.take_of_length_le (by simp; omega), List.map_append,
                List.map_map, List.map_take, List.map_map]; simp [q']; rfl
            rw [htkEq] at hpre
            have hpreLen : pre.length = rP + q' := by
              have h0 := hpre.length_eq
              simp only [fBsSh, List.length_append, List.length_map, List.length_take, List.length_zipIdx,
                ctd.hfBsLen] at h0; omega
            have hspl : pre = pre.take rP ++ pre.drop rP := (List.take_append_drop _ _).symm
            rw [hspl] at hpre
            have hsp' := (spineFit_append_iff (by simp [hpreLen, rP])).mp hpre
            have hpFit := spineFit_paramAs_of_pre pr hsp'.1
            have hfsPre := (hFbsIff ρ (pre.take rP) (by simp [hpreLen]) q' (Nat.le_of_lt hq'Lt) (pre.drop rP)).mp hsp'.2
            have hwd0 := (wellDenotedV_mkPisAV_elim (ctd.hSem ρ ((pre.take rP).take spec.nP) hpFit).1).1 q'
              (ctd.fBs[q']'(ctd.hfBsLen.symm ▸ hq'Lt)) (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hq'Lt))
              (pre.drop rP) hfsPre
            have htakeSplit : pre.take rP = (pre.take rP).take spec.nP ++ (pre.take rP).drop spec.nP :=
              (List.take_append_drop _ _).symm
            rw [hspl, consList_append, htakeSplit, consList_append]
            have hdropL : (pre.drop rP).length = q' := by simp [hpreLen]
            have hslotL : ((pre.take rP).drop spec.nP).length = Δ := by simp [hpreLen, hrPEq]
            have h1 := wellDenotedV_liftN_consList_skip (pre.drop rP) ((pre.take rP).drop spec.nP)
              (consList ((pre.take rP).take spec.nP) ρ) (ctd.fBs[q']'(ctd.hfBsLen.symm ▸ hq'Lt)).2.2
            rw [hdropL, hslotL] at h1
            exact h1.mpr hwd0)
      (fun allVs hall => by
        obtain ⟨hallLen, hpreFit, hFsFit⟩ := (hSpAllIff ρ allVs).mp hall
        let preVals := allVs.take rP
        let fs := allVs.drop rP
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        let σAll := consList allVs ρ
        have hpreLen : preVals.length = rP := by simp [preVals, hallLen]
        have hfsLen : fs.length = nF := by simp [fs, hallLen]
        have hpreSplit : preVals = pVals ++ slotVs := (List.take_append_drop _ _).symm
        have hpLen : pVals.length = spec.nP := by simp [pVals, hpreLen, hrPEq]
        have hslotLen : slotVs.length = Δ := by simp [slotVs, hpreLen, hrPEq]
        have hallSplit : allVs = preVals ++ fs := (List.take_append_drop _ _).symm
        have hσAll : σAll = consList fs (consList preVals ρ) := by
          dsimp only [σAll]; rw [hallSplit, consList_append]
        have hpFit : SpineFit ρ rb.paramAs pVals := spineFit_paramAs_of_pre pr hpreFit
        have hsLt : s < Δ := (pr.hMinSlotOf c hc j hj).1
        have hSlotEqOf : ∀ q, q < s → ((preVals.take (spec.nP + s)).drop spec.nP).getD q pt = slotVs.getD q pt := by
          intro q hq
          simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take_of_lt (by omega : spec.nP + q < spec.nP + s)]
        obtain ⟨minA, hminAt, hminSem⟩ := pr.hMinSlot c hc j hj
        have hPreTakeFit : SpineFit ρ ((pr.preBs.take (spec.nP + s)).map (·.2.2)) (preVals.take (spec.nP + s)) := by
          have h0 := spineFit_take (i := spec.nP + s) hpreFit (by rw [List.length_map, pr.hPreLenEq]; dsimp only [Δ] at hsLt; omega)
          rwa [← List.map_take] at h0
        have hMinMem0 : slotVs.getD s pt ∈ˢ interp V (consList (preVals.take (spec.nP + s)) ρ) minA := by
          have h0 := spineFit_getElem hpreFit (spec.nP + s) (by dsimp only [preVals] at hpreLen; omega)
            (by rw [List.length_map, pr.hPreLenEq]; dsimp only [Δ] at hsLt; omega)
          rw [List.getElem_map] at h0
          have hmEq : pr.preBs[spec.nP + s]'(by rw [pr.hPreLenEq]; dsimp only [Δ] at hsLt; omega) = (0, bit, minA) :=
            Option.some.inj ((List.getElem?_eq_getElem (by rw [pr.hPreLenEq]; dsimp only [Δ] at hsLt; omega)).symm.trans hminAt)
          rw [hmEq] at h0
          have hslEq : preVals[spec.nP + s]'(by omega) = slotVs.getD s pt := by
            simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop,
              List.getElem?_eq_getElem (by omega : spec.nP + s < preVals.length), Option.getD_some]
          rwa [hslEq] at h0
        have hMinEq := (hminSem ρ (preVals.take (spec.nP + s)) hPreTakeFit).2
        have hTakePreP : (preVals.take (spec.nP + s)).take spec.nP = pVals := by
          dsimp only [pVals]; rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [hTakePreP] at hMinEq
        rw [hMinEq] at hMinMem0
        have hMinVarVal : interp V σAll (.bvar (rP + nF - 1 - (spec.nP + s))) = slotVs.getD s pt := by
          rw [interp_bvar, hσAll, consList_get_ge _ _ _ (by omega), hfsLen,
            show rP + nF - 1 - (spec.nP + s) - nF = preVals.length - 1 - (spec.nP + s) by omega,
            consList_getElem _ _ _ (by omega)]
          simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop,
            List.getElem?_eq_getElem (by omega : spec.nP + s < preVals.length), Option.getD_some]
        have hFVarsVal : ((List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i)).map (interp V σAll) = fs := by
          apply List.ext_getElem (by simp [hfsLen])
          intro k h1 h2
          rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar, hσAll, ← hfsLen, consList_getElem]
        have hSemFs := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
        have hisFitC : SpineFit σB (cd.idxBs.map (·.2.2)) (ctd.resIdxAs.map (interp V (consList fs σB))) :=
          ((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemFs.2.1
        have hMajMemC : cd.D.inj ψC cd.mc j fs ∈ˢ (blockAlgebra u h φC rb pr ρ preVals).major ⟨c, hc⟩
            (ctd.resIdxAs.map (interp V (consList fs σB))) :=
          ctor_inj_mem_carrier ctd hpFit hFsFit
        have hAfterF := wellDenotedV_mkAppN_of_piTeleR (ℓ := ℓ)
          (T := teleOfFields σB (ctd.fBs.map (·.2.2)))
          (f := .bvar (rP + nF - 1 - (spec.nP + s)))
          (args := (List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i))
          (hBvarWd _ _) (hMinVarVal.symm ▸ hMinMem0)
          (fun a ha => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
          (by rw [hFVarsVal]; exact (fitsS_teleOfFields (V := V) (ρ := σB)).mpr hFsFit)
          (fun h0 bs hbs => by
            have hRecsMem0 : ∀ (As : List V) (B0 : V), (B0 ∈ˢ (univZero : V)) →
                As.foldr (fun A acc => piR 0 A fun _ => acc) B0 ∈ˢ (univZero : V) := by
              intro As B0 hB0; induction As with | nil => exact hB0 | cons _ _ _ => exact piR_zero_mem_univZero
            dsimp only
            dsimp only [ℓ] at h0
            rw [h0]
            refine hRecsMem0 _ _ ?_
            rw [hSlotEqOf cd.mSlot (pr.hMinSlotOf c hc j hj).2.2.1]
            have hBsFit := (fitsS_teleOfFields (V := V) (ρ := σB)).mp hbs
            have hSemB := (ctd.hSem ρ pVals hpFit).2.2.2.1 bs hBsFit
            have hisB := ((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemB.2.1
            have hMajB := ctor_inj_mem_carrier ctd hpFit hBsFit
            have hResU := blockAlgebra_result_mem_univ u h φC rb pr ρ preVals hpreFit
              ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList bs σB)), cd.D.inj ψC cd.mc j bs⟩
              (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hisB) hMajB)
            change appList (slotVs.getD cd.mSlot pt) _ ∈ˢ (univ ℓ : V) at hResU
            dsimp only [ℓ] at hResU
            rwa [h0, univ_zero] at hResU)
        rw [hFVarsVal] at hAfterF
        -- Each `ihLams[l]` is `WellDenotedV` and inhabits its `recTys[l]`!
        have hIhOk : ∀ (l : Nat) (hl : l < recs.length),
            let rc := recs[l]'hl
            let ihL := ihLams[l]'(hihLen.symm ▸ hl)
            let recTy :=
              if hRec : rc.1 < nF ∧ rc.2.1 < Kr ∧ ctd.x.kinds[rc.1]? = some (ClassField.recursive rc.2.1 rc.2.2) then
                let rfs := pr.rfsOf c hc j hj rc.1 rc.2.1 rc.2.2 hRec.1 hRec.2.1 hRec.2.2
                let cdT := pr.cdOf rc.2.1 hRec.2.1
                let motT := ((preVals.take (spec.nP + s)).drop spec.nP).getD cdT.mSlot pt
                piTeleR ℓ (teleOfFields (consList (fs.take rc.1) σB) (rfs.xBs0.map (·.2.2))) fun xs =>
                  appList motT
                    (rfs.idxAs0.map (interp V (consList xs (consList (fs.take rc.1) σB))) ++
                      [appList (fs.getD rc.1 pt) xs])
              else pt
            WellDenotedV V σAll ihL ∧ interp V σAll ihL ∈ˢ recTy := by
          intro l hl
          rcases hrecEq : recs[l] with ⟨i', t', tl'⟩
          obtain ⟨hRec, hihLAt⟩ := hihAt l i' t' tl' (hrecEq ▸ List.getElem?_eq_getElem hl)
          have hihLEq : ihLams[l]'(hihLen.symm ▸ hl) = _ :=
            Option.some.inj ((List.getElem?_eq_getElem (hihLen.symm ▸ hl)).symm.trans hihLAt)
          dsimp only
          rw [hihLEq, dif_pos hRec]
          let rfs := pr.rfsOf c hc j hj i' t' tl' hRec.1 hRec.2.1 hRec.2.2
          let cdT := pr.cdOf t' hRec.2.1
          have hFsTakeFit : SpineFit σB ((ctd.fBs.take i').map (·.2.2)) (fs.take i') := by
            have h0 := spineFit_take (i := i') hFsFit (by rw [List.length_map, ctd.hfBsLen]; omega)
            rwa [← List.map_take] at h0
          obtain ⟨hXbv, hIdxBv⟩ := recFieldSem_bvarsBelow rfs hRec.1 hRec.2.2
          obtain ⟨hTargWd, hTargEq⟩ := rfs.hFieldSem ρ pVals hpFit (fs.take i') hFsTakeFit
          have hMotT : ((preVals.take (spec.nP + s)).drop spec.nP).getD cdT.mSlot pt =
              (blockAlgebra u h φC rb pr ρ preVals).motive ⟨t', hRec.2.1⟩ :=
            hSlotEqOf cdT.mSlot ((pr.hMinSlotOf c hc j hj).2.2.2 i' t' tl' hRec.2.2 hRec.2.1)
          let dsLam : List (Nat × AnnotTerm) :=
            rfs.xBs0.zipIdx.map fun q => (bit, (q.1.2.2.liftN Δ (i' + q.2)).liftN (nF - i') q.2)
          have hXSpIff : ∀ (k : Nat) (hk : k ≤ tl') (xsPre : List V),
              SpineFit σAll ((dsLam.take k).map (·.2)) xsPre ↔
                SpineFit (consList (fs.take i') σB) ((rfs.xBs0.take k).map (·.2.2)) xsPre := by
            intro k hk xsPre
            induction k generalizing xsPre with
            | zero => cases xsPre <;> simp [SpineFit]
            | succ k ih =>
              have hkLt : k < tl' := by omega
              have htk1 : (dsLam.take (k + 1)).map (·.2) =
                  (dsLam.take k).map (·.2) ++
                    [((rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2.liftN Δ (i' + k)).liftN (nF - i') k] := by
                rw [List.take_succ_eq_append_getElem (by simp [dsLam, rfs.hxBsLen]; exact hkLt),
                  List.map_append, List.map_singleton]; simp [dsLam]
              have htk2 : (rfs.xBs0.take (k + 1)).map (·.2.2) =
                  (rfs.xBs0.take k).map (·.2.2) ++ [(rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2] := by
                rw [List.take_succ_eq_append_getElem (rfs.hxBsLen.symm ▸ hkLt), List.map_append, List.map_singleton]
              rw [htk1, htk2]
              have hIntEq : ∀ (ys : List V), ys.length = k →
                  interp V (consList ys σAll)
                    (((rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2.liftN Δ (i' + k)).liftN (nF - i') k) =
                  interp V (consList ys (consList (fs.take i') σB))
                    (rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2 := fun ys hys => by
                rw [hσAll, hpreSplit]
                exact interp_liftN_recField_eq hys hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1)
                  (hXbv k _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hkLt)))
              constructor
              · intro hsp
                have hlen : xsPre.length = k + 1 := by
                  have h0 := hsp.length_eq
                  simp only [dsLam, List.length_append, List.length_map, List.length_take,
                    List.length_zipIdx, List.length_singleton, rfs.hxBsLen] at h0; omega
                have hxsplit : xsPre = xsPre.take k ++ [xsPre[k]'(by omega)] := by
                  rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
                rw [hxsplit] at hsp ⊢
                have hsp' := (spineFit_append_iff (by simp [dsLam, rfs.hxBsLen, hlen]; omega)).mp hsp
                refine (spineFit_append_iff (by simp [rfs.hxBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mp hsp'.1, ?_⟩
                have hEq := hIntEq (xsPre.take k) (by simp [hlen])
                simpa [SpineFit, hEq] using hsp'.2
              · intro hsp
                have hlen : xsPre.length = k + 1 := by
                  have h0 := hsp.length_eq
                  simp only [List.length_append, List.length_map, List.length_take,
                    List.length_singleton, rfs.hxBsLen] at h0; omega
                have hxsplit : xsPre = xsPre.take k ++ [xsPre[k]'(by omega)] := by
                  rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
                rw [hxsplit] at hsp ⊢
                have hsp' := (spineFit_append_iff (by simp [rfs.hxBsLen, hlen]; omega)).mp hsp
                refine (spineFit_append_iff (by simp [dsLam, rfs.hxBsLen, hlen]; omega)).mpr ⟨(ih (by omega) _).mpr hsp'.1, ?_⟩
                have hEq := hIntEq (xsPre.take k) (by simp [hlen])
                simpa [SpineFit, hEq] using hsp'.2
          have hTakeDsLam : dsLam.take tl' = dsLam := List.take_of_length_le (by simp [dsLam, rfs.hxBsLen])
          have hTakeXBs0 : rfs.xBs0.take tl' = rfs.xBs0 :=
            List.take_of_length_le (by rw [rfs.hxBsLen]; exact Nat.le_refl _)
          let B_ih : List V → V := fun xs =>
            (blockAlgebra u h φC rb pr ρ preVals).result
              ⟨⟨t', hRec.2.1⟩, rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))),
                appList (fs.getD i' pt) xs⟩
          have hLamIh := wellDenotedV_mkLamsAV (ds := dsLam) (ρ := σAll) (B := B_ih)
            (fun q p hp xsPre hxsPre => by
              simp only [dsLam, List.getElem?_map] at hp
              cases hz : rfs.xBs0.zipIdx[q]? with
              | none => rw [hz] at hp; exact nomatch hp
              | some pz =>
                rw [hz, Option.map_some, Option.some.injEq] at hp; subst hp
                have hqLt : q < tl' := by
                  have := (List.getElem?_eq_some_iff.mp hz).1; simp [rfs.hxBsLen] at this; exact this
                rw [List.getElem?_eq_getElem (by simp [rfs.hxBsLen]; exact hqLt), List.getElem_zipIdx,
                  Option.some.injEq] at hz; subst hz
                have hxsPre0 := (hXSpIff q (Nat.le_of_lt hqLt) xsPre).mp hxsPre
                have hxsLen : xsPre.length = q := by
                  rw [hxsPre0.length_eq, List.length_map, List.length_take, rfs.hxBsLen]; omega
                have hwd0 := (wellDenotedV_mkPisAV_elim hTargWd).1 q _
                  (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hqLt)) xsPre hxsPre0
                simp only [Nat.zero_add]; rw [hσAll, hpreSplit]
                exact (wdV_liftN_recField_iff hxsLen hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1)
                  (hXbv q _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hqLt)))).mpr hwd0)
            (fun xs hxs => by
              have hxs0 : SpineFit (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2)) xs :=
                hTakeXBs0 ▸ (hXSpIff tl' (Nat.le_refl _) xs).mp (hTakeDsLam.symm ▸ hxs)
              have hxsLen : xs.length = tl' := by rw [hxs0.length_eq, List.length_map, rfs.hxBsLen]
              have hRecFit := recFieldSem_idx_fit rfs hRec.1 hpFit hFsTakeFit hxs0
              have hi'Fbs : i' < ctd.fBs.length := by rw [ctd.hfBsLen]; exact hRec.1
              have hi'Fs : i' < fs.length := by have := hRec.1; omega
              have hfiMem : fs.getD i' pt ∈ˢ interp V (consList (fs.take i') σB) (ctd.fBs.getD i' default).2.2 := by
                have h0 := spineFit_getElem hFsFit i' hi'Fs (by rw [List.length_map]; exact hi'Fbs)
                have hgetF : (ctd.fBs.map (·.2.2))[i']'(by rw [List.length_map]; exact hi'Fbs) =
                    (ctd.fBs[i']'hi'Fbs).2.2 := List.getElem_map ..
                rw [hgetF] at h0
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'Fs,
                  List.getElem?_eq_getElem hi'Fbs, Option.getD_some]
                exact h0
              have hfiMemTarg : fs.getD i' pt ∈ˢ interp V (consList (fs.take i') σB)
                  (mkPisAV rfs.xBs0 (AnnotTerm.mkAppN (m.acval cdT.ci.ind
                      (Level.substFn φC cdT.cvC.levelParams cdT.ci.lvls))
                    (cdT.dsAs.map (·.liftN (i' + tl') 0) ++ rfs.idxAs0))) := hTargEq ▸ hfiMem
              let σX := consList xs σAll
              have hfiBvar : interp V σX (.bvar (nF - 1 - i' + tl')) = fs.getD i' pt := by
                rw [interp_bvar]; dsimp only [σX]; rw [hσAll,
                  consList_get_ge _ _ _ (by omega), hxsLen,
                  show nF - 1 - i' + tl' - tl' = fs.length - 1 - i' by omega,
                  consList_getElem _ _ _ hi'Fs,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'Fs, Option.getD_some]
              have hXVarsVal : ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q)).map (interp V σX) = xs := by
                apply List.ext_getElem (by simp [hxsLen])
                intro q h1 h2
                rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
                dsimp only [σX]; rw [← hxsLen, consList_getElem]
              have hMajWd : WellDenotedV V σX
                  (AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                    ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))) :=
                (wellDenotedV_mkAppN_of_mkPisAV_gen (by simp [rfs.hxBsLen]) hTargWd (hBvarWd _ _)
                  (hfiBvar.symm ▸ hfiMemTarg)
                  (fun a ha => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
                  (by rw [hXVarsVal]; exact hxs0)).1
              have hMajVal : interp V σX
                  (AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                    ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))) =
                  appList (fs.getD i' pt) xs := by
                rw [interp_mkAppN, hfiBvar, ← List.foldl_map, hXVarsVal]; rfl
              have hPreVarsX : ((List.range rP).map fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)).map (interp V σX) =
                  preVals := by
                apply List.ext_getElem (by simp [hpreLen])
                intro q h1 h2
                rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
                dsimp only [σX]; rw [hσAll, consList_get_ge _ _ _ (by omega), hxsLen,
                  consList_get_ge _ _ _ (by omega), hfsLen,
                  show rP + nF + tl' - 1 - q - tl' - nF = preVals.length - 1 - q by omega, consList_getElem]
              have hIdxLeafWd := (wellDenotedV_mkPisAV_elim hTargWd).2.1 xs hxs0
              have hIdxXWd : ∀ a ∈ rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl'),
                  WellDenotedV V σX a := by
                intro a ha
                obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
                have h0 := (wellDenotedV_mkAppN_inv hIdxLeafWd).2 a0 (List.mem_append_right _ ha0)
                dsimp only [σX]; rw [hσAll, hpreSplit]
                exact (wdV_liftN_recField_iff hxsLen hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1)
                  (hIdxBv a0 ha0)).mpr h0
              have hIdxXVal : (rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl')).map (interp V σX) =
                  rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))) := by
                rw [List.map_map]; apply List.map_congr_left; intro a0 ha0
                simp only [Function.comp_apply, σX]; rw [hσAll, hpreSplit]
                exact interp_liftN_recField_eq hxsLen hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1) (hIdxBv a0 ha0)
              have hLeafFacts := (blockRecLeaf_facts u h ψ σX).1 t' hRec.2.1
              have hLeafMemρ : interp V σX (blockRecLeaf u h t' ψ) ∈ˢ interp V ρ (pr.gtyAOf t' hRec.2.1) := by
                have hEqGty : interp V σX (pr.gtyAOf t' hRec.2.1) = interp V ρ (pr.gtyAOf t' hRec.2.1) :=
                  interp_congr_bvarsBelow (pre := []) (pr.hRecTy t' hRec.2.1).2.2.2.2.1
                have hLF1 := hLeafFacts.1
                rwa [hEqGty] at hLF1
              have hCall := recApp_wd_and_mem pr hRec.2.1 hpreFit hRecFit.1 hLeafFacts.2 hLeafMemρ
                (fun a ha => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; exact hBvarWd _ _)
                hPreVarsX hIdxXWd hIdxXVal hMajWd (hMajVal.symm ▸ hRecFit.2 _ hfiMem)
              exact ⟨hCall.1, by simpa only [hMajVal, B_ih] using hCall.2⟩)
            (fun q p hp hp0 => by
              refine ⟨fun b hb => ?_, fun xs hxs => ?_⟩
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hb)
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hp)
                exact hp0
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hp)
                have hℓ0 : ℓ = 0 := hbitIff.mp hp0
                have hxs0 : SpineFit (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2)) xs :=
                  hTakeXBs0 ▸ (hXSpIff tl' (Nat.le_refl _) xs).mp (hTakeDsLam.symm ▸ hxs)
                have hRecFit := recFieldSem_idx_fit rfs hRec.1 hpFit hFsTakeFit hxs0
                have hi'Fbs : i' < ctd.fBs.length := by rw [ctd.hfBsLen]; exact hRec.1
                have hi'Fs : i' < fs.length := by have := hRec.1; omega
                have hfiMem : fs.getD i' pt ∈ˢ interp V (consList (fs.take i') σB) (ctd.fBs.getD i' default).2.2 := by
                  have h0 := spineFit_getElem hFsFit i' hi'Fs (by rw [List.length_map]; exact hi'Fbs)
                  have hgetF : (ctd.fBs.map (·.2.2))[i']'(by rw [List.length_map]; exact hi'Fbs) =
                      (ctd.fBs[i']'hi'Fbs).2.2 := List.getElem_map ..
                  rw [hgetF] at h0
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'Fs,
                    List.getElem?_eq_getElem hi'Fbs, Option.getD_some]
                  exact h0
                have hResU := blockAlgebra_result_mem_univ u h φC rb pr ρ preVals hpreFit
                  ⟨⟨t', hRec.2.1⟩, rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))),
                    appList (fs.getD i' pt) xs⟩
                  (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hRecFit.1) (hRecFit.2 _ hfiMem))
                change B_ih xs ∈ˢ (univ ℓ : V) at hResU
                rwa [hℓ0, univ_zero] at hResU)
          refine ⟨hLamIh.1, ?_⟩
          have hPiEq : piRTele σAll dsLam B_ih =
              piTeleR ℓ (teleOfFields (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2))) B_ih := by
            rw [piRTele_eq_piTeleR (ℓ := ℓ) (fun d hd => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
            have hTeleEq : ∀ (k : Nat) (hk : k ≤ tl') (pre : List V), pre.length = k →
                piTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
                  (fun rest => B_ih (pre ++ rest)) =
                piTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB))
                  ((rfs.xBs0.drop k).map (·.2.2))) (fun rest => B_ih (pre ++ rest)) := by
              intro k hk
              have : ∀ (m0 : Nat), m0 = tl' - k → ∀ (pre : List V), pre.length = k →
                  piTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
                    (fun rest => B_ih (pre ++ rest)) =
                  piTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB))
                    ((rfs.xBs0.drop k).map (·.2.2))) (fun rest => B_ih (pre ++ rest)) := by
                intro m0; induction m0 generalizing k with
                | zero =>
                  intro hm0 pre _
                  have hge1 : dsLam.length ≤ k := by simp [dsLam, rfs.hxBsLen]; omega
                  have hge2 : rfs.xBs0.length ≤ k := by rw [rfs.hxBsLen]; omega
                  rw [List.drop_of_length_le hge1, List.drop_of_length_le hge2, List.map_nil, List.map_nil]; rfl
                | succ m0 ih =>
                  intro hm0 pre hpreL
                  have hkLt : k < tl' := by omega
                  rw [List.drop_eq_getElem_cons (l := dsLam) (by simp [dsLam, rfs.hxBsLen]; exact hkLt),
                    List.drop_eq_getElem_cons (l := rfs.xBs0) (by rw [rfs.hxBsLen]; exact hkLt), List.map_cons, List.map_cons]
                  simp only [teleOfFields, piTeleR_cons]
                  have hDomEq : interp V (consList pre σAll) (dsLam[k]'(by simp [dsLam, rfs.hxBsLen]; exact hkLt)).2 =
                      interp V (consList pre (consList (fs.take i') σB))
                        (rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2 := by
                    simp only [dsLam, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
                    rw [hσAll, hpreSplit]
                    exact interp_liftN_recField_eq hpreL hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1)
                      (hXbv k _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hkLt)))
                  rw [hDomEq]
                  refine piR_congr fun x _ => ?_
                  have ih1 := ih (k := k + 1) (by omega) (by omega) (pre ++ [x]) (by simp [hpreL])
                  simpa only [consList_append, consList_cons, consList_nil, List.append_assoc,
                    List.singleton_append] using ih1
              exact this (tl' - k) rfl
            have h0 := hTeleEq 0 (Nat.zero_le _) [] rfl
            simp only [List.drop, consList_nil, List.nil_append] at h0; exact h0
          have hMem := hLamIh.2
          rw [hPiEq] at hMem
          change _ ∈ˢ piTeleR ℓ (teleOfFields (consList (fs.take i') σB) (rfs.xBs0.map (·.2.2))) (fun xs =>
            appList ((blockAlgebra u h φC rb pr ρ preVals).motive ⟨t', hRec.2.1⟩)
              (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i') σB))) ++
                [appList (fs.getD i' pt) xs])) at hMem
          rw [← hMotT] at hMem
          exact hMem
        have hFinal := wellDenotedV_mkAppN_of_foldr_piR (args := ihLams)
          (by rw [List.length_map]; exact hihLen) hAfterF.1 hAfterF.2
          (fun a ha => by
            obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp ha
            exact (hIhOk l (hihLen ▸ hl)).1)
          (fun l h1 h2 => by
            rw [List.getElem_map]
            exact (hIhOk l (hihLen ▸ h1)).2)
          (fun h0 => by
            rw [hSlotEqOf cd.mSlot (pr.hMinSlotOf c hc j hj).2.2.1]
            have hResU := blockAlgebra_result_mem_univ u h φC rb pr ρ preVals hpreFit
              ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList fs σB)), cd.D.inj ψC cd.mc j fs⟩
              (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hisFitC) hMajMemC)
            change appList (slotVs.getD cd.mSlot pt) _ ∈ˢ (univ ℓ : V) at hResU
            dsimp only [ℓ] at hResU
            rwa [h0, univ_zero] at hResU)
        have hAppAppend : ∀ (f : AnnotTerm) (xs ys : List AnnotTerm),
            AnnotTerm.mkAppN f (xs ++ ys) = AnnotTerm.mkAppN (AnnotTerm.mkAppN f xs) ys := by
          intro f xs ys; induction xs generalizing f with | nil => rfl | cons x xs ih => exact ih (.app f x)
        rw [hAppAppend]
        rw [hSlotEqOf cd.mSlot (pr.hMinSlotOf c hc j hj).2.2.1] at hFinal
        exact hFinal)
      (fun q p hp hp0 => by
        have hℓ0 : ℓ = 0 := (hdsAllBit p (List.mem_of_getElem? hp)).mp hp0
        refine ⟨fun b hb => (hdsAllBit b (List.mem_of_mem_drop hb)).mpr hℓ0, fun allVs hall => ?_⟩
        obtain ⟨hallLen, hpreFit, hFsFit⟩ := (hSpAllIff ρ allVs).mp hall
        let preVals := allVs.take rP
        let fs := allVs.drop rP
        let pVals := preVals.take spec.nP
        let σB := consList pVals ρ
        have hpFit := spineFit_paramAs_of_pre pr hpreFit
        have hSemFs := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
        have hisFitC := ((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hSemFs.2.1
        have hMajMemC := ctor_inj_mem_carrier ctd hpFit hFsFit
        have hResU := blockAlgebra_result_mem_univ u h φC rb pr ρ preVals hpreFit
          ⟨⟨c, hc⟩, ctd.resIdxAs.map (interp V (consList fs σB)), cd.D.inj ψC cd.mc j fs⟩
          (.intro ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hisFitC) hMajMemC)
        change B_all allVs ∈ˢ (univ ℓ : V) at hResU
        rwa [hℓ0, univ_zero] at hResU)
    refine ⟨hLam.1, ?_⟩
    have hPiEq : piRTele ρ dsAll B_all =
        piTeleR ℓ (teleOfFields ρ (pr.preBs.map (·.2.2))) fun preVals =>
          let pVals := preVals.take spec.nP
          let slotVs := preVals.drop spec.nP
          let σB := consList pVals ρ
          piTeleR ℓ (teleOfFields σB (ctd.fBs.map (·.2.2))) fun fs =>
            appList (slotVs.getD cd.mSlot pt)
              (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψC cd.mc j fs]) := by
      rw [piRTele_eq_piTeleR (ℓ := ℓ) hdsAllBit, hDsAllMap]
      -- Split `teleOfFields ρ (pre ++ fBsSh)` into outer `pre` and inner `fBsSh`
      have hSplitTele : ∀ (As Bs : List AnnotTerm) (τ : Nat → V) (F : List V → V),
          piTeleR ℓ (teleOfFields τ (As ++ Bs)) F =
            piTeleR ℓ (teleOfFields τ As) fun xs =>
              piTeleR ℓ (teleOfFields (consList xs τ) Bs) fun ys => F (xs ++ ys) := by
        intro As; induction As with
        | nil => intro Bs τ F; simp [teleOfFields]
        | cons a As ih =>
          intro Bs τ F
          simp only [List.cons_append, teleOfFields, piTeleR_cons]
          refine piR_congr fun x _ => ?_
          rw [ih Bs (cons x τ) (fun rest => F (x :: rest))]
          refine piTeleR_congr ℓ _ fun xs _ => ?_
          simp only [consList_cons]
      rw [hSplitTele]
      refine piTeleR_congr ℓ _ fun preVals hpre => ?_
      have hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals :=
        (fitsS_teleOfFields (V := V) (ρ := ρ)).mp hpre
      have hpreLen : preVals.length = rP := by rw [hpreFit.length_eq, List.length_map]
      have hpreSplit : preVals = preVals.take spec.nP ++ preVals.drop spec.nP :=
        (List.take_append_drop _ _).symm
      have hslotLen : (preVals.drop spec.nP).length = Δ := by simp [hpreLen, hrPEq]
      -- Compare `teleOfFields (consList preVals ρ) (fBsSh.map (·.2.2))` with `ctd.fBs.map (·.2.2)`
      have hInnerEq : ∀ (k : Nat) (hk : k ≤ nF) (pre : List V), pre.length = k →
          piTeleR ℓ (teleOfFields (consList pre (consList preVals ρ)) ((fBsSh.drop k).map (·.2.2)))
            (fun rest => B_all (preVals ++ (pre ++ rest))) =
          piTeleR ℓ (teleOfFields (consList pre (consList (preVals.take spec.nP) ρ)) ((ctd.fBs.drop k).map (·.2.2)))
            (fun rest => appList ((preVals.drop spec.nP).getD cd.mSlot pt)
              (ctd.resIdxAs.map (interp V (consList (pre ++ rest) (consList (preVals.take spec.nP) ρ))) ++
                [cd.D.inj ψC cd.mc j (pre ++ rest)])) := by
        intro k hk
        have : ∀ (m0 : Nat), m0 = nF - k → ∀ (pre : List V), pre.length = k →
            piTeleR ℓ (teleOfFields (consList pre (consList preVals ρ)) ((fBsSh.drop k).map (·.2.2)))
              (fun rest => B_all (preVals ++ (pre ++ rest))) =
            piTeleR ℓ (teleOfFields (consList pre (consList (preVals.take spec.nP) ρ)) ((ctd.fBs.drop k).map (·.2.2)))
              (fun rest => appList ((preVals.drop spec.nP).getD cd.mSlot pt)
                (ctd.resIdxAs.map (interp V (consList (pre ++ rest) (consList (preVals.take spec.nP) ρ))) ++
                  [cd.D.inj ψC cd.mc j (pre ++ rest)])) := by
          intro m0; induction m0 generalizing k with
          | zero =>
            intro hm0 pre _
            rw [List.drop_of_length_le (by simp [fBsSh, ctd.hfBsLen]; omega),
              List.drop_of_length_le (by rw [ctd.hfBsLen]; omega), List.map_nil]
            simp only [teleOfFields, piTeleR_nil, List.append_nil, B_all,
              List.take_left' hpreLen, List.drop_left' hpreLen]
          | succ m0 ih =>
            intro hm0 pre hpreL
            have hkLt : k < nF := by omega
            rw [List.drop_eq_getElem_cons (l := fBsSh) (by simp [fBsSh, ctd.hfBsLen]; exact hkLt),
              List.drop_eq_getElem_cons (l := ctd.fBs) (by rw [ctd.hfBsLen]; exact hkLt), List.map_cons, List.map_cons]
            simp only [teleOfFields, piTeleR_cons]
            have hDomEq : interp V (consList pre (consList preVals ρ))
                (fBsSh[k]'(by simp [fBsSh, ctd.hfBsLen]; exact hkLt)).2.2 =
                interp V (consList pre (consList (preVals.take spec.nP) ρ))
                  (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2 := by
              simp only [fBsSh, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
              have h1 := interp_liftN_consList_skip pre (preVals.drop spec.nP)
                (consList (preVals.take spec.nP) ρ) (ctd.fBs[k]'(ctd.hfBsLen.symm ▸ hkLt)).2.2
              rw [hpreL, hslotLen] at h1
              conv => lhs; rw [hpreSplit, consList_append]
              exact h1
            rw [hDomEq]
            refine piR_congr fun x _ => ?_
            have ih1 := ih (k := k + 1) (by omega) (by omega) (pre ++ [x]) (by simp [hpreL])
            simpa only [consList_append, consList_cons, consList_nil, List.append_assoc,
              List.singleton_append] using ih1
        exact this (nF - k) rfl
      have h0 := hInnerEq 0 (Nat.zero_le _) [] rfl
      simp only [List.drop, consList_nil, List.nil_append] at h0
      exact h0
    have hMem := hLam.2
    rwa [hPiEq] at hMem
  refine ⟨genA0, hgenA0Den, fun ρ => (hGenWdMem ρ).1, fun ρ => (hGenWdMem ρ).2, ?_, ?_⟩
  · -- `ℓ = 0 → interp V ρ genA0 = pt`
    intro hℓ0 ρ
    have hNe : dsAll ≠ [] := by
      intro hNil
      have hlen : dsAll.length = rP + nF := by simp [dsAll, fBsSh, ctd.hfBsLen]; rfl
      have := cd.hMSlotLt
      rw [hNil, List.length_nil] at hlen; omega
    cases hds : dsAll with
    | nil => exact absurd hds hNe
    | cons d rest =>
      have hd0 : d.1 = 0 := (hdsAllBit d (hds ▸ .head _)).mpr hℓ0
      show interp V ρ (mkLamsAV dsAll _) = pt
      rw [hds, mkLamsAV, interp_lam, hd0, lamR_zero]
  · -- `ℓ ≠ 0`: exact β-evaluation to RHS of `blockRecLeaf_facts`!
    intro hℓNe ρ preVals fs pVals slotVs σB _ hpreFit hFsFit
    have hpreLen : preVals.length = rP := by rw [hpreFit.length_eq, List.length_map]
    have hfsLen : fs.length = nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    have hpreSplit : preVals = pVals ++ slotVs := (List.take_append_drop _ _).symm
    have hpLen : pVals.length = spec.nP := by simp [pVals, hpreLen, hrPEq]
    have hslotLen : slotVs.length = Δ := by simp [slotVs, hpreLen, hrPEq]
    have hsLt : s < Δ := (pr.hMinSlotOf c hc j hj).1
    have hallFit : SpineFit ρ (dsAll.map (·.2)) (preVals ++ fs) :=
      (hSpAllIff ρ (preVals ++ fs)).mpr ⟨by simp [hpreLen, hfsLen],
        by simpa [List.take_left' hpreLen] using hpreFit,
        by simpa [List.take_left' hpreLen, List.drop_left' hpreLen] using hFsFit⟩
    show appList (interp V ρ (mkLamsAV dsAll _)) (preVals ++ fs) = _
    rw [interp_mkLamsAV_eq_lamTeleR (ℓ := ℓ) hdsAllBit,
      appList_lamTeleR_pos hℓNe _ _ ((fitsS_teleOfFields (V := V) (ρ := ρ)).mpr hallFit)]
    let σAll := consList (preVals ++ fs) ρ
    have hσAll : σAll = consList fs (consList preVals ρ) := consList_append _ _ _
    rw [interp_mkAppN, ← List.foldl_map, List.map_append]
    have hMinVal : interp V σAll (.bvar (rP + nF - 1 - (spec.nP + s))) = slotVs.getD s pt := by
      rw [interp_bvar, hσAll, consList_get_ge _ _ _ (by omega), hfsLen,
        show rP + nF - 1 - (spec.nP + s) - nF = preVals.length - 1 - (spec.nP + s) by omega,
        consList_getElem _ _ _ (by omega)]
      simp only [slotVs, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : spec.nP + s < preVals.length), Option.getD_some]
    have hFVarsVal : ((List.range nF).map fun i => AnnotTerm.bvar (nF - 1 - i)).map (interp V σAll) = fs := by
      apply List.ext_getElem (by simp [hfsLen])
      intro k h1 h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar, hσAll, ← hfsLen, consList_getElem]
    rw [hMinVal, hFVarsVal]
    show appList (slotVs.getD s pt) (fs ++ ihLams.map (interp V σAll)) = _
    congr 2
    apply List.ext_getElem (by rw [List.length_map, List.length_map]; exact hihLen)
    intro l h1 h2
    have hl : l < recs.length := by simp [hihLen] at h1; exact h1
    rw [List.getElem_map, List.getElem_map]
    rcases hrecEq : recs[l] with ⟨i', t', tl'⟩
    obtain ⟨hRec, hihLAt⟩ := hihAt l i' t' tl' (hrecEq ▸ List.getElem?_eq_getElem hl)
    have hihLEq : ihLams[l]'(hihLen.symm ▸ hl) = _ :=
      Option.some.inj ((List.getElem?_eq_getElem (hihLen.symm ▸ hl)).symm.trans hihLAt)
    dsimp only
    rw [hihLEq, dif_pos hRec]
    let rfs := pr.rfsOf c hc j hj i' t' tl' hRec.1 hRec.2.1 hRec.2.2
    obtain ⟨hXbv, hIdxBv⟩ := recFieldSem_bvarsBelow rfs hRec.1 hRec.2.2
    let dsLam : List (Nat × AnnotTerm) :=
      rfs.xBs0.zipIdx.map fun p => (bit, (p.1.2.2.liftN Δ (i' + p.2)).liftN (nF - i') p.2)
    rw [interp_mkLamsAV_eq_lamTeleR (ℓ := ℓ) (fun d hd => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
    have hLamEq : ∀ (k : Nat) (hk : k ≤ tl') (pre : List V), pre.length = k →
        lamTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
          (fun rest => interp V (consList rest (consList pre σAll))
            (AnnotTerm.mkAppN (blockRecLeaf u h t' ψ)
              ((List.range rP).map (fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)) ++
                rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl') ++
                [AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                  ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))]))) =
        lamTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB)) ((rfs.xBs0.drop k).map (·.2.2)))
          (fun rest => appList (interp V ρ (blockRecLeaf u h t' ψ))
            (preVals ++ rfs.idxAs0.map (interp V (consList (pre ++ rest) (consList (fs.take i') σB))) ++
              [appList (fs.getD i' pt) (pre ++ rest)])) := by
      intro k hk
      have : ∀ (m0 : Nat), m0 = tl' - k → ∀ (pre : List V), pre.length = k →
          lamTeleR ℓ (teleOfFields (consList pre σAll) ((dsLam.drop k).map (·.2)))
            (fun rest => interp V (consList rest (consList pre σAll))
              (AnnotTerm.mkAppN (blockRecLeaf u h t' ψ)
                ((List.range rP).map (fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)) ++
                  rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl') ++
                  [AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
                    ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))]))) =
          lamTeleR ℓ (teleOfFields (consList pre (consList (fs.take i') σB)) ((rfs.xBs0.drop k).map (·.2.2)))
            (fun rest => appList (interp V ρ (blockRecLeaf u h t' ψ))
              (preVals ++ rfs.idxAs0.map (interp V (consList (pre ++ rest) (consList (fs.take i') σB))) ++
                [appList (fs.getD i' pt) (pre ++ rest)])) := by
        intro m0; induction m0 generalizing k with
        | zero =>
          intro hm0 pre hpreL
          rw [List.drop_of_length_le (by simp [dsLam, rfs.hxBsLen]; omega),
            List.drop_of_length_le (by rw [rfs.hxBsLen]; omega), List.map_nil, List.map_nil]
          simp only [teleOfFields, lamTeleR_nil, consList_nil, List.append_nil]
          have hpreTl : pre.length = tl' := by omega
          let σX := consList pre σAll
          rw [interp_mkAppN, ← List.foldl_map, List.map_append, List.map_append, List.map_singleton]
          have hLeafEq : interp V σX (blockRecLeaf u h t' ψ) = interp V ρ (blockRecLeaf u h t' ψ) :=
            interp_congr_bvarsBelow (pre := []) (blockRecLeaf_closed u h t' ψ)
          have hPreX : ((List.range rP).map fun q => AnnotTerm.bvar (rP + nF + tl' - 1 - q)).map (interp V σX) =
              preVals := by
            apply List.ext_getElem (by simp [hpreLen])
            intro q hq1 hq2
            rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
            dsimp only [σX]; rw [hσAll, consList_get_ge _ _ _ (by omega), hpreTl,
              consList_get_ge _ _ _ (by omega), hfsLen,
              show rP + nF + tl' - 1 - q - tl' - nF = preVals.length - 1 - q by omega, consList_getElem]
          have hIdxX : (rfs.idxAs0.map (fun a => (a.liftN Δ (i' + tl')).liftN (nF - i') tl')).map (interp V σX) =
              rfs.idxAs0.map (interp V (consList pre (consList (fs.take i') σB))) := by
            rw [List.map_map]; apply List.map_congr_left; intro a0 ha0
            simp only [Function.comp_apply, σX]; rw [hσAll, hpreSplit]
            exact interp_liftN_recField_eq hpreTl hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1) (hIdxBv a0 ha0)
          have hMajX : interp V σX (AnnotTerm.mkAppN (.bvar (nF - 1 - i' + tl'))
              ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q))) =
              appList (fs.getD i' pt) pre := by
            rw [interp_mkAppN, ← List.foldl_map]
            have hfi : interp V σX (.bvar (nF - 1 - i' + tl')) = fs.getD i' pt := by
              have hi'Fs : i' < fs.length := by have := hRec.1; omega
              rw [interp_bvar]; dsimp only [σX]; rw [hσAll, consList_get_ge _ _ _ (by omega), hpreTl,
                show nF - 1 - i' + tl' - tl' = fs.length - 1 - i' by omega,
                consList_getElem _ _ _ hi'Fs,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'Fs, Option.getD_some]
            have hXs : ((List.range tl').map fun q => AnnotTerm.bvar (tl' - 1 - q)).map (interp V σX) = pre := by
              apply List.ext_getElem (by simp [hpreTl])
              intro q hq1 hq2
              rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar]
              dsimp only [σX]; rw [← hpreTl, consList_getElem]
            rw [hfi, hXs]; rfl
          rw [hLeafEq, hPreX, hIdxX, hMajX]; rfl
        | succ m0 ih =>
          intro hm0 pre hpreL
          have hkLt : k < tl' := by omega
          rw [List.drop_eq_getElem_cons (l := dsLam) (by simp [dsLam, rfs.hxBsLen]; exact hkLt),
            List.drop_eq_getElem_cons (l := rfs.xBs0) (by rw [rfs.hxBsLen]; exact hkLt), List.map_cons, List.map_cons]
          simp only [teleOfFields, lamTeleR_cons]
          have hDomEq : interp V (consList pre σAll) (dsLam[k]'(by simp [dsLam, rfs.hxBsLen]; exact hkLt)).2 =
              interp V (consList pre (consList (fs.take i') σB))
                (rfs.xBs0[k]'(rfs.hxBsLen.symm ▸ hkLt)).2.2 := by
            simp only [dsLam, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            rw [hσAll, hpreSplit]
            exact interp_liftN_recField_eq hpreL hfsLen hslotLen hpLen (Nat.le_of_lt hRec.1)
              (hXbv k _ (List.getElem?_eq_getElem (rfs.hxBsLen.symm ▸ hkLt)))
          rw [hDomEq]
          refine lamR_congr fun x _ => ?_
          have ih1 := ih (k := k + 1) (by omega) (by omega) (pre ++ [x]) (by simp [hpreL])
          simpa only [consList_append, consList_cons, consList_nil, List.append_assoc,
            List.singleton_append] using ih1
      exact this (tl' - k) rfl
    have h0 := hLamEq 0 (Nat.zero_le _) [] rfl
    simp only [List.drop, consList_nil, List.nil_append] at h0
    exact h0

/-! ### 6.6: `rule_rhs_reads_eq` (Rule Arms 1 & 2!) -/

/-- **Rule RHS reading, global `WellDenotedV`, and semantic agreement with `genA0` (`rule_rhs_reads_eq`)**:
handles BOTH Rule Arm 1 (`J.annot`/`J.infer`/`J.defeq`) and Rule Arm 2 (`WrapRel`/`letFree`)
of `h.recs_ok`, and transfers the reading to `(rl.rhs.instantiateLevelParams r.cv.levelParams us)` at `φ`. -/
private theorem rule_rhs_reads_eq {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (_u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (uBare : EnvModelU V μ (consRecsBare spec.recs env))
    {c : Nat} (_hc : c < w.g.cls.length)
    {j : Nat} {r : UniformRecSpec md} {x : ClassCtor md} {rl : RecRule md} {gen : Expr md}
    (hr : spec.recs[c]? = some r)
    (hglb : gen.looseBVarsBounded 0 = true) (hgfv : gen.hasFvar = false)
    (hruleArm :
      let envBare := consRecsBare spec.recs env
      (∃ grhss genA tyG rbs rbody,
          w.genRhss[c]? = some grhss ∧ grhss[j]? = some genA ∧
          (rulesJW (md := md)).annot envBare 0 gen genA ∧
          (ExprEqPW gen genA ∨ (rulesJW (md := md)).defeq envBare 0 gen genA) ∧
          genA.allLevelParamsDefined r.cv.levelParams = true ∧
          genA.constsResolve envBare = true ∧
          (rulesJW (md := md)).infer envBare 0 genA tyG ∧
          genA.stripLams (r.numRecParams + x.nF) = some (rbs, rbody) ∧
          (∀ b ∈ rbs, b.1.constsResolve env = true ∧
            b.2.pw = Ix.Kernel.Level.zeronessOf w.g.elim) ∧
          (rl.rhs = genA ∨
            (rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧
             rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
             rl.rhs.constsResolve envBare = true ∧
             ∃ s sTy, (rulesJW (md := md)).annot envBare 0 s rl.rhs ∧
               (rulesJW (md := md)).infer envBare 0 rl.rhs sTy ∧
               (rulesJW (md := md)).defeq envBare 0 rl.rhs genA))) ∨
       (gen.allLevelParamsDefined r.cv.levelParams = true ∧
        gen.constsResolve envBare = true ∧
        (∃ rbs rbody,
          gen.stripLams (r.numRecParams + x.nF) = some (rbs, rbody) ∧
          ∀ b ∈ rbs, b.1.constsResolve env = true ∧
            b.2.pw = Ix.Kernel.Level.zeronessOf w.g.elim) ∧
        rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true ∧
        rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
        rl.rhs.constsResolve envBare = true ∧
        Ix.Kernel.Semantics.WrapRel env.find? gen rl.rhs ∧
        Ix.Kernel.Semantics.letFree rl.rhs = true ∧
        ∃ s, (rulesJW (md := md)).annot envBare 0 s rl.rhs))
    (φ : LevelParam → Nat) {us : List Level} {genA0 : AnnotTerm}
    (hgenA0Den : denoteMeta uBare.mp.base2.acval (consRecsBare spec.recs env)
      (canonLvl spec w (Level.substFn φ r.cv.levelParams us)) 0 gen = some genA0)
    (hgenA0Wd : ∀ ρ : Nat → V, WellDenotedV V ρ genA0) :
    ∃ Ra : AnnotTerm,
      denoteMeta uBare.mp.base2.acval (consRecsBare spec.recs env) φ 0
        (rl.rhs.instantiateLevelParams r.cv.levelParams us) = some Ra ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ Ra) ∧
      (∀ ρ : Nat → V, interp V ρ Ra = interp V ρ genA0) := by
  let envBare := consRecsBare spec.recs env
  let ψ := Level.substFn φ r.cv.levelParams us
  let φC := canonLvl spec w ψ
  have hφCAg : ∀ p ∈ r.cv.levelParams, ψ p = φC p := by
    intro p hp
    simp only [φC, canonLvl, ← recLevelParams_eq h (List.mem_of_getElem? hr), hp, ↓reduceIte]
  have hClosedFrame : ∀ e : Expr md, e.hasFvar = false → e.looseBVarsBounded 0 = true →
      Rules.Frame 0 e ∧ Expr.WScoped 0 e ∧ Expr.LeavesBounded e ∧
        CtxOk uBare.mp.base2 φC 0 [] e := by
    intro e hf hlb
    have hfl : e.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar hf
    have hws : Expr.WScoped 0 e := Expr.WScoped.of_not_hasFvar hf
    have hLB : Expr.LeavesBounded e := fun l hl => by rw [hfl] at hl; exact nomatch hl
    exact ⟨⟨hws, hlb, hLB⟩, hws, hLB, CtxOk.nil hfl⟩
  have hInferClosed : ∀ {e ty : Expr md}, e.hasFvar = false → e.looseBVarsBounded 0 = true →
      Ix.Kernel.Rules.Infer envBare .full 0 e ty →
      ∃ ea : AnnotTerm, denoteMeta uBare.mp.base2.acval envBare φC 0 e = some ea ∧
        ∀ ρ : Nat → V, WellDenotedV V ρ ea := by
    intro e ty hf hlb hinf
    obtain ⟨_, hws, hLB, hC0⟩ := hClosedFrame e hf hlb
    have hJS := judgeSoundW_rulesJW uBare.mp
    obtain ⟨ea, hea⟩ := hJS.accepted φC hinf hws hlb hLB
    obtain ⟨ta, hta⟩ := hJS.reads φC hinf hws hlb hLB hC0 hea
    obtain ⟨hgr, _, _⟩ := hJS.infer φC hinf hws hlb hLB hC0 hea hta
    exact ⟨ea, hea, fun ρ => hgr ρ (fun _ _ h => nomatch h)⟩
  have hDefEqClosed : ∀ {a b : Expr md} {aa ba : AnnotTerm},
      a.hasFvar = false → a.looseBVarsBounded 0 = true →
      b.hasFvar = false → b.looseBVarsBounded 0 = true →
      Ix.Kernel.Rules.DefEq envBare 0 a b →
      denoteMeta uBare.mp.base2.acval envBare φC 0 a = some aa →
      denoteMeta uBare.mp.base2.acval envBare φC 0 b = some ba →
      (∀ ρ : Nat → V, WellDenotedV V ρ aa) →
      (∀ ρ : Nat → V, WellDenotedV V ρ ba) →
      ∀ ρ : Nat → V, interp V ρ aa = interp V ρ ba := by
    intro a b aa ba haf halb hbf hblb hde haa hba hwa hwb ρ
    obtain ⟨hfa, _, _, _⟩ := hClosedFrame a haf halb
    obtain ⟨hfb, _, _, _⟩ := hClosedFrame b hbf hblb
    have hflA : a.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar haf
    have hflB : b.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar hbf
    have haBv : Term.bvarsBelow 0 aa.erase := denoteMeta_bvarsBelow uBare.mp.base2 hfa.1 halb haa
    have hbBv : Term.bvarsBelow 0 ba.erase := denoteMeta_bvarsBelow uBare.mp.base2 hfb.1 hblb hba
    let σ0 : Nat → V := fun _ => pt
    have hEq0 := defeq_pointwise_of_envModelM uBare.mp (φ := φC) (d := 0) (σ := σ0)
      hde hfa hfb haa hba (hwa _) (hwb _) (fun l hl => by simp [hflA, hflB] at hl)
    have hL : interp V ρ aa = interp V (fun i => σ0 (0 - 1 - i)) aa :=
      interp_congr_bvarsBelow (pre := []) haBv
    have hR : interp V ρ ba = interp V (fun i => σ0 (0 - 1 - i)) ba :=
      interp_congr_bvarsBelow (pre := []) hbBv
    exact hL.trans (hEq0.trans hR.symm)
  -- Obtain `Ra` at `φC` and `rl.rhs.allLevelParamsDefined r.cv.levelParams = true`
  have hAtC : ∃ Ra : AnnotTerm,
      denoteMeta uBare.mp.base2.acval envBare φC 0 rl.rhs = some Ra ∧
      rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ Ra) ∧
      (∀ ρ : Nat → V, interp V ρ Ra = interp V ρ genA0) := by
    rcases hruleArm with
      ⟨_, genA, tyG, _, _, _, _, han, hge, hal, _, hinf, _, _, hagree⟩ |
      ⟨_, _, _, _, _, hrlp, _, hWrap, hLf, _, _⟩
    · -- **Rule Arm 1**
      obtain ⟨hgenAF, hgenALb⟩ := (judgeFrames_rulesJ envBare).annot_syntax han hgfv hglb
      obtain ⟨genAA, hgenAADen, hgenAAWd⟩ := hInferClosed hgenAF hgenALb hinf
      have hGenAAEq : ∀ ρ : Nat → V, interp V ρ genAA = interp V ρ genA0 := by
        rcases hge with hpw | hde
        · have heq : genAA = genA0 := Option.some.inj (hgenAADen.symm.trans ((denoteMeta_of_exprEqPW hpw).symm.trans hgenA0Den))
          intro ρ; rw [heq]
        · exact fun ρ => (hDefEqClosed hgfv hglb hgenAF hgenALb hde hgenA0Den hgenAADen hgenA0Wd hgenAAWd ρ).symm
      rcases hagree with hrEq | ⟨hrF, hrLb, hrLps, _, _, sTy, _, hrInf, hrDe⟩
      · rw [hrEq]; exact ⟨genAA, hgenAADen, hal, hgenAAWd, hGenAAEq⟩
      · obtain ⟨Ra, hRaDen, hRaWd⟩ := hInferClosed hrF hrLb hrInf
        exact ⟨Ra, hRaDen, hrLps, hRaWd, fun ρ =>
          (hDefEqClosed hrF hrLb hgenAF hgenALb hrDe hRaDen hgenAADen hRaWd hgenAAWd ρ).trans (hGenAAEq ρ)⟩
    · -- **Rule Arm 2 (`WrapRel`)**
      have hKeepBare : ∀ n ci, env.find? n = some ci → envBare.find? n = some ci :=
        fun _ _ hf => find?_consRecsBare_old spec.recs h.recs_fresh hf
      obtain ⟨Ra, hRaDen, hAW⟩ := wrapRel_read hKeepBare uBare.mp.defn_reads hWrap hLf hgenA0Den
      exact ⟨Ra, hRaDen, hrlp,
        fun ρ => (hAW.sem ρ (hgenA0Wd ρ)).1,
        fun ρ => (hAW.sem ρ (hgenA0Wd ρ)).2.symm⟩
  obtain ⟨Ra, hRaDenC, hRhsLps, hRaWd, hRaEq⟩ := hAtC
  refine ⟨Ra, ?_, hRaWd, hRaEq⟩
  rw [denoteMeta_instLevels (acvalParamsAt_of_core uBare.mp.base2) φ 0 rl.rhs,
    denoteMeta_params_ext uBare.mp.base2 hφCAg 0 rl.rhs hRhsLps]
  exact hRaDenC

omit [SetTheory V] in
private theorem substFn_eq_of_eval_eq (φ₁ φ₂ : LevelParam → Nat) :
    ∀ (ks : List LevelParam) (us vs : List Level),
      us.length = ks.length → vs.length = ks.length →
      (∀ i, i < ks.length → (us.getD i default).eval φ₁ = (vs.getD i default).eval φ₂) →
      ∀ p ∈ ks, Level.substFn φ₁ ks us p = Level.substFn φ₂ ks vs p
  | [], [], [], _, _, _, _, hp => nomatch hp
  | k :: ks, u :: us, v :: vs, hu, hv, hev, p, hp => by
    simp only [Level.substFn]
    by_cases hkp : k = p
    · subst hkp; simp only [↓reduceIte]
      simpa using hev 0 (by simp)
    · simp only [hkp, ↓reduceIte]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd rfl hkp
      · exact substFn_eq_of_eval_eq φ₁ φ₂ ks us vs (by simpa using hu) (by simpa using hv)
          (fun i hi => by simpa using hev (i + 1) (by simp; omega)) p hp'

omit [SetTheory V] in
private theorem substFn_eq_of_getD_eval (φ : LevelParam → Nat) :
    ∀ (ks : List LevelParam) (us : List Level) (χ : LevelParam → Nat),
      us.length = ks.length →
      (∀ i, i < ks.length → (us.getD i default).eval φ = χ (ks.getD i default)) →
      ∀ p ∈ ks, Level.substFn φ ks us p = χ p
  | [], [], _, _, _, _, hp => nomatch hp
  | k :: ks, u :: us, χ, hu, hev, p, hp => by
    simp only [Level.substFn]
    by_cases hkp : k = p
    · subst hkp; simp only [↓reduceIte]
      simpa using hev 0 (by simp)
    · simp only [hkp, ↓reduceIte]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd rfl hkp
      · exact substFn_eq_of_getD_eval φ ks us χ (by simpa using hu)
          (fun i hi => by simpa using hev (i + 1) (by simp; omega)) p hp'

end MainSoundness

/-! ### 6.7: Main Stage-3 Soundness Theorem (`declUniformRecsChecked_rulesJW_sound`) -/

/-- **Stage-3 checked uniform recursor soundness (`declUniformRecsChecked_rulesJW_sound`)**:
any `EnvModelU V μ env` extends across a declaratively checked `UniformRecsProof rulesJW`
(covering mutual, indexed, nested-container, alias-former, Prop/large-elim subsingleton,
`paramsBlind`, and both host `J.annot`/`J.defeq` and IxVM-A `WrapRel` arms) to
`EnvModelU V μ env₂` with `ModelExt u.mp u₂.mp`. -/
theorem declUniformRecsChecked_rulesJW_sound
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {rw : UniformRecsWitness md}
    (u : EnvModelU V μ env)
    (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ rw) :
    ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks := by
  let m := u.mp.base2
  let Kr := rw.g.cls.length
  let leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm :=
    fun r ψ => blockRecLeaf u h (spec.recs.findIdx (fun r' => r'.cv.name == r.cv.name)) ψ
  -- 1. Type WF for every recursor `r ∈ spec.recs`
  have hwfTy : ∀ r ∈ spec.recs,
      r.cv.type.hasFvar = false ∧
      r.cv.type.allLevelParamsDefined r.cv.levelParams = true ∧
      r.cv.type.constsResolve env = true ∧
      r.cv.type.looseBVarsBounded 0 = true := by
    intro r hr
    obtain ⟨c, hrAt⟩ := List.mem_iff_getElem?.mp hr
    have hc : c < Kr := by
      have := (List.getElem?_eq_some_iff.mp hrAt).1; rw [h.recs_len] at this; exact this
    obtain ⟨r', _, cvRi, _, gty, hr', _, _, _, _, _, _, _, hccRi, _, htyArm, _, _⟩ := h.recs_ok c hc
    rw [hrAt] at hr'; cases hr'
    rcases htyArm with ⟨cvG, _, _, hgl, hccG, _, _, htyEq⟩ | ⟨_, _, _, _, _, _, htyEq⟩
    · rw [htyEq, ← hgl]; exact ConstantValCheckJ.typeWF (judgeFrames_rulesJ env) hccG
    · have hlpRi : cvRi.levelParams = r.cv.levelParams := by rcases hccRi with ⟨_, _, rfl⟩; rfl
      rw [htyEq, ← hlpRi]; exact ConstantValCheckJ.typeWF (judgeFrames_rulesJ env) hccRi
  -- 2. Leaf closure, level-param congruence, and global `WellDenotedV`
  have hleaf : ∀ r ∈ spec.recs,
      (∀ ψ, Term.Closed (leaves r ψ).erase) ∧
      (∀ ψ₁ ψ₂, (∀ p ∈ r.cv.levelParams, ψ₁ p = ψ₂ p) → leaves r ψ₁ = leaves r ψ₂) ∧
      (∀ ψ ρ, WellDenotedV V ρ (leaves r ψ)) := by
    intro r hr
    obtain ⟨c, hrAt⟩ := List.mem_iff_getElem?.mp hr
    have hc : c < Kr := by
      have := (List.getElem?_eq_some_iff.mp hrAt).1; rw [h.recs_len] at this; exact this
    have hidx : spec.recs.findIdx (fun r' => r'.cv.name == r.cv.name) = c :=
      findIdx_rec_eq spec.recs h.recs_nodup hrAt
    refine ⟨fun ψ => blockRecLeaf_closed u h _ ψ,
      fun ψ₁ ψ₂ hag => blockRecLeaf_lvl_congr u h _ hr hag,
      fun ψ ρ => ?_⟩
    dsimp only [leaves]; rw [hidx]
    exact (blockRecLeaf_facts u h ψ ρ).1 c hc |>.2
  -- 3. Step-by-step typing along bare installation
  have htyStep : ∀ (pre : List (UniformRecSpec md)) (r : UniformRecSpec md)
      (suf : List (UniformRecSpec md)),
      spec.recs = pre ++ r :: suf →
      let env₁ := consInfos env (pre.map fun r' => UniformBlockSpec.recInfo { r' with rules := [] })
      let ac₁ := acvalWithList m.acval (pre.map fun r' => (r'.cv.name, leaves r'))
      ∀ ψ, ∃ ta,
        denoteMeta (acvalWith ac₁ r.cv.name (leaves r))
          ⟨.recInfo r.cv r.majorIdx r.numRecParams [] :: env₁.consts⟩ ψ 0 r.cv.type = some ta ∧
        (∀ ρ, WellDenotedV V ρ ta) ∧
        (∀ ρ, interp V ρ (leaves r ψ) ∈ˢ interp V ρ ta) := by
    intro pre r suf hsplit env₁ ac₁ ψ
    let c := pre.length
    have hrAt : spec.recs[c]? = some r := by rw [hsplit]; simp [c]
    have hc : c < Kr := by dsimp only [Kr]; rw [← h.recs_len, hsplit]; simp [c]
    have hidx : spec.recs.findIdx (fun r' => r'.cv.name == r.cv.name) = c :=
      findIdx_rec_eq spec.recs h.recs_nodup hrAt
    let φC := canonLvl spec rw ψ
    let pr := prefixRecTyAt u h φC
    obtain ⟨r', tyRA, hr', htyRADen, htyRAOk⟩ := (pr.hRecTy c hc).2.2.2.2.2.2.2.2
    rw [hrAt] at hr'; cases hr'
    have hwfR := hwfTy r (List.mem_of_getElem? hrAt)
    have hφCAg : ∀ p ∈ r.cv.levelParams, ψ p = φC p := by
      intro p hp
      simp only [φC, canonLvl, ← recLevelParams_eq h (List.mem_of_getElem? hrAt), hp, ↓reduceIte]
    have htyAtψ : denoteMeta m.acval env ψ 0 r.cv.type = some tyRA := by
      rw [denoteMeta_params_ext m hφCAg 0 r.cv.type hwfR.2.1]; exact htyRADen
    have hPreFr : ∀ r' ∈ pre ++ [r], env.find? r'.cv.name = none := fun r' hr' =>
      h.recs_fresh r' (by
        rw [hsplit]
        rcases List.mem_append.mp hr' with h1 | h2
        · exact List.mem_append_left _ h1
        · simp only [List.mem_singleton] at h2; subst h2; exact List.mem_append_right _ (.head _))
    have hPreNd : ((pre ++ [r]).map (·.cv.name)).Nodup := by
      have hsub : ((pre ++ [r]).map (·.cv.name)).Sublist (spec.recs.map (·.cv.name)) := by
        simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
        exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons₂ _ (List.nil_sublist _))
      exact h.recs_nodup.sublist hsub
    have hConsEq :
        denoteMeta (acvalWithList m.acval ((pre ++ [r]).map fun r' => (r'.cv.name, leaves r')))
          (consInfos env ((pre ++ [r]).map fun r' => UniformBlockSpec.recInfo { r' with rules := [] }))
          ψ 0 r.cv.type = some tyRA :=
      denoteMeta_consInfos_recs_some (pre ++ [r]) leaves hPreFr hPreNd hwfR.2.2.1 htyAtψ
    have hAcEq : acvalWithList m.acval ((pre ++ [r]).map fun r' => (r'.cv.name, leaves r')) =
        acvalWith ac₁ r.cv.name (leaves r) := by
      have go : ∀ (xs : List (Key md × ((LevelParam → Nat) → AnnotTerm)))
          (ac : Key md → (LevelParam → Nat) → AnnotTerm) (k : Key md) (A : (LevelParam → Nat) → AnnotTerm),
          acvalWithList ac (xs ++ [(k, A)]) = acvalWith (acvalWithList ac xs) k A := by
        intro xs; induction xs with
        | nil => intro _ _ _; rfl
        | cons p xs ih => intro ac k A; exact ih (acvalWith ac p.1 p.2) k A
      rw [List.map_append, List.map_singleton, go]
    have hEnvEq : consInfos env ((pre ++ [r]).map fun r' => UniformBlockSpec.recInfo { r' with rules := [] }) =
        ⟨.recInfo r.cv r.majorIdx r.numRecParams [] :: env₁.consts⟩ := by
      have go : ∀ (xs : List (ConstantInfo md)) (e0 : Env md) (c0 : ConstantInfo md),
          consInfos e0 (xs ++ [c0]) = ⟨c0 :: (consInfos e0 xs).consts⟩ := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih => intro e0 c0; exact ih ⟨x :: e0.consts⟩ c0
      rw [List.map_append, List.map_singleton, go]
      rfl
    rw [hAcEq, hEnvEq] at hConsEq
    refine ⟨tyRA, hConsEq, fun ρ => (htyRAOk ρ).1, fun ρ => ?_⟩
    dsimp only [leaves]; rw [hidx, (htyRAOk ρ).2]
    exact (blockRecLeaf_facts u h ψ ρ).1 c hc |>.1
  -- 4. Stage `uBare` via `stageUniformRecsBare` so we can use `uBare.mp` inside `RecRuleLaw`!
  obtain ⟨uBare, hacBare, _, _⟩ :=
    stageUniformRecsBare u spec.recs leaves h.recs_fresh h.recs_nodup
      h.recs_notReserved h.recs_notProjShape hwfTy hleaf htyStep
  have hKeepBare : ∀ n ci, env.find? n = some ci → (consRecsBare spec.recs env).find? n = some ci :=
    fun _ _ hf => find?_consRecsBare_old spec.recs h.recs_fresh hf
  -- 5. Rule WF (`hwfRules`) and constructor/K/eta alignment (`hctors`)
  have hwfRules :
      let envBare := consInfos env (spec.recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })
      ∀ r ∈ spec.recs, ∀ rl ∈ r.rules,
        (Ix.Kernel.RecRule.rhs rl).hasFvar = false ∧
        (Ix.Kernel.RecRule.rhs rl).allLevelParamsDefined r.cv.levelParams = true ∧
        (Ix.Kernel.RecRule.rhs rl).constsResolve envBare = true ∧
        (Ix.Kernel.RecRule.rhs rl).looseBVarsBounded 0 = true ∧
        ∀ lvls pins, Ix.Kernel.RecRule.fire rl = .nested lvls pins →
          r.numRecParams ≤ r.majorIdx ∧
          (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
          (∀ pin ∈ pins, pin.hasFvar = false ∧
            pin.allLevelParamsDefined r.cv.levelParams = true ∧
            pin.constsResolve envBare = true ∧
            pin.looseBVarsBounded r.numRecParams = true) ∧
          ∃ pre dom body bm D,
            r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
            dom.getAppFn = .const D lvls ∧
            dom.getAppArgs =
              pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
                (List.range (r.majorIdx - r.numRecParams)).map
                  (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i)) := by
    intro envBare r hr rl hrl
    obtain ⟨c, hrAt⟩ := List.mem_iff_getElem?.mp hr
    have hc : c < Kr := by
      have := (List.getElem?_eq_some_iff.mp hrAt).1; rw [h.recs_len] at this; exact this
    obtain ⟨r', ci, _, xs, _, hr', _, _, _, _, _, _, _, _, _, _, hrlLen, hrules⟩ := h.recs_ok c hc
    rw [hrAt] at hr'; cases hr'
    obtain ⟨j, hrlAt⟩ := List.mem_iff_getElem?.mp hrl
    have hj : j < xs.length := by
      have := (List.getElem?_eq_some_iff.mp hrlAt).1; rw [hrlLen] at this; exact this
    obtain ⟨x, rl', gen, _, hrl', _, _, _, hglb, hgfv, hruleArm, _, _, _, hfp, hfn⟩ := hrules j hj
    rw [hrlAt] at hrl'; cases hrl'
    have hRhsWF : rl.rhs.hasFvar = false ∧ rl.rhs.allLevelParamsDefined r.cv.levelParams = true ∧
        rl.rhs.constsResolve envBare = true ∧ rl.rhs.looseBVarsBounded 0 = true := by
      rcases hruleArm with ⟨_, genA, _, _, _, _, _, han, _, hal, hcr, _, _, _, hagree⟩ |
        ⟨_, _, _, hrfv, hrlb, hrlp, hrcr, _, _, _, _⟩
      · rcases hagree with hrEq | ⟨h1, h2, h3, h4, _⟩
        · obtain ⟨hfA, hlbA⟩ := (judgeFrames_rulesJ envBare).annot_syntax han hgfv hglb
          rw [hrEq]; exact ⟨hfA, hal, hcr, hlbA⟩
        · exact ⟨h1, h3, h4, h2⟩
      · exact ⟨hrfv, hrlp, hrcr, hrlb⟩
    refine ⟨hRhsWF.1, hRhsWF.2.1, hRhsWF.2.2.1, hRhsWF.2.2.2, fun lvls pins hfire => ?_⟩
    cases hmem : ci.member with
    | some _ =>
      have := hfp (by simp [hmem])
      rw [hfire] at this; exact nomatch this
    | none =>
      rcases hfn (by simp [hmem]) with hinert | ⟨lvls', pins', hfire', hle, hlDef, hpinWF, hstrip⟩
      · rw [hfire] at hinert; exact nomatch hinert
      · rw [hfire] at hfire'; cases hfire'
        exact ⟨hle, hlDef, fun pin hp =>
          let ⟨h1, h2, h3, h4⟩ := hpinWF pin hp
          ⟨h1, h2, constsResolve_consInfos_recs spec.recs h.recs_fresh h3, h4⟩, hstrip⟩
  have hctors :
      let envBare := consInfos env (spec.recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })
      ∀ r ∈ spec.recs, ∀ rl ∈ r.rules,
        Ix.Kernel.RuleCtorOk envBare.find? r.cv r.majorIdx r.numRecParams rl ∧
        (rl.k = true → Ix.Kernel.recRuleKOf envBare.find? rl.ctor = true) ∧
        (rl.eta = true → Ix.Kernel.recRuleEtaOf envBare.find? r.cv.name rl.ctor = true) := by
    intro envBare r hr rl hrl
    obtain ⟨c, hrAt⟩ := List.mem_iff_getElem?.mp hr
    have hc : c < Kr := by
      have := (List.getElem?_eq_some_iff.mp hrAt).1; rw [h.recs_len] at this; exact this
    obtain ⟨r', _, _, xs, _, hr', _, _, _, _, _, _, _, _, _, _, hrlLen, hrules⟩ := h.recs_ok c hc
    rw [hrAt] at hr'; cases hr'
    obtain ⟨j, hrlAt⟩ := List.mem_iff_getElem?.mp hrl
    have hj : j < xs.length := by
      have := (List.getElem?_eq_some_iff.mp hrlAt).1; rw [hrlLen] at this; exact this
    obtain ⟨_, rl', _, _, hrl', _, _, _, _, _, _, hrcok, hrk, hre, _, _⟩ := hrules j hj
    rw [hrlAt] at hrl'; cases hrl'
    exact ⟨hrcok.mono (fun n ci _ hf => hKeepBare n ci hf),
      fun hk => recRuleKOf_mono hKeepBare (hrk hk).1,
      fun heta => recRuleEtaOf_mono hKeepBare (hre heta)⟩
  -- 6. Prove `RecRuleLaw` in `uBare.mp.base2` for every non-inert rule, then transfer to any `mBare`!
  have hrecLawsBare : ∀ r ∈ spec.recs, ∀ rl ∈ r.rules, Ix.Kernel.RecRule.fire rl ≠ .inert →
      ∀ φ : LevelParam → Nat, RecRuleLaw uBare.mp.base2 φ r.cv.name r.cv r.majorIdx r.numRecParams rl := by
    intro r hr rl hrl hnotInert φ
    obtain ⟨c, hrAt⟩ := List.mem_iff_getElem?.mp hr
    have hc : c < Kr := by
      have := (List.getElem?_eq_some_iff.mp hrAt).1; rw [h.recs_len] at this; exact this
    obtain ⟨r', ci, cvRi, xs, gty, hr', hci, _, hxs, hrp, hmi, _, _, hccRi, hgt, htyArm, hrlLen, hrules⟩ :=
      h.recs_ok c hc
    rw [hrAt] at hr'; cases hr'
    obtain ⟨j, hrlAt⟩ := List.mem_iff_getElem?.mp hrl
    have hjXs : j < xs.length := by
      have := (List.getElem?_eq_some_iff.mp hrlAt).1; rw [hrlLen] at this; exact this
    have hj : j < (rw.g.ctors.getD c []).length := by
      rw [List.getD_eq_getElem?_getD, hxs, Option.getD_some]; exact hjXs
    obtain ⟨x, rl', gen, hxAt, hrl', hrlCtor, hrlNF, hgen, hglb, hgfv, hruleArm, hrcok, _, _, hfp, hfn⟩ :=
      hrules j hjXs
    rw [hrlAt] at hrl'; cases hrl'
    have hidxC : spec.recs.findIdx (fun r'' => r''.cv.name == r.cv.name) = c :=
      findIdx_rec_eq spec.recs h.recs_nodup hrAt
    have hAcSelf : ∀ χ, uBare.mp.base2.acval r.cv.name χ = blockRecLeaf u h c χ := fun χ => by
      rw [hacBare, acvalWithList_lookup_rec spec.recs m.acval leaves h.recs_nodup hrAt]
      dsimp only [leaves]; rw [hidxC]
    refine ⟨by omega, fun us husLen => ?_⟩
    let ψ := Level.substFn φ r.cv.levelParams us
    let φC := canonLvl spec rw ψ
    let rb := rootBlockAt u h φC
    let pr := prefixRecTyAt u h φC
    let cd := pr.cdOf c hc
    let ctd := pr.ctdOf c hc j hj
    let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
    let ℓ := rw.g.elim.eval φC
    have hciEq : cd.ci = ci := Option.some.inj (cd.hci.symm.trans hci)
    have hxEq : ctd.x = x := by
      have h0 := ctd.hx
      rw [List.getD_eq_getElem?_getD, hxs, Option.getD_some, hxAt] at h0
      exact (Option.some.inj h0).symm
    have hgen' : Ix.Kernel.classGenRule rw.g (fun t => (spec.recs[t]?).map (·.cv.name))
        (r.cv.levelParams.map .param) c ((rw.g.ctors.getD c []).getD j default) = some gen := by
      have hget : (rw.g.ctors.getD c []).getD j default = x := by
        simp only [List.getD_eq_getElem?_getD, hxs, Option.getD_some, hxAt]
      rw [hget]; exact hgen
    -- Obtain `genA0` and `Ra` from Helpers 6.5 & 6.6!
    obtain ⟨genA0, hgenA0Den, hgenA0Wd, hgenA0Mem, hgenA0Zero, hgenA0Eval⟩ :=
      genA0_facts u h hc hj hrAt hgen' ψ
    rw [← hacBare] at hgenA0Den
    obtain ⟨Ra, hRaDen, hRaWd, hRaEq⟩ :=
      rule_rhs_reads_eq u h uBare hc hrAt hglb hgfv hruleArm φ hgenA0Den hgenA0Wd
    -- Helper: `rl.ctorParams = cd.ci.nPc` and `rl.nfields = ctd.x.nF`
    have hCtorParamsEq : rl.ctorParams = cd.ci.nPc := by
      obtain ⟨cvC', hfC', _⟩ := hrcok
      rw [hrlCtor, ← hxEq, ctd.hCtorFind] at hfC'
      simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfC'
      exact hfC'.2.1.symm
    have hNFieldsEq : rl.nfields = ctd.x.nF := by rw [hrlNF, hxEq]
    have hAcMono : ∀ {d : Nat} {e : Expr md} {ea : AnnotTerm},
        denoteMeta m.acval env φ d e = some ea →
        denoteMeta uBare.mp.base2.acval (consRecsBare spec.recs env) φ d e = some ea :=
      fun hden => hacBare.symm ▸ denoteMeta_consInfos_recs_some_any spec.recs leaves h.recs_fresh h.recs_nodup hden
    have hφCAg : ∀ p ∈ r.cv.levelParams, ψ p = φC p := by
      intro p hp
      simp only [φC, canonLvl, ← recLevelParams_eq h (List.mem_of_getElem? hrAt), hp, ↓reduceIte]
    have htyRADenEnv : ∃ tyRA, denoteMeta m.acval env φ 0 (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some tyRA ∧
        ∀ ρ : Nat → V, WellDenotedV V ρ tyRA ∧ interp V ρ tyRA = interp V ρ (pr.gtyAOf c hc) := by
      obtain ⟨r'', tyRA, hr'', hden, hok⟩ := (pr.hRecTy c hc).2.2.2.2.2.2.2.2
      rw [hrAt] at hr''; cases hr''
      refine ⟨tyRA, ?_, hok⟩
      rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 r.cv.type,
        denoteMeta_params_ext m hφCAg 0 r.cv.type (hwfTy r (List.mem_of_getElem? hrAt)).2.1]
      exact hden
    -- Outer nested-pin reading & context-guarded grading (clause 3 of `RecRuleLaw`)
    have hNestedBundle : ∀ lvls pins, rl.fire = .nested lvls pins →
        spec.members.length ≤ c ∧
        lvls.length = cd.ci.lvls.length ∧
        (∀ χ : LevelParam → Nat, lvls.map (Level.eval χ) = cd.ci.lvls.map (Level.eval χ)) ∧
        pins.length = cd.ci.nPc ∧
        (∀ l ∈ lvls, l.allParamsDefined r.cv.levelParams = true) ∧
        ∀ i, i < cd.ci.nPc → ∃ vpa : AnnotTerm,
          denoteMeta m.acval env φ r.numRecParams
            (Ix.Kernel.Verify.openRev 0 r.numRecParams
              ((pins.getD i default).instantiateLevelParams r.cv.levelParams us)) = some vpa ∧
          (∀ (ρ : Nat → V) (zs : List AnnotTerm) (TVa restR : AnnotTerm),
            zs.length = r.numRecParams →
            (∀ z ∈ zs, WellDenotedV V ρ z) →
            denoteMeta m.acval env φ 0
              (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
            TeleFitPA V ρ TVa zs restR →
            WellDenotedV V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain zs vpa)) ∧
          (∀ (ρ : Nat → V) (xsPre : List AnnotTerm) (TVa restR : AnnotTerm),
            xsPre.length = r.numRecParams →
            denoteMeta m.acval env φ 0
              (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
            TeleFitPA V ρ TVa xsPre restR →
            SpineFit ρ (pr.preBs.map (·.2.2)) (xsPre.map (interp V ρ)) →
            interp V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain xsPre vpa) =
              interp V (consList ((xsPre.map (interp V ρ)).take spec.nP) ρ) (cd.dsAs.getD i default)) := by
      intro lvls pins hfire
      have hge : spec.members.length ≤ c := by
        refine Classical.byContradiction fun hlt => ?_
        obtain ⟨_, _, ci0, _, _, hci0, hmSome, _⟩ := h.member_classes c (by omega)
        rw [hci] at hci0; cases hci0
        have hpl := hfp (by simp [hmSome])
        rw [hfire] at hpl; exact nomatch hpl
      have hMemNone : ci.member = none := by
        obtain ⟨ciA, _, _, _, _, _, hciA, hmn, _⟩ := h.aux_classes c hge hc
        rw [hci] at hciA; cases hciA; exact hmn
      rcases hfn (by simp [hMemNone]) with hinert | ⟨lvls', pins', hfire', _, hlDef, hpinWF, hstrip⟩
      · rw [hfire] at hinert; exact nomatch hinert
      · rw [hfire] at hfire'; cases hfire'
        have hna := nested_pin_agree u h hc hge hrAt hci hrp hmi hccRi hgt htyArm
          (List.mem_of_getElem? hrlAt) hfire hpinWF hstrip φ husLen
        exact ⟨hge, hna.1, hna.2.1, hna.2.2.1, hlDef, hna.2.2.2⟩
    refine ⟨Ra, hRaDen, hRaWd, ?_, ?_⟩
    · -- Outer nested pin reading & grading in `envBare`
      intro lvls pins hfire i hi
      obtain ⟨_, _, _, _, _, hPins⟩ := hNestedBundle lvls pins hfire
      obtain ⟨vpa, hvpaEnv, hgrEnv, _⟩ := hPins i (hCtorParamsEq ▸ hi)
      refine ⟨vpa, hAcMono hvpaEnv, fun ρ zs TVa restR hzsLen hzsWd hTVaBare hfit => ?_⟩
      obtain ⟨tyRA, htyEnv, _⟩ := htyRADenEnv
      have hTVaEq : TVa = tyRA := Option.some.inj (hTVaBare.symm.trans (hAcMono htyEnv))
      exact hgrEnv ρ zs tyRA restR hzsLen hzsWd htyEnv (hTVaEq ▸ hfit)
    · -- Main ι-reduction equality & RHS `WellDenotedV`
      intro cvj cnP cnF hCtorBare usj ρ xs ys TVa TVja restR restC
        hxsLen hysLen husjLen husjComp _ hNestEq hIdxPin hTVaBare hTVjaBare hfitR hfitC
      -- Identify `cvj, cnP, cnF` with `ctd.x`
      have hFindCtorBare : (consRecsBare spec.recs env).find? rl.ctor = some (.ctorInfo ctd.x.cv cd.ci.nPc ctd.x.nF) := by
        rw [hrlCtor, ← hxEq]; exact hKeepBare _ _ ctd.hCtorFind
      change (consRecsBare spec.recs env).find? rl.ctor = some (.ctorInfo cvj cnP cnF) at hCtorBare
      rw [hFindCtorBare, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hCtorBare
      obtain ⟨rfl, rfl, rfl⟩ := hCtorBare
      -- `acval` of `ctd.x.cv.name` is unchanged in `uBare` (freshness!)
      have hAcCtorEq : ∀ χ, uBare.mp.base2.acval rl.ctor χ = m.acval ctd.x.cv.name χ := fun χ => by
        rw [hrlCtor, ← hxEq, hacBare]
        refine congrFun (acvalWithList_ne m.acval (spec.recs.map fun r' => (r'.cv.name, leaves r')) fun p hp heq => ?_) χ
        obtain ⟨r'', hr'', rfl⟩ := List.mem_map.mp hp
        change r''.cv.name = ctd.x.cv.name at heq
        have hfr := h.recs_fresh r'' hr''
        rw [heq, ctd.hCtorFind] at hfr; exact nomatch hfr
      -- **REGIME 1 (`ℓ = 0`)**: both sides are `pt`, and `WellDenotedV` follows from `wellDenotedV_mkAppN_pt`!
      by_cases hℓ : ℓ = 0
      · have hLeafPt : interp V ρ (uBare.mp.base2.acval r.cv.name ψ) = pt := by
          rw [hAcSelf ψ]
          have hMem := (blockRecLeaf_facts u h ψ ρ).1 c hc |>.1
          dsimp only [ℓ] at hℓ
          rw [(pr.hRecTy c hc).2.2.2.2.2.2.2.1 ρ, hℓ] at hMem
          have hPreNe : pr.preBs ≠ [] := by
            intro hNil; have h1 := pr.hPreLenEq; rw [hNil, List.length_nil] at h1
            have := cd.hMSlotLt; omega
          cases hpb : pr.preBs with
          | nil => exact absurd hpb hPreNe
          | cons _ _ =>
            rw [hpb, List.map_cons, teleOfFields, piTeleR_cons] at hMem
            exact eq_pt_of_mem_piR_zero hMem
        have hRaPt : interp V ρ Ra = pt := (hRaEq ρ).trans (hgenA0Zero hℓ ρ)
        refine ⟨?_, fun hxsWd hysWd => ?_⟩
        · rw [interp_mkAppN, interp_mkAppN, hLeafPt, hRaPt]
          conv => lhs; rw [← List.foldl_map]
          conv => rhs; rw [← List.foldl_map]
          change appList pt _ = appList pt _
          rw [appList_pt, appList_pt]
        · exact (wellDenotedV_mkAppN_pt (hRaWd ρ) hRaPt (fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · exact hxsWd a (List.mem_of_mem_take h1)
            · exact hysWd a (List.mem_of_mem_drop h2))).1
      · -- **`ℓ ≠ 0`**: transfer `TeleFitPA V ρ TVa (xs ++ [maj]) restR` via `teleFitPA_of_mkPisAV_eq_pos_any`!
        obtain ⟨tyRA, htyEnv, htyOk⟩ := htyRADenEnv
        have hTVaEq : TVa = tyRA := Option.some.inj (hTVaBare.symm.trans (hAcMono htyEnv))
        have hbitPos : pwBit φC (Ix.Kernel.Level.zeronessOf rw.g.elim) ≠ 0 :=
          fun h0 => hℓ ((pwBit_zeronessOf φC rw.g.elim).mp h0)
        let rP := pr.preBs.length
        let Δ := rw.g.slots.length
        let bit := pwBit φC (Ix.Kernel.Level.zeronessOf rw.g.elim)
        let majTerm := AnnotTerm.mkAppN (uBare.mp.base2.acval rl.ctor (Level.substFn φ ctd.x.cv.levelParams usj)) ys
        let allBsG := pr.preBs ++
          (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)) ++
          [(0, bit, AnnotTerm.mkAppN (m.acval cd.ci.ind ψC)
            (cd.dsAs.map (·.liftN (Δ + cd.ci.nIdx) 0) ++
              (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))]
        have hallBsPos : ∀ d ∈ allBsG, d.2.1 ≠ 0 := by
          intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · rcases List.mem_append.mp h1 with h11 | h12
            · obtain ⟨k, hpAt⟩ := List.mem_iff_getElem?.mp h11
              have hk : k < rw.g.pre.length := by rw [pr.hPreLen]; exact (List.getElem?_eq_some_iff.mp hpAt).1
              rw [(pr.hPreOk k _ d (List.getElem?_eq_getElem hk) hpAt).2.2.1]; exact hbitPos
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h12; exact hbitPos
          · simp only [List.mem_singleton] at h2; subst h2; exact hbitPos
        have hrpEq : r.numRecParams = rP := hrp.trans pr.hPreLen
        have hmiEq : r.majorIdx = rP + cd.ci.nIdx := by rw [hmi, hciEq, pr.hPreLen]
        have hallBsLen : allBsG.length = (xs ++ [majTerm]).length := by
          simp [allBsG, hxsLen, hmiEq, cd.hIdxLen, rP]; omega
        let resBodyG : AnnotTerm :=
          (AnnotTerm.bvar (rP + cd.ci.nIdx - (spec.nP + cd.mSlot))).mkAppN
            ((List.range cd.ci.nIdx).map (fun i => AnnotTerm.bvar (cd.ci.nIdx - i)) ++ [AnnotTerm.bvar 0])
        have hEqGty : interp V ρ (mkPisAV allBsG resBodyG) = interp V ρ TVa := by
          rw [hTVaEq, (htyOk ρ).2, pr.hGtyAShape c hc]
        have hInhGty : ∃ f : V, f ∈ˢ interp V ρ (mkPisAV allBsG resBodyG) := by
          refine ⟨interp V ρ (blockRecLeaf u h c ψ), ?_⟩
          have h0 := (blockRecLeaf_facts u h ψ ρ).1 c hc |>.1
          rwa [pr.hGtyAShape c hc] at h0
        have hSpGty := (teleFitPA_of_mkPisAV_eq_pos_any hallBsLen.symm hallBsPos hInhGty hEqGty hfitR).1
        -- Split `xs ++ [majTerm]` into `preVals`, `is`, `majVal`
        let xsPre := xs.take rP
        let xsIdx := xs.drop rP
        let preVals := xsPre.map (interp V ρ)
        let is := xsIdx.map (interp V ρ)
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        let majVal := interp V ρ majTerm
        have hxsSplit : xs = xsPre ++ xsIdx := (List.take_append_drop _ _).symm
        have hrPEq : rP = spec.nP + Δ := pr.hPreLenEq
        have hpreLen : preVals.length = rP := by simp [preVals, xsPre, hxsLen, hmiEq]
        have hisLen : is.length = cd.ci.nIdx := by simp [is, xsIdx, hxsLen, hmiEq]
        have hpLen : pVals.length = spec.nP := by simp [pVals, hpreLen, hrPEq]
        have hslotLen : slotVs.length = Δ := by simp [slotVs, hpreLen, hrPEq]
        have hpreSplit : preVals = pVals ++ slotVs := (List.take_append_drop _ _).symm
        have hMapSplit : (xs ++ [majTerm]).map (interp V ρ) = (preVals ++ is) ++ [majVal] := by
          rw [List.map_append, List.map_singleton, hxsSplit, List.map_append]
        have hAllBsMap : allBsG.map (·.2.2) =
            (pr.preBs.map (·.2.2) ++ (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)).map (·.2.2)) ++
              [AnnotTerm.mkAppN (m.acval cd.ci.ind ψC)
                (cd.dsAs.map (·.liftN (Δ + cd.ci.nIdx) 0) ++
                  (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i))] := by
          simp [allBsG, List.map_append]
        rw [hMapSplit, hAllBsMap] at hSpGty
        obtain ⟨hSpPreIdx, hSpMaj⟩ := (spineFit_append_iff (by simp [hpreLen, hisLen, cd.hIdxLen, rP])).mp hSpGty
        obtain ⟨hpreFit, hIdxShFit⟩ := (spineFit_append_iff (by simp [hpreLen, rP])).mp hSpPreIdx
        have hpFit : SpineFit ρ rb.paramAs pVals := spineFit_paramAs_of_pre pr hpreFit
        -- Unlift `hIdxShFit` to `SpineFit σB (cd.idxBs.map (·.2.2)) is`
        have hisFitB : SpineFit σB (cd.idxBs.map (·.2.2)) is := by
          have go : ∀ (k : Nat) (hk : k ≤ cd.ci.nIdx) (ys0 : List V),
              SpineFit (consList preVals ρ)
                (((cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)).take k).map (·.2.2)) ys0 →
              SpineFit σB ((cd.idxBs.take k).map (·.2.2)) ys0 := by
            intro k hk ys0
            induction k generalizing ys0 with
            | zero => cases ys0 <;> simp [SpineFit]
            | succ k ih =>
              intro hsp
              have hkLt : k < cd.ci.nIdx := by omega
              have htk1 : (((cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)).take (k + 1)).map (·.2.2)) =
                  (((cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)).take k).map (·.2.2)) ++
                    [(cd.idxBs[k]'(cd.hIdxLen.symm ▸ hkLt)).2.2.liftN Δ k] := by
                rw [List.take_succ_eq_append_getElem (by simp [cd.hIdxLen]; exact hkLt),
                  List.map_append, List.map_singleton]; simp
              have htk2 : (cd.idxBs.take (k + 1)).map (·.2.2) =
                  (cd.idxBs.take k).map (·.2.2) ++ [(cd.idxBs[k]'(cd.hIdxLen.symm ▸ hkLt)).2.2] := by
                rw [List.take_succ_eq_append_getElem (cd.hIdxLen.symm ▸ hkLt), List.map_append, List.map_singleton]
              rw [htk1] at hsp; rw [htk2]
              have hlen : ys0.length = k + 1 := by
                have h0 := hsp.length_eq
                simp only [List.length_append, List.length_map, List.length_take, List.length_zipIdx,
                  List.length_singleton, cd.hIdxLen] at h0; omega
              have hysSplit : ys0 = ys0.take k ++ [ys0[k]'(by omega)] := by
                rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
              rw [hysSplit] at hsp ⊢
              have hsp' := (spineFit_append_iff (by simp [cd.hIdxLen, hlen]; omega)).mp hsp
              refine (spineFit_append_iff (by simp [cd.hIdxLen, hlen]; omega)).mpr ⟨ih (by omega) _ hsp'.1, ?_⟩
              have h1 := interp_liftN_consList_skip (ys0.take k) slotVs σB (cd.idxBs[k]'(cd.hIdxLen.symm ▸ hkLt)).2.2
              rw [show (ys0.take k).length = k by simp [hlen], hslotLen] at h1
              have hEq : interp V (consList (ys0.take k) (consList preVals ρ))
                  ((cd.idxBs[k]'(cd.hIdxLen.symm ▸ hkLt)).2.2.liftN Δ k) =
                  interp V (consList (ys0.take k) σB) (cd.idxBs[k]'(cd.hIdxLen.symm ▸ hkLt)).2.2 := by
                rw [hpreSplit, consList_append]; exact h1
              simpa [SpineFit, hEq] using hsp'.2
          have htkA : (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2)).take cd.ci.nIdx =
              cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN Δ p.2) :=
            List.take_of_length_le (by simp [cd.hIdxLen])
          have htkB : cd.idxBs.take cd.ci.nIdx = cd.idxBs :=
            List.take_of_length_le (by rw [cd.hIdxLen]; exact Nat.le_refl _)
          exact htkB ▸ go cd.ci.nIdx (Nat.le_refl _) is (htkA.symm ▸ hIdxShFit)
        have hisFitD : SpineFit (consList (cd.dsAs.map (interp V σB)) ρ) (cd.D.ids cd.mc ψC) is :=
          ((cd.hIdxOk ρ pVals hpFit).2.1 is).mp hisFitB
        -- Evaluate `majVal ∈ˢ carrier`
        have hMajMem : majVal ∈ˢ app (cd.D.carrier ψC (consList (cd.dsAs.map (interp V σB)) ρ) cd.mc)
            (tupW (cd.D.u cd.mc ψC) is) := by
          have h0 : majVal ∈ˢ interp V (consList (preVals ++ is) ρ)
              (AnnotTerm.mkAppN (m.acval cd.ci.ind ψC)
                (cd.dsAs.map (·.liftN (Δ + cd.ci.nIdx) 0) ++
                  (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i))) := hSpMaj.1
          rw [interp_mkAppN, ← List.foldl_map, List.map_append] at h0
          have hDsVal : (cd.dsAs.map (·.liftN (Δ + cd.ci.nIdx) 0)).map (interp V (consList (preVals ++ is) ρ)) =
              cd.dsAs.map (interp V σB) := by
            rw [List.map_map]; apply List.map_congr_left; intro a _
            simp only [Function.comp_apply]
            have h1 := interp_liftN_consList (V := V) a (slotVs ++ is) σB
            rw [List.length_append, hslotLen, hisLen] at h1
            rw [hpreSplit, List.append_assoc, consList_append]; exact h1
          have hIdxVars : ((List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)).map
              (interp V (consList (preVals ++ is) ρ)) = is := by
            apply List.ext_getElem (by simp [hisLen])
            intro q h1 h2
            rw [List.getElem_map, List.getElem_map, List.getElem_range, interp_bvar,
              consList_append, ← hisLen, consList_getElem]
          have hIndEq : interp V (consList (preVals ++ is) ρ) (m.acval cd.ci.ind ψC) =
              interp V σB (m.acval cd.ci.ind ψC) :=
            interp_congr_bvarsBelow (pre := []) (m.acval_erase _ _ ▸ m.cval_closed _ _)
          rw [hDsVal, hIdxVars, hIndEq, List.foldl_append] at h0
          have hCarEq := ((cd.hIdxOk ρ pVals hpFit).2.2 is hisFitD).2.2
          rw [interp_mkAppN, ← List.foldl_map] at hCarEq
          unfold appList at hCarEq
          rwa [hCarEq] at h0
        -- Core step: establish `fs := (ys.drop cnP).map (interp V ρ)` fits `ctd.fBs` at `σB`,
        -- `is = ctd.resIdxAs.map (interp V (consList fs σB))`, AND `majVal = cd.D.inj ψC cd.mc j fs`!
        let fs := (ys.drop cd.ci.nPc).map (interp V ρ)
        have hCore : SpineFit σB (ctd.fBs.map (·.2.2)) fs ∧
            is = ctd.resIdxAs.map (interp V (consList fs σB)) ∧
            majVal = cd.D.inj ψC cd.mc j fs := by
          -- Factor out the `cd.hClause.fibre` unpacking at `(pVals, is)`!
          have hSatPC : Sat V (cd.D.params ψC).reverse (consList (cd.dsAs.map (interp V σB)) ρ) :=
            sat_reverse_of_spineFit (cd.hDsFit ρ pVals hpFit).2
          have hEqLfp := lfpTuple_eq (cd.hClause.closed hSatPC) (cd.hClause.mono hSatPC)
            (cd.hClause.maps ψC _ hSatPC) (cd.hDwid ▸ cd.hmc)
          have hInSp := lfpTuple_mem (cd.D.w ψC) cd.D.N
            (cd.D.idx ψC (consList (cd.dsAs.map (interp V σB)) ρ))
            (cd.D.Φ ψC (consList (cd.dsAs.map (interp V σB)) ρ))
          have htMem : tupW (cd.D.u cd.mc ψC) is ∈ˢ
              cd.D.idx ψC (consList (cd.dsAs.map (interp V σB)) ρ) cd.mc := tupW_mem hisFitD
          have hMajFib := hMajMem
          change majVal ∈ˢ app (lfpTuple _ _ _ _ cd.mc) _ at hMajFib
          rw [← hEqLfp] at hMajFib
          obtain ⟨j', fs', hHFits', hMajInj'⟩ :=
            (cd.hClause.fibre ψC _ hSatPC _ hInSp cd.mc (cd.hDwid ▸ cd.hmc) _ htMem majVal).mp hMajFib
          -- Helper: from `j = j' ∧ fs = fs'` + `hHFits'`, deduce all 3 conjuncts of `hCore`!
          have hFromEq : j = j' → fs = fs' →
              SpineFit σB (ctd.fBs.map (·.2.2)) fs ∧
              is = ctd.resIdxAs.map (interp V (consList fs σB)) ∧
              majVal = cd.D.inj ψC cd.mc j fs := by
            rintro rfl rfl
            have hFsFit : SpineFit σB (ctd.fBs.map (·.2.2)) fs :=
              ((ctd.hSem ρ pVals hpFit).2.1 fs).mpr hHFits'.2.1
            have hisEq : is = ctd.resIdxAs.map (interp V (consList fs σB)) := by
              have hResEq := ((ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit).1
              have hidsLen : cd.ci.nIdx = (cd.D.ids cd.mc ψC).length :=
                ((cd.hIdxOk ρ pVals hpFit).2.2 is hisFitD).1
              apply List.ext_getElem (by rw [hisLen, List.length_map, ctd.hResIdxLen])
              intro l hl1 hl2
              have hl : l < (cd.D.ids cd.mc ψC).length := by omega
              obtain ⟨e, heAt, heVal⟩ := hHFits'.2.2 l hl
              have hIdxOk := cd.hClause.idxOk ψC _ hSatPC cd.mc (cd.hDwid ▸ cd.hmc)
              have hproj := (t_eq_tupW_iff_projS hIdxOk hisFitD htMem).mpr rfl l hl
              rw [List.getElem?_eq_getElem hl1, Option.some.injEq] at hproj
              have h1 := congrArg (·[l]?) hResEq
              rw [List.getElem?_map, List.getElem?_map, heAt,
                List.getElem?_eq_getElem (by simpa only [List.length_map] using hl2),
                Option.map_some, Option.map_some, Option.some.injEq] at h1
              exact ((List.getElem_map ..).trans (h1.trans (heVal.trans hproj.symm))).symm
            exact ⟨hFsFit, hisEq, hMajInj'⟩
          -- Case split on `rl.fire` (`.plain` vs `.nested lvls pins`; `.inert` excluded by `hnotInert`)!
          cases hfire : rl.fire with
          | inert => exact absurd hfire hnotInert
          | plain =>
            -- Must be a root member class `c < spec.members.length`!
            have hck : c < spec.members.length := by
              refine Classical.byContradiction fun hge => ?_
              obtain ⟨ciA, _, _, _, _, _, hciA, hmn, _⟩ := h.aux_classes c (by omega) hc
              rw [hci] at hciA; cases hciA
              rcases hfn (by simp [hmn]) with hin | ⟨_, _, hnest, _⟩
              · rw [hfire] at hin; exact nomatch hin
              · rw [hfire] at hnest; exact nomatch hnest
            obtain ⟨hDeq, hmcEq, hψEq, hDsId⟩ := cd.hRoot hck
            obtain ⟨mem, _, ci0, hmem, _, hci0, _, _, _, _, hnPc0, _, _, _⟩ := h.member_classes c hck
            rw [cd.hci] at hci0; cases hci0
            -- Prove `Level.substFn φ ctd.x.cv.levelParams usj = φC` on `ctd.x.cv.levelParams`!
            have hjD : j < cd.D.nctors cd.mc := by rw [← pr.hCtorsLen c hc]; exact hj
            obtain ⟨_, hCtorR⟩ := cd.hCtorReads
            obtain ⟨cvR, _, _, hFindR, _, hLpsAll, hParSatL, _⟩ := hCtorR cd.mc cd.hmc j hjD
            rw [← ctd.hCtorName, ctd.hCtorFind] at hFindR; cases hFindR
            obtain ⟨cvm, _, hFindM, hlpsEq⟩ := hLpsAll cd.mc cd.hmc
            rw [cd.hInd, cd.hFind] at hFindM; cases hFindM
            obtain ⟨mem', hmem', _, _, _, _, hFindM', _⟩ := h.members_stored c hck
            rw [hmem] at hmem'; cases hmem'
            have hcvMEq : mem.cv = cd.cvC := by
              have : cd.ci.ind = mem.cv.name := by
                obtain ⟨mem'', _, ci'', hmem'', _, hci'', _, hInd'', _⟩ := h.member_classes c hck
                rw [cd.hci] at hci''; cases hci''; rw [hmem] at hmem''; cases hmem''; exact hInd''
              rw [← this, cd.hFind] at hFindM'
              simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFindM'; exact hFindM'.1.symm
            have hlpsSpec : ctd.x.cv.levelParams = spec.lps :=
              hlpsEq.symm.trans (hcvMEq ▸ h.member_lps mem (List.mem_of_getElem? hmem))
            have hSubCtor : ∀ p ∈ ctd.x.cv.levelParams,
                Level.substFn φ ctd.x.cv.levelParams usj p = φC p := by
              intro p hp
              rw [husjComp]
              simp only [Ix.Kernel.recFireComparands, hfire]
              refine substFn_eq_of_getD_eval φ ctd.x.cv.levelParams _ φC (by simp) (fun i hi => ?_) p hp
              rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
                Ix.Kernel.Level.eval_subst, Level.eval]
              have hqIn : ctd.x.cv.levelParams[i] ∈ r.cv.levelParams := by
                have hqSpec : ctd.x.cv.levelParams[i] ∈ spec.lps := hlpsSpec ▸ List.getElem_mem hi
                rcases h.elim_ok with ⟨_, _, hrlps⟩ | ⟨_, _, _, _, _, hrlps, _⟩
                · rw [hrlps r (List.mem_of_getElem? hrAt)]; exact hqSpec
                · rw [hrlps r (List.mem_of_getElem? hrAt)]; exact .tail _ hqSpec
              have hqGet : ctd.x.cv.levelParams.getD i default = ctd.x.cv.levelParams[i] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              rw [hqGet]; exact hφCAg _ hqIn
            have hwfCtor := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind)
            have hTVjaEnv : denoteMeta m.acval env φC 0 ctd.x.cv.type = some TVja := by
              obtain ⟨cvTyA, hcvTyDen⟩ := u.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) φC
              have hInstDen : denoteMeta m.acval env φ 0
                  (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams usj) = some cvTyA := by
                rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 ctd.x.cv.type,
                  denoteMeta_params_ext m hSubCtor 0 ctd.x.cv.type hwfCtor.2.1]
                exact hcvTyDen
              have hEq := Option.some.inj (hTVjaBare.symm.trans (hAcMono hInstDen))
              rwa [hEq]
            have hAcCtorφC : uBare.mp.base2.acval rl.ctor (Level.substFn φ ctd.x.cv.levelParams usj) =
                m.acval ctd.x.cv.name φC := by
              rw [hAcCtorEq]
              exact m.acval_params _ _ ctd.hCtorFind _ _ hSubCtor
            -- Invoke Helper 6.2 (`member_ctor_params_fit`)!
            obtain ⟨abC, hTVjaEq, habCLen, hpSpAbC, hpFitC, hfsFitC, hCtorVal, hRestCEq⟩ :=
              member_ctor_params_fit u h φC rb pr hc hck hj
                (by dsimp only [cd, ctd] at hCtorParamsEq hNFieldsEq hnPc0; omega) hTVjaEnv hfitC
            have hMajEqInj : majVal = cd.D.inj ψC cd.mc j fs := by
              dsimp only [majVal, majTerm, ψC]; rw [hAcCtorφC]
              rw [hDeq, hmcEq, hψEq]
              simpa only [fs, hnPc0] using hCtorVal
            -- Regime 2 (`cd.D.w ψC ≠ 0`) vs Regime 3 (`cd.D.w ψC = 0`, Gate G5 subsingleton)!
            by_cases hw0 : cd.D.w ψC = 0
            · -- **REGIME 3 (`ℓ ≠ 0 ∧ cd.D.w ψC = 0`)**: Gate G5 subsingleton!
              have hresZ : spec.resSort.eval φC = 0 := by
                have hwEq := ((cd.hIdxOk ρ pVals hpFit).2.2 is hisFitD).2.1
                exact hwEq.symm.trans hw0
              have hLarge : spec.largeElim = true := by
                rcases h.elim_ok with ⟨_, helZ, _⟩ | ⟨hL, _⟩
                · dsimp only [ℓ] at hℓ; rw [helZ] at hℓ; exact absurd rfl hℓ
                · exact hL
              rcases h.elim_ok with ⟨hLFalse, _, _⟩ | ⟨_, _, _, _, _, _, hSubG5⟩
              · rw [hLarge] at hLFalse; exact nomatch hLFalse
              obtain ⟨hM1, hCls1, hMem0Sub⟩ := hSubG5 ⟨φC, hresZ⟩
              have hcZero : c = 0 := by omega
              subst hcZero
              obtain ⟨mem0, hmem0⟩ : ∃ mem0, spec.members[0]? = some mem0 := ⟨mem, hmem⟩
              obtain ⟨hCtLe1, _⟩ := hMem0Sub mem0 hmem0
              have hjZero : j = 0 := by
                have hlen1 : (rw.g.ctors.getD 0 []).length = mem0.ctors.length := by
                  obtain ⟨_, _, ci1, hmem1, _, hci1, _, _, _, _, _, _, hcts1, _⟩ := h.member_classes 0 hck
                  rw [hmem0] at hmem1; cases hmem1
                  obtain ⟨ci2, xs2, hci2, hxs2, hlen2, _⟩ := h.ctors_ok 0 hc
                  rw [hci1] at hci2; cases hci2
                  rw [List.getD_eq_getElem?_getD, hxs2, Option.getD_some, hlen2, hcts1, List.length_map]
                omega
              have hj'Zero : j' = 0 := by
                have hlen1 : cd.D.nctors cd.mc = (rw.g.ctors.getD 0 []).length := (pr.hCtorsLen 0 hc).symm
                have hlen2 : (rw.g.ctors.getD 0 []).length = mem0.ctors.length := by
                  obtain ⟨_, _, ci1, hmem1, _, hci1, _, _, _, _, _, _, hcts1, _⟩ := h.member_classes 0 hck
                  rw [hmem0] at hmem1; cases hmem1
                  obtain ⟨ci2, xs2, hci2, hxs2, hlen2, _⟩ := h.ctors_ok 0 hc
                  rw [hci1] at hci2; cases hci2
                  rw [List.getD_eq_getElem?_getD, hxs2, Option.getD_some, hlen2, hcts1, List.length_map]
                have := hHFits'.1; omega
              subst hjZero; subst hj'Zero
              -- Extract `ctd.resIdxAs.map (interp V (consList fs (consList pValsC ρ))) = is` via `IotaIndexPin`!
              let pValsC := (ys.take spec.nP).map (interp V ρ)
              have hisCeq : ctd.resIdxAs.map (interp V (consList fs (consList pValsC ρ))) = is := by
                by_cases hni : cd.ci.nIdx = 0
                · have h1 : ctd.resIdxAs = [] := List.eq_nil_of_length_eq_zero (by rw [ctd.hResIdxLen, hni])
                  have h2 : is = [] := List.eq_nil_of_length_eq_zero (by rw [hisLen, hni])
                  rw [h1, h2]; rfl
                · obtain ⟨Ha, cargsa, hRestPin, hLenPin, hPinAt⟩ := hIdxPin
                  have hneRM : r.majorIdx ≠ r.numRecParams := by omega
                  have hcargsLen : cargsa.length = spec.nP + cd.ci.nIdx := by
                    rcases hLenPin with hEq | hL
                    · exact absurd hEq hneRM
                    · rw [hCtorParamsEq, hnPc0, hmiEq, hrpEq] at hL; simpa using hL
                  have hRestBoth : AnnotTerm.mkAppN Ha cargsa =
                      AnnotTerm.mkAppN (m.acval cd.ci.ind φC)
                        ((ctd.resParAs ++ ctd.resIdxAs).map (Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1))) :=
                    hRestPin.symm.trans hRestCEq
                  have hcargsEq : cargsa = (ctd.resParAs ++ ctd.resIdxAs).map
                      (Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1)) :=
                    (AnnotTerm.mkAppN_inj hRestBoth (by
                      rw [hcargsLen, List.length_map, List.length_append, ctd.hResParLen, ctd.hResIdxLen, hnPc0])).2
                  apply List.ext_getElem (by rw [List.length_map, ctd.hResIdxLen, hisLen])
                  intro q hq1 hq2
                  have hq : q < cd.ci.nIdx := by rw [hisLen] at hq2; exact hq2
                  have hPinQ := hPinAt q (by omega)
                  rw [hcargsEq, hCtorParamsEq, hnPc0, hrpEq] at hPinQ
                  have hargGet : ((ctd.resParAs ++ ctd.resIdxAs).map
                      (Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1))).getD (spec.nP + q) default =
                      Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1) (ctd.resIdxAs[q]'(ctd.hResIdxLen.symm ▸ hq)) := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_append_right (by rw [ctd.hResParLen, hnPc0]; omega),
                      ctd.hResParLen, hnPc0, Nat.add_sub_cancel_left,
                      List.getElem?_eq_getElem (ctd.hResIdxLen.symm ▸ hq), Option.map_some, Option.getD_some]
                  rw [hargGet, interp_instSeq, chain_eq_consList] at hPinQ
                  have hysSplit : ys.map (interp V ρ) = pValsC ++ fs := by
                    dsimp only [pValsC, fs]; rw [hnPc0, ← List.map_append, List.take_append_drop]
                  rw [hysSplit, consList_append] at hPinQ
                  rw [List.getElem_map, hPinQ]
                  simp only [is, xsIdx, List.getElem_map, List.getElem_drop,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : rP + q < xs.length), Option.getD_some]
              -- Also `is = ctd.resIdxAs.map (interp V (consList fs' σB))` from `hHFits'`!
              have hFsFit' : SpineFit σB (ctd.fBs.map (·.2.2)) fs' :=
                ((ctd.hSem ρ pVals hpFit).2.1 fs').mpr hHFits'.2.1
              have his'eq : ctd.resIdxAs.map (interp V (consList fs' σB)) = is := by
                have hResEq := ((ctd.hSem ρ pVals hpFit).2.2.2.1 fs' hFsFit').1
                have hidsLen : cd.ci.nIdx = (cd.D.ids cd.mc ψC).length :=
                  ((cd.hIdxOk ρ pVals hpFit).2.2 is hisFitD).1
                apply List.ext_getElem (by rw [List.length_map, ctd.hResIdxLen, hisLen])
                intro l hl1 hl2
                have hl : l < (cd.D.ids cd.mc ψC).length := by omega
                obtain ⟨e, heAt, heVal⟩ := hHFits'.2.2 l hl
                have hIdxOk := cd.hClause.idxOk ψC _ hSatPC cd.mc (cd.hDwid ▸ cd.hmc)
                have hproj := (t_eq_tupW_iff_projS hIdxOk hisFitD htMem).mpr rfl l hl
                rw [List.getElem?_eq_getElem hl2, Option.some.injEq] at hproj
                have h1 := congrArg (·[l]?) hResEq
                rw [List.getElem?_map, List.getElem?_map, heAt,
                  List.getElem?_eq_getElem (by simpa only [List.length_map] using hl1),
                  Option.map_some, Option.map_some, Option.some.injEq] at h1
                rw [List.getElem_map, h1]
                exact heVal.trans hproj.symm
              -- Apply `subsingleton_fields_eq`!
              obtain ⟨abSub, resSub, hSubDen, hSubLen, _, hSubEq⟩ :=
                subsingleton_fields_eq u h φC rb pr hresZ hLarge hc hj
              have habSubEq : abSub = abC :=
                (mkPisAV_eq_inv (by omega) ((Option.some.inj (hSubDen.symm.trans hTVjaEnv)).trans hTVjaEq)).1
              subst abSub
              have hpSpAbP : SpineFit ρ ((abC.take spec.nP).map (·.2.2)) pVals := by
                have hnPc0' : (pr.cdOf 0 hc).ci.nPc = spec.nP := hnPc0
                have hParD : SpineFit ρ (cd.D.params ψC) pVals := by
                  dsimp only [ψC]; rw [hDeq, hψEq]; exact (rb.hParamFit ρ pVals).mp hpFit
                have hdenψ : denoteMeta m.acval env ψC 0 ctd.x.cv.type =
                    some (mkPisAV abC (AnnotTerm.mkAppN (m.acval cd.ci.ind φC) (ctd.resParAs ++ ctd.resIdxAs))) := by
                  dsimp only [ψC]; rw [hψEq, ← hTVjaEq]; exact hTVjaEnv
                have hSatAb := hParSatL ψC abC _ hdenψ (by omega)
                  (consList pVals ρ) (sat_reverse_of_spineFit hParD)
                have hSp := spineFit_of_sat_reverse (by simp [hpLen, habCLen, hnPc0']) hSatAb
                rw [hnPc0'] at hSp
                have hbvAll := denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hwfCtor.1)
                  hwfCtor.2.2.2.1 (hTVjaEq ▸ hTVjaEnv)
                have hbvAb := (bvarsBelow_mkPisAV hbvAll).1
                exact (spineFit_congr_bvarsBelow (pre := []) (ρ₁ := shiftE pVals.length 0 (consList pVals ρ)) (ρ₂ := ρ)
                  fun q F hF => by
                    rw [List.getElem?_map, List.getElem?_take] at hF
                    split at hF
                    · cases hp : abC[q]? with
                      | none => simp [hp] at hF
                      | some pq => simp only [hp, Option.map_some, Option.some.injEq] at hF; subst hF; simpa using hbvAb q pq hp
                    · exact nomatch hF).mp (by simpa [shiftE_consList] using hSp)
              have hfsEq : fs = fs' :=
                hSubEq hpSpAbC hpSpAbP (by simpa only [fs, hnPc0] using hfsFitC) hFsFit' (hisCeq.trans his'eq.symm)
              exact hFromEq rfl hfsEq
            · -- **REGIME 2 (`.plain`, `cd.D.w ψC ≠ 0`)**: direct `cd.hClause.mkInj`!
              have hfsLenD : fs.length = (cd.D.fields ψC cd.mc j).length :=
                (((ctd.hSem ρ ((ys.take spec.nP).map (interp V ρ)) hpFitC).2.1 fs).mp
                  (by simpa only [fs, hnPc0] using hfsFitC)).length_eq
              have ⟨hjEq, hfsEq⟩ := cd.hClause.mkInj ψC hw0 cd.mc (cd.hDwid ▸ cd.hmc) j fs j' fs'
                hjD hHFits'.1 hfsLenD hHFits'.2.1.length_eq (hMajEqInj.symm.trans hMajInj')
              exact hFromEq hjEq hfsEq
          | nested lvls pins =>
            -- **REGIME 2 (`.nested lvls pins`)**: `cd.D.w ψC ≠ 0` is AUTOMATIC from `h.elim_ok`!
            obtain ⟨hge, hLvlsLen, hLvlsEv, hPinsLen, hlDef, hPins⟩ := hNestedBundle lvls pins hfire
            -- Prove `Level.substFn φ ctd.x.cv.levelParams usj = ψC` on `ctd.x.cv.levelParams`!
            have hjD : j < cd.D.nctors cd.mc := by rw [← pr.hCtorsLen c hc]; exact hj
            obtain ⟨_, hCtorR⟩ := cd.hCtorReads
            obtain ⟨cvR, _, _, hFindR, _, hLpsAll, _, _⟩ := hCtorR cd.mc cd.hmc j hjD
            rw [← ctd.hCtorName, ctd.hCtorFind] at hFindR; cases hFindR
            obtain ⟨cvm, _, hFindM, hlpsEq⟩ := hLpsAll cd.mc cd.hmc
            rw [cd.hInd, cd.hFind] at hFindM; cases hFindM
            have hSubCtor : ∀ p ∈ ctd.x.cv.levelParams,
                Level.substFn φ ctd.x.cv.levelParams usj p = ψC p := by
              intro p hp
              rw [husjComp]
              simp only [Ix.Kernel.recFireComparands, hfire, ψC, hlpsEq]
              refine substFn_eq_of_eval_eq φ φC ctd.x.cv.levelParams _ cd.ci.lvls
                (by rw [List.length_map, hLvlsLen, cd.hLvlsLen, hlpsEq]) (by rw [cd.hLvlsLen, hlpsEq])
                (fun i hi => ?_) p hp
              have hiL : i < lvls.length := by rw [hLvlsLen, cd.hLvlsLen, hlpsEq]; exact hi
              have hget1 : (lvls.map (Level.subst r.cv.levelParams us)).getD i default =
                  Level.subst r.cv.levelParams us (lvls[i]'hiL) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiL,
                  Option.map_some, Option.getD_some]
              have hget2 : cd.ci.lvls.getD i default = cd.ci.lvls[i]'(hLvlsLen ▸ hiL) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLvlsLen ▸ hiL), Option.getD_some]
              rw [hget1, hget2, Ix.Kernel.Level.eval_subst,
                Ix.Kernel.Level.eval_ext (hlDef _ (List.getElem_mem hiL)) hφCAg]
              have hEv := congrArg (·[i]?) (hLvlsEv φC)
              rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hiL,
                List.getElem?_eq_getElem (hLvlsLen ▸ hiL), Option.map_some, Option.map_some,
                Option.some.injEq] at hEv
              exact hEv
            have hwfCtor := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind)
            have hTVjaEnv : denoteMeta m.acval env ψC 0 ctd.x.cv.type = some TVja := by
              obtain ⟨cvTyA, hcvTyDen⟩ := u.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) ψC
              have hInstDen : denoteMeta m.acval env φ 0
                  (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams usj) = some cvTyA := by
                rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 ctd.x.cv.type,
                  denoteMeta_params_ext m hSubCtor 0 ctd.x.cv.type hwfCtor.2.1]
                exact hcvTyDen
              have hEq := Option.some.inj (hTVjaBare.symm.trans (hAcMono hInstDen))
              rwa [hEq]
            have hAcCtorψC : uBare.mp.base2.acval rl.ctor (Level.substFn φ ctd.x.cv.levelParams usj) =
                m.acval ctd.x.cv.name ψC := by
              rw [hAcCtorEq]
              exact m.acval_params _ _ ctd.hCtorFind _ _ hSubCtor
            -- Establish pin agreement `hpAgree` via `hPins` + `hNestEq`!
            have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
            have hpAgree : (ys.take cd.ci.nPc).map (interp V ρ) = cd.dsAs.map (interp V σB) := by
              apply List.ext_getElem (by simp [hysLen, hCtorParamsEq, hdsAsLen])
              intro i h1 h2
              have hi : i < cd.ci.nPc := by simp [hdsAsLen] at h2; exact h2
              obtain ⟨vpa, hvpaEnv, _, hPinVal⟩ := hPins i hi
              have hEqNest := hNestEq lvls pins hfire i (hCtorParamsEq.symm ▸ hi) vpa (hAcMono hvpaEnv)
              obtain ⟨restPre, hfitPre⟩ := hfitR.take r.numRecParams
              have htakeXs : (xs ++ [majTerm]).take r.numRecParams = xs.take r.numRecParams :=
                List.take_append_of_le_length (by omega)
              rw [htakeXs] at hfitPre
              have hValEq := hPinVal ρ (xs.take r.numRecParams) tyRA restPre
                (by simp [hxsLen, hmiEq, hrpEq]) htyEnv (hTVaEq ▸ hfitPre) (by rw [hrpEq]; exact hpreFit)
              rw [List.getElem_map, List.getElem_map, List.getElem_take]
              have hyGet : ys.getD i default = ys[i]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              have hdGet : cd.dsAs.getD i default = cd.dsAs[i]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              rw [← hyGet, ← hdGet]
              exact hEqNest.trans (by simpa [hrpEq, preVals, xsPre, pVals, σB] using hValEq)
            -- Invoke Helper 6.3 (`aux_ctor_fields_fit`)!
            obtain ⟨hFsFit, hCtorVal⟩ := aux_ctor_fields_fit u h φC rb pr hc hj hpFit
              (by dsimp only [cd, ctd] at hCtorParamsEq hNFieldsEq; omega) hTVjaEnv hfitC hpAgree
            have hMajEqInj : majVal = cd.D.inj ψC cd.mc j fs := by
              dsimp only [majVal, majTerm]; rw [hAcCtorψC]; exact hCtorVal
            have hwNe0 : cd.D.w ψC ≠ 0 := by
              intro hw0
              have hresZ : spec.resSort.eval φC = 0 := (cd.hAux hge).2.symm.trans hw0
              rcases h.elim_ok with ⟨_, helZ, _⟩ | ⟨_, _, _, _, _, _, hSubG5⟩
              · dsimp only [ℓ] at hℓ; rw [helZ] at hℓ; exact absurd rfl hℓ
              · obtain ⟨hM1, hCls1, _⟩ := hSubG5 ⟨φC, hresZ⟩; omega
            have hfsLenD : fs.length = (cd.D.fields ψC cd.mc j).length :=
              (((ctd.hSem ρ pVals hpFit).2.1 fs).mp hFsFit).length_eq
            have ⟨hjEq, hfsEq⟩ := cd.hClause.mkInj ψC hwNe0 cd.mc (cd.hDwid ▸ cd.hmc) j fs j' fs'
              hjD hHFits'.1 hfsLenD hHFits'.2.1.length_eq (hMajEqInj.symm.trans hMajInj')
            exact hFromEq hjEq hfsEq
        obtain ⟨hFsFit, hisEq, hMajEqInj⟩ := hCore
        -- Fire `blockRecLeaf_facts` + `genA0_facts` + `rule_rhs_reads_eq`!
        refine ⟨?_, fun hxsWd hysWd => ?_⟩
        · have hLeafIota := (blockRecLeaf_facts u h ψ ρ).2 c hc j hj preVals fs hpreFit hFsFit
          have hGenEval := hgenA0Eval hℓ ρ preVals fs hpreFit hFsFit
          rw [interp_mkAppN, interp_mkAppN, hAcSelf ψ, hRaEq ρ]
          conv => lhs; rw [← List.foldl_map]
          conv => rhs; rw [← List.foldl_map]
          change appList (interp V ρ (blockRecLeaf u h c ψ)) ((xs ++ [majTerm]).map (interp V ρ)) =
            appList (interp V ρ genA0) ((xs.take r.numRecParams ++ ys.drop rl.ctorParams).map (interp V ρ))
          rw [hMapSplit, List.map_append, hrpEq, hCtorParamsEq]
          change appList (interp V ρ (blockRecLeaf u h c ψ)) (preVals ++ is ++ [majVal]) =
            appList (interp V ρ genA0) (preVals ++ fs)
          rw [hisEq, hMajEqInj, hLeafIota, hGenEval]
        · -- RHS `WellDenotedV` via `wellDenotedV_mkAppN_of_piTeleR`!
          have hAppAppend : ∀ (f : AnnotTerm) (as bs : List AnnotTerm),
              AnnotTerm.mkAppN f (as ++ bs) = AnnotTerm.mkAppN (AnnotTerm.mkAppN f as) bs := by
            intro f as bs; induction as generalizing f with | nil => rfl | cons a as ih => exact ih (.app f a)
          rw [hAppAppend, hrpEq, hCtorParamsEq]
          have hStep1 := wellDenotedV_mkAppN_of_piTeleR (ℓ := ℓ)
            (T := teleOfFields ρ (pr.preBs.map (·.2.2)))
            (f := Ra) (args := xs.take rP)
            (hRaWd ρ) ((hRaEq ρ).symm ▸ hgenA0Mem ρ)
            (fun a ha => hxsWd a (List.mem_of_mem_take ha))
            ((fitsS_teleOfFields (V := V) (ρ := ρ)).mpr hpreFit)
            (fun h0 _ _ => absurd h0 hℓ)
          have hStep2 := wellDenotedV_mkAppN_of_piTeleR (ℓ := ℓ)
            (T := teleOfFields σB (ctd.fBs.map (·.2.2)))
            (f := AnnotTerm.mkAppN Ra (xs.take rP))
            (args := ys.drop cd.ci.nPc)
            hStep1.1 hStep1.2
            (fun b hb => hysWd b (List.mem_of_mem_drop hb))
            ((fitsS_teleOfFields (V := V) (ρ := σB)).mpr hFsFit)
            (fun h0 _ _ => absurd h0 hℓ)
          exact hStep2.1
  -- 7. Invoke `stageUniformRecsBareSwap` and conclude!
  obtain ⟨u₃, _, hext, hlfp⟩ := stageUniformRecsBareSwap u spec.recs leaves
    h.recs_fresh h.recs_nodup h.recs_notReserved h.recs_notProjShape
    hwfTy hleaf htyStep hwfRules hctors
    (fun mBare hmBare r hr rl hrl hni φ =>
      RecRuleLaw.congr_acval (hacBare.trans hmBare.symm) (hrecLawsBare r hr rl hrl hni φ))
  rw [h.env_eq, consRecs]
  exact ⟨u₃, hext, hlfp⟩

end Ix.Kernel.Model.Uniform
