import IxCK.Kernel.Verify.Inductives.BlockFastRulesJRun
import IxCK.Kernel.Verify.BlockFast
import IxCK.Kernel.Verify.CoreFastThmBlind
import IxCCAiur.IxVM.BlockRouteAdded

/-! # The uniform installer's record of a silent run, at any store

`checkBlock_fast_rulesJ` reads an accepted silent run of `checkBlock` as `DeclBlockRunJ` over a
judgement package, which needs the starting store closed. The shape of what the run installs
does not depend on the package: `checkBlock_declBlockRunJ_lift` reads the same run as
`DeclBlockRunJ` over the judgements the silent operations themselves make (`opsJudgements`),
from any store, asking only that the level test be sound. `checkBlockFO_added_props` then
states, off `declBlockRunJ_added` / `_block_fresh` / `_block_unreserved`, what an accepted
`checkBlockFO` prepends.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

variable {md : Mode}

/-- The silent operations, their errors made internal, at every store. -/
def liftOps (ops : CheckerOps md (SilentM md)) : CheckerOps md (CheckM md) where
  annotate env d e := fromSilent (ops.annotate env d e)
  inferType env d e := fromSilent (ops.inferType env d e)
  isDefEq env d a b := fromSilent (ops.isDefEq env d a b)
  ensureSort env d e := fromSilent (ops.ensureSort env d e)
  whnf env d e := fromSilent (ops.whnf env d e)
  leqLevel l r := fromSilent (ops.leqLevel l r)
  orElse x k := fromSilent (ops.orElse (toSilent x) (fun e => toSilent (k e)))

theorem opsAgreeAt_liftOps (ops : CheckerOps md (SilentM md)) (env : Env md) :
    OpsAgreeAt (liftOps ops) ops env where
  annotate _ _ := toSilent_fromSilent _
  inferType _ _ := toSilent_fromSilent _
  isDefEq _ _ _ := toSilent_fromSilent _
  ensureSort _ _ := toSilent_fromSilent _
  whnf _ _ := toSilent_fromSilent _
  leqLevel _ _ := toSilent_fromSilent _

/-- The judgements a set of operations makes: each call's accepted result. -/
def opsJudgements (G : CheckerOps md (CheckM md)) : Judgements md where
  annot env d e e' := G.annotate env d e = .ok e'
  infer env d e t := G.inferType env d e = .ok t
  defeq env d a b := G.isDefEq env d a b = .ok true
  sort env d t u := G.ensureSort env d t = .ok u
  isZero _ := True
  thmValue v _ := v
  whnf env d e w := G.whnf env d e = .ok w

theorem opsJudged_liftOps {ops : CheckerOps md (SilentM md)}
    (hleq : ∀ l r, ops.leqLevel l r = .ok true → ∀ φ, Level.eval φ l ≤ Level.eval φ r) :
    OpsJudged (liftOps ops) (opsJudgements (liftOps ops)) where
  annot _ _ _ _ h := h
  infer _ _ _ _ h := h
  defeq _ _ _ _ h := h
  sort _ _ _ _ h := h
  whnf _ _ _ _ h := h
  leq l r h := hleq l r (fromSilent_eq_ok h)

section Transport

variable {G : CheckerOps md (CheckM md)} {ops : CheckerOps md (SilentM md)}

theorem toSilent_genRecCheck_all (hR : ∀ e, OpsAgreeAt G ops e) (fe : FEnv md)
    (p : BlockShape md) (nestedBit : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    toSilent (genRecCheck (ShadowOps.ofOps G) fe p nestedBit params tbl rd Ms cvTas block) =
      genRecCheck (ShadowOps.ofOps ops) fe p nestedBit params tbl rd Ms cvTas block := by
  have hA := hR fe.env
  unfold genRecCheck
  simp only [ShadowOps.ofOps, toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_mapM, toSilent_targetRecPins, toSilent_classStreamRecsAt hA,
    toSilent_classesNfsAt hA, toSilent_classesCtorsAt hA, toSilent_classFormerTy,
    toSilent_classRecTysOkAt hA]
  congr 1; funext u
  congr 1; funext cvRis
  split
  · split
    · rfl
    · congr 1; funext Ms'
      congr 1; funext ctors
      split
      · congr 1; funext fTys
        congr 1; funext pre
        refine silent_bind_congr_ok (fun cvGs _ => ?_)
        simp only [toSilent_classRecsRulesOkAt (hR _)]
      · rfl
  · rfl

theorem toSilent_checkBlockRec_all (hR : ∀ e, OpsAgreeAt G ops e) (env : Env md)
    (p : BlockParts md) (nested : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    toSilent (checkBlockRec G env p nested params tbl rd Ms block cvTas) =
      checkBlockRec ops env p nested params tbl rd Ms block cvTas := by
  unfold checkBlockRec
  simp only [toSilent_bind, toSilent_pure,
    toSilent_genRecCheck_all hR (mkFEnv env), toSilent_checkTgtRulesFire]

theorem toSilent_checkBlockPass_all (hR : ∀ e, OpsAgreeAt G ops e) (env : Env md)
    (p₀ : BlockParts md) (isRec : Bool) :
    toSilent (checkBlockPass G env p₀ isRec) = checkBlockPass ops env p₀ isRec := by
  unfold checkBlockPass
  rw [← toSilent_checkBlockIndsAt (hR env)]
  apply toSilent_bind_of_ok
  rintro ⟨env₁, cvTas, p₁⟩ _
  have hA₁ := hR env₁
  simp only [toSilent_bind, toSilent_pure, toSilent_checkBlockCtorsAt hA₁, toSilent_blockNestCtx,
    toSilent_checkBlockClassesAt (fe₁ := mkFEnv env₁) hA₁ hA₁,
    toSilent_checkBlockPositivityAt hA₁, toSilent_nestSeedsAt hA₁]

theorem toSilent_checkBlockTail_all (hR : ∀ e, OpsAgreeAt G ops e)
    (block : List (ConstantInfo md)) (q : BlockPass md (Env md)) :
    toSilent (checkBlockTail G block q) = checkBlockTail ops block q := by
  unfold checkBlockTail
  simp only [toSilent_bind, toSilent_checkBlockIdxSortsAt (hR _), toSilent_checkBlockRec_all hR, toSilent_checkStoredRecs, toSilent_checkTgtRulesFire,
    toSilent_checkBlockTables]

end Transport

/-- **An accepted silent run of the installer is its record over the judgements its own
operations make**, from any store, when the operations' level test is sound. -/
theorem checkBlock_declBlockRunJ_lift {ops : CheckerOps md (SilentM md)}
    (hleq : ∀ l r, ops.leqLevel l r = .ok true → ∀ φ, Level.eval φ l ≤ Level.eval φ r)
    {recs? : Option (BlockRecords md)} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : checkBlock recs? ops env block p₀ = .ok env₂) :
    DeclBlockRunJ (opsJudgements (liftOps ops)) env block p₀ env₂ := by
  obtain ⟨hnd₁, hnd₂, q, hP, hG, hT⟩ := checkBlock_silent_inv h
  have hR : ∀ e, OpsAgreeAt (liftOps ops) ops e := opsAgreeAt_liftOps ops
  have hP' : checkBlockPass (liftOps ops) env p₀ (blockRawRec p₀) = .ok q :=
    toSilent_eq_ok ((toSilent_checkBlockPass_all hR env p₀ _).trans hP)
  have hT' : checkBlockTail (liftOps ops) block q = .ok env₂ :=
    toSilent_eq_ok ((toSilent_checkBlockTail_all hR block q).trans hT)
  exact declBlockRunJ_of_parts (opsJudged_liftOps hleq) hnd₁ hnd₂ hP'
    (gatePass_silent_memberFree hG) hT'

/-- **What an accepted `checkBlockFO` prepends**, from any store: the block's entries are
fresh at the base; every added entry is a block entry's name (not reserved, of no
projection-function shape), or the projection table of a block former added alongside it;
every added former is a block entry. -/
theorem checkBlockFO_added_props {env env' : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md} {natOps : Bool}
    {recs? : Option (BlockRecords md)}
    (hp₀ : blockParts?FO nP block = some p₀)
    (h : checkBlockFO recs? natOps env block p₀ = .ok env') :
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      (∀ ci ∈ block, env.find? ci.name = none) ∧
      (∀ c ∈ added,
        (c.name ∈ block.map ConstantInfo.name ∧
          keyListContainsFO reservedBasisNames c.name = false ∧
          keyIsProjFnShapeFO c.name = false) ∨
        (∃ T ∈ block.map ConstantInfo.name,
          keyListContainsFO reservedBasisNames T = false ∧
          c.name = projTableName T ∧
          (∃ tbl, c = .projInfo tbl) ∧
          ∃ cT ∈ added, cT.name = T)) ∧
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → cv.name ∈ block.map ConstantInfo.name) := by
  rw [BlockFast.blockParts?FO_eq] at hp₀
  rw [BlockFast.checkBlockFO_eq] at h
  have hrun := checkBlock_declBlockRunJ_lift
    (fastOpsPackNat_rulesJND (md := md) natOps fastCheckFuel false).leq h
  obtain ⟨added, hEq, hAdd⟩ := declBlockRunJ_added hp₀ hrun
  have hFr := declBlockRunJ_block_fresh hp₀ hrun
  have hUnres := declBlockRunJ_block_unreserved hp₀ hrun
  have hMemOf : ∀ c ∈ added, (∃ cv caps, c = .indInfo cv caps) →
      ∃ c₀ ∈ block, c.name = c₀.name ∧ c.name.isProjFnShape = false := by
    intro c hc hInd
    rcases hAdd c hc with ⟨c₀, hc₀, hn, -, hpf, -⟩ | ⟨-, -, ⟨tbl, rfl⟩, -⟩
    · exact ⟨c₀, hc₀, hn, hpf⟩
    · obtain ⟨_, _, h⟩ := hInd; exact nomatch h
  refine ⟨added, hEq, hFr, fun c hc => ?_, fun c hc cv caps hcInd => ?_⟩
  · rcases hAdd c hc with ⟨c₀, hc₀, hn, -, hpf, -⟩ | ⟨ms, -, hTbl, hn, cT, hcT, cv, caps, rfl, hcv⟩
    · refine Or.inl ⟨hn ▸ List.mem_map_of_mem hc₀, ?_, by rw [keyIsProjFnShapeFO_eq]; exact hpf⟩
      rw [keyListContainsFO_eq, hn]; exact hUnres c₀ hc₀
    · obtain ⟨c₀, hc₀, hn₀, -⟩ := hMemOf _ hcT ⟨cv, caps, rfl⟩
      have hn₀' : cv.name = c₀.name := hn₀
      refine Or.inr ⟨ms.cvT.name, ?_, ?_, hn, hTbl, _, hcT, hcv⟩
      · rw [← hcv, hn₀']; exact List.mem_map_of_mem hc₀
      · rw [keyListContainsFO_eq, ← hcv, hn₀']
        exact hUnres c₀ hc₀
  · obtain ⟨c₀, hc₀, hn, -⟩ := hMemOf c hc ⟨cv, caps, hcInd⟩
    subst hcInd
    have hn' : cv.name = c₀.name := hn
    rw [hn']; exact List.mem_map_of_mem hc₀

end Ix.Kernel
