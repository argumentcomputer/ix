module

public import IxCK.Kernel.Semantics.Inductives.DeclBlock
public import IxCK.Kernel.Semantics.DeclJ
public import IxCK.Kernel.Verify.Inductives.BlockGateInv

@[expose] public section

/-!
# `DeclBlockRunJ`: the uniform inductive route over a judgement package

`DeclBlockRun μ F` (`Semantics/Inductives/DeclBlock.lean`) records the stage runs of the
uniform installer at the kernel's reference operations `fueledOps μ F`. This module states the
same record over a judgement package `J` (`Judgements`, `Semantics/DeclJ.lean`):

* every stage that calls the checker's operations is the SAME executed stage, run at an
  operations record `ops` whose every success is a judgement of `J` (`OpsJudged ops J`): an
  annotation is `J.annot`, an inferred type `J.infer`, a definitional equality `J.defeq`, a
  sort `J.sort`, a weak-head normal form `J.whnf`, a level comparison true at every
  assignment. One record serves every stage, so the stages read one another's results
  as the run does (the positivity walk's table, its normal forms and its kinds are the ones
  the recursor stage reads);
* the stages that call no operation (the walk's context, the stored recursors' comparison,
  the firing guard, the projection tables) are the executed functions themselves, as in
  `DeclBlockRun`;
* the run's verdicts that a model proof needs and that no package gives are carried as the
  executed equations: the member-freeness scan of the walked normal forms
  (`Inductives.Gate.memberFree`, `BlockGateLean.lean`). The kernel's `whnf` introduces no
  member constant (`Verify/Inductives/NfMemberFree.lean`); a package's reduction can
  (`Fixtures/RulesTierRed.lean`), so over a package the model reads the scan's verdict.

Because every stage is stated through the executed function's name, a change to a stage's
code changes the proofs about it, not this statement. The positivity walk's derivation over a
package (`PosD`, `Verify/Inductives/PosDeriv.lean`) is read off the walk's run at `ops`
(`checkBlockPositivity_deriv`, `nestSeeds_deriv`, at the package `opsJ ops`) and moved to `J`
(`PosD.map`), with the run's own table.

The kernel's runs are an instance: `OpsJudged (fueledOps μ F) (runJ μ F)` holds
(`opsJudged_fueledOps`), and an accepted run of the executed entry `checkBlock` at any
operations gives the record at those operations (`declBlockRunJ_of_checkBlock`).
-/

namespace Ix.Kernel.Semantics

variable {md : Mode}

open Ix.Kernel (Env Expr Key Level CheckMode ConstantVal ConstantInfo CheckerOps
  BlockShape BlockParts NestFieldKind fueledOps
  checkBlockInds checkBlockCtors checkBlockPositivity checkBlockIdxSorts
  checkBlockRec checkStoredRecs tgtStoredRules checkBlockTables
  consBlockCtors consBlockRecsT blockNestedBit blockRawRec TargetMajor NestState)

/-- **Checker operations whose every success is a judgement of `J`**: an annotation, an
inferred type, a definitional equality, a sort, a weak-head normal form, and a level
comparison that holds at every assignment. The kernel's operations at fuel `F` are such
operations for its run package (`opsJudged_fueledOps`). -/
structure OpsJudged (ops : CheckerOps md (CheckM md)) (J : Judgements md) : Prop where
  annot : ∀ env d e e', ops.annotate env d e = .ok e' → J.annot env d e e'
  infer : ∀ env d e t, ops.inferType env d e = .ok t → J.infer env d e t
  defeq : ∀ env d a b, ops.isDefEq env d a b = .ok true → J.defeq env d a b
  sort : ∀ env d t u, ops.ensureSort env d t = .ok u → J.sort env d t u
  whnf : ∀ env d e w, ops.whnf env d e = .ok w → J.whnf env d e w
  leq : ∀ l r, ops.leqLevel l r = .ok true → ∀ φ : LevelParam → Nat,
    Level.eval φ l ≤ Level.eval φ r

/-- **The uniform inductive declaration over a judgement package**: the stage runs of
`checkBlock` (`DeclBlockRun`'s conjuncts 1 to 10) at operations judged by `J`, and the
member-freeness verdict on the walked normal forms (conjunct 11). `env` is the pre-block
environment, `p₀` the recognised record, `env₂` the installed environment. -/
def DeclBlockRunJ (J : Judgements md) (env : Env md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) (env₂ : Env md) : Prop :=
  (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
  ∃ (ops : CheckerOps md (CheckM md)), OpsJudged ops J ∧
  ∃ (isRec : Bool) (env₁ : Env md) (cvTas : List (ConstantVal md)) (p₁ : BlockShape md)
    (p : BlockParts md) (ctorsAs : List (List (ConstantVal md × Nat)))
    (sortsss : List (List (List Level))) (ctx : NestCtx md) (holes : List (Expr md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (kinds : List (List (List NestFieldKind)))
    (nfs : List (List (Expr md))) (pos st : NestState md) (isorts : List (List Level))
    (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))),
    -- 1  the k formers
    checkBlockInds ops env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
    p = p₀.complete p₁ ∧
    -- 2  the constructors, per member, at the environment holding all k formers
    checkBlockCtors ops env₁ env₁ p.toBlockShape (p.members.zip cvTas)
      = .ok (ctorsAs, sortsss) ∧
    -- 3  the walk's context; the classes the stream's recursor family eliminates
    blockNestCtx (m := CheckM md) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) ∧
    checkBlockClasses ops (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) ∧
    -- 4  the positivity walk on the stored constructors, then every outside class
    checkBlockPositivity ops env₁ env₁.find? p cvTas ctorsAs = .ok (kinds, nfs, pos) ∧
    nestSeeds ops env₁ ctx (classSeeds ctx holes Ms) pos = .ok st ∧
    -- 5  the formers carry the record at the syntactic `is_rec`
    isRec = blockRawRec p₀ ∧
    -- 6  every member's index binders' sorts
    checkBlockIdxSorts ops env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
    -- 7  the generated recursor stage on the walk's table
    checkBlockRec ops (consBlockCtors p.nP ctorsAs env₁) p (blockNestedBit p.toBlockShape kinds)
      ctx.params st.ctorNfs.toList rd Ms block cvTas = .ok out ∧
    -- 8  the stored recursors checked against the generated ones
    checkStoredRecs (m := CheckM md) (consBlockCtors p.nP ctorsAs env₁).find?
      p.toBlockShape rd block out = .ok out' ∧
    -- 9  every rule of that family, at the type it is consed with, fires
    (∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
      ∀ rl ∈ tgtStoredRules (consBlockCtors p.nP ctorsAs env₁).find?
          (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) ∧
    -- 10 the install spine
    checkBlockTables (m := CheckM md) p.toBlockShape
      (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
      (consBlockRecsT (consBlockCtors p.nP ctorsAs env₁).find?
        (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) p.toBlockShape 0 out'
        (consBlockCtors p.nP ctorsAs env₁)) = .ok env₂ ∧
    -- 11 the walked normal forms name no member
    Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok

/-! ## The kernel's runs are an instance -/

/-- The kernel's operations at fuel `F` are judged by its run package. -/
theorem opsJudged_fueledOps (μ : CheckMode) (F : Nat) :
    OpsJudged (fueledOps (md := md) μ F) (runJ μ F) where
  annot _ _ _ _ h := h
  infer _ _ _ _ h := h
  defeq _ _ _ _ h := h
  sort _ _ _ _ h := h
  whnf _ _ _ _ h := h
  leq l r h := by
    change (Ix.Kernel.liftFueled "level comparison" (Level.leq l r) : CheckM md Bool)
      = .ok true at h
    cases hl : Level.leq l r with
    | none => rw [hl] at h; exact nomatch h
    | some b =>
      rw [hl] at h
      obtain rfl : b = true := Except.ok.inj h
      exact Level.leq_sound hl

/-- A judged record of a package whose relations contain `J₁`'s is one of `J₂`'s. -/
theorem OpsJudged.mono {ops : CheckerOps md (CheckM md)} {J₁ J₂ : Judgements md}
    (h : OpsJudged ops J₁)
    (hannot : ∀ env d e e', J₁.annot env d e e' → J₂.annot env d e e')
    (hinfer : ∀ env d e t, J₁.infer env d e t → J₂.infer env d e t)
    (hdefeq : ∀ env d a b, J₁.defeq env d a b → J₂.defeq env d a b)
    (hsort : ∀ env d t u, J₁.sort env d t u → J₂.sort env d t u)
    (hwhnf : ∀ env d e w, J₁.whnf env d e w → J₂.whnf env d e w) :
    OpsJudged ops J₂ where
  annot env d e e' hr := hannot env d e e' (h.annot env d e e' hr)
  infer env d e t hr := hinfer env d e t (h.infer env d e t hr)
  defeq env d a b hr := hdefeq env d a b (h.defeq env d a b hr)
  sort env d t u hr := hsort env d t u (h.sort env d t u hr)
  whnf env d e w hr := hwhnf env d e w (h.whnf env d e w hr)
  leq := h.leq

/-! ## The record of an accepted run -/

/-- **One pass, inverted, at any operations.** -/
theorem checkBlockPass_invAt {ops : CheckerOps md (CheckM md)} {env : Env md}
    {p₀ : BlockParts md} {isRec : Bool} {q : Ix.Kernel.BlockPass md (Env md)}
    (h : Ix.Kernel.checkBlockPass ops env p₀ isRec = .ok q) :
    ∃ (p₁ : BlockShape md) (ctx : NestCtx md) (holes : List (Expr md)) (pos st : NestState md),
      checkBlockInds ops env p₀ isRec = .ok (q.env₁, q.cvTas, p₁) ∧
      checkBlockCtors ops q.env₁ q.env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip q.cvTas) = .ok (q.ctorsAs, q.sortsss) ∧
      blockNestCtx (m := CheckM md) (p₀.complete p₁).toBlockShape q.cvTas q.env₁.find?
        = .ok (ctx, holes) ∧
      checkBlockClasses ops (mkFEnv q.env₁) q.env₁ (p₀.complete p₁).toBlockShape
        ctx.params q.ctorsAs = .ok (q.rd, q.cls) ∧
      checkBlockPositivity ops q.env₁ q.env₁.find? (p₀.complete p₁) q.cvTas q.ctorsAs
        = .ok (q.kinds, q.nfs, pos) ∧
      nestSeeds ops q.env₁ ctx (classSeeds ctx holes q.cls) pos = .ok st ∧
      q.params = ctx.params ∧ q.tbl = st.ctorNfs ∧ q.p = p₀.complete p₁ := by
  unfold Ix.Kernel.checkBlockPass at h
  obtain ⟨r₁, hInd, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨env₁, cvTas, p₁⟩ := r₁
  try simp only at h
  obtain ⟨r₂, hCtors, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨ctorsAs, sortsss⟩ := r₂
  try simp only at h
  obtain ⟨⟨ctx, holes⟩, hctx, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨⟨rd, Ms⟩, hcls, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨⟨kinds, nfs, pos⟩, hK, h⟩ := Ix.Kernel.exceptBind_ok h
  try simp only at h
  obtain ⟨st, hst, h⟩ := Ix.Kernel.exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, rfl, rfl, rfl⟩

/-- **The tail, inverted, at any operations.** -/
theorem checkBlockTail_invAt {ops : CheckerOps md (CheckM md)} {env₂ : Env md}
    {block : List (ConstantInfo md)} {q : Ix.Kernel.BlockPass md (Env md)}
    (h : Ix.Kernel.checkBlockTail ops block q = .ok env₂) :
    ∃ (isorts : List (List Level))
      (out out' : List (ConstantVal md × TargetMajor md × List (Expr md))),
      checkBlockIdxSorts ops q.env₁ q.p.toBlockShape (q.p.members.zip q.cvTas) = .ok isorts ∧
      checkBlockRec ops (consBlockCtors q.p.nP q.ctorsAs q.env₁)
        q.p (blockNestedBit q.p.toBlockShape q.kinds) q.params q.tbl.toList q.rd q.cls block
          q.cvTas = .ok out ∧
      checkStoredRecs (m := CheckM md) (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
        q.p.toBlockShape q.rd block out = .ok out' ∧
      (∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out'[j]? = some t →
        ∀ rl ∈ tgtStoredRules (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
            (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) t.1
            (q.p.toBlockShape.majorIdxAt j) (q.p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
          rl.fire ≠ .inert) ∧
      checkBlockTables (m := CheckM md) q.p.toBlockShape
        (q.p.members.zip (q.ctorsAs.zip (q.sortsss.zip q.p.memberSorts)))
        (consBlockRecsT (consBlockCtors q.p.nP q.ctorsAs q.env₁).find?
          (·.constsResolve (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape 0 out'
          (consBlockCtors q.p.nP q.ctorsAs q.env₁)) = .ok env₂ := by
  unfold Ix.Kernel.checkBlockTail at h
  obtain ⟨isorts, hsorts, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨out, hRec, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨out', hSt, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨u, hFire, h⟩ := Ix.Kernel.exceptBind_ok h
  refine ⟨isorts, out, out', hsorts, hRec, hSt, fun j t ht => ?_, h⟩
  have := Ix.Kernel.checkTgtRulesFire_ok hFire j t ht
  simpa using this

/-- **An accepted run of the executed entry gives the record**, at any operations judged by
`J`. -/
theorem declBlockRunJ_of_checkBlock {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hJ : OpsJudged ops J) {recs? : Option (Ix.Kernel.BlockRecords md)} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : Ix.Kernel.checkBlock recs? ops env block p₀ = .ok env₂) :
    DeclBlockRunJ J env block p₀ env₂ := by
  obtain ⟨hnd₁, hnd₂, -, -, q, hP, hG, hT, -⟩ := Ix.Kernel.checkBlock_inv h
  obtain ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, hpar, htbl, hp⟩ :=
    checkBlockPass_invAt hP
  obtain ⟨isorts, out, out', hsorts, hRec, hSt, hFire, hTbl⟩ := checkBlockTail_invAt hT
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmf⟩ :=
    Ix.Kernel.gatePass_inv hG
  rw [hpar, htbl] at hRec
  exact ⟨hnd₁, hnd₂, ops, hJ, blockRawRec p₀, q.env₁, q.cvTas, p₁, q.p, q.ctorsAs, q.sortsss,
    ctx, holes, q.rd, q.cls, q.kinds, q.nfs, pos, st, isorts, out, out', hInd, hp,
    hp ▸ hCtors, hp ▸ hctx, hp ▸ hcls, hp ▸ hK, hst, rfl, hp ▸ hsorts, hp ▸ hRec, hp ▸ hSt,
    hp ▸ hFire, hp ▸ hTbl, hp ▸ hmf⟩

/-- **The uniform installer's route** for an inductive declaration: the block's recognised
record and the installer's run over it at a package. -/
def BlockRouteJ (J : Judgements md) (env : Env md) (block : List (ConstantInfo md)) (nP : Nat)
    (env₂ : Env md) : Prop :=
  ∃ p₀, Ix.Kernel.blockParts? nP block = some p₀ ∧ DeclBlockRunJ J env block p₀ env₂

/-- **The kernel's run of the executed entry**, as the record over its run package. -/
theorem declBlockRunJ_runJ {μ : CheckMode} {F : Nat} {recs? : Option (Ix.Kernel.BlockRecords md)}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : Ix.Kernel.checkBlock recs? (fueledOps μ F) env block p₀ = .ok env₂) :
    DeclBlockRunJ (runJ μ F) env block p₀ env₂ :=
  declBlockRunJ_of_checkBlock (opsJudged_fueledOps μ F) h

end Ix.Kernel.Semantics
