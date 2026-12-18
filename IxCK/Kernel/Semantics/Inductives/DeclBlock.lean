module

public import IxCK.Kernel.Verify.Inductives.BlockInv
public import IxCK.Kernel.Inductives.BlockGateLean

@[expose] public section

/-!
# `DeclBlockRun`: the inductive declaration relation at k members

The `.indDecl` arm of `checkDeclU` (`IxCK/Kernel/CheckDecl.lean`): the
uniform installer `checkBlockGated` (`IxCK/Kernel/Inductives/BlockTail.lean`)
at any Lean-faithfulness gate, in particular the executed `checkBlock`'s
(`leanGate`), recorded as a run
relation: the two distinct-name guards, the k type formers' run (constant check,
official's telescope loop, the result sort, and — from member 1 on —
official's two agreements), the constructors' runs per member at the
environment holding ALL the formers, the kinds classified against the
whole member list, the capability record the block owes, every member's index binders' sorts, the kinds
re-checked on the stored constructors at the TARGET each carries, the
recursor stage, the stored recursors checked against the generated ones, and
the install spine (the constructors consed, the checked recursors consed with
their rules, a projection table per structure-like member).

**The recursor stage is one opaque conjunct** — `checkBlockRec … =
.ok rs`, the generated recursor stage (`genRecCheck`, on the raw
`block`: its pins read the stream's recursor records) and its guard that
every generated rule, as the install stores it, fires
(`checkTgtRulesFire`).  The family the install conses is the one
`checkStoredRecs` returns: at a member major the stored recursor up to Lean's
type-annotation consumption (`leanRecEq`), with the generated binders' data; at
an outside major the generated one.  Its rules fire at the type it is consed
with (conjunct 9).
-/

namespace Ix.Kernel.Semantics

variable {md : Mode}

open Ix.Kernel (Env Expr Key Level CheckMode ConstantVal ConstantInfo
  BlockShape BlockParts MemberShape NestFieldKind RecRule fueledOps
  checkBlockInds checkBlockCtors checkBlockPositivity checkBlockIdxSorts
  checkBlockRec checkStoredRecs tgtStoredRules checkBlockTables checkBlockPass checkBlockTail
  checkBlockGated checkBlock
  consBlockCtors consBlockRecs consBlockRecsT blockCapsAt
  blockNestedBit blockRawRec BlockPass TargetMajor NestKey NestState)

/-- **The uniform inductive declaration, as checked**: the stage runs
of `checkBlock`.  `env` is the pre-block environment; `p₀` the
recognised record; the one pass runs at official's `is_rec`
(`blockRawRec`). -/
def DeclBlockRun (μ : CheckMode) (F : Nat) (env : Env md) (block : List (ConstantInfo md))
    (p₀ : (BlockParts md)) (env₂ : Env md) : Prop :=
  (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
  ∃ (isRec : Bool) (env₁ : Env md) (cvTas : List (ConstantVal md)) (p₁ : (BlockShape md)) (p : (BlockParts md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (sortsss : List (List (List Level)))
    (ctx : NestCtx md) (holes : List (Expr md)) (rd : (ClassRead md)) (Ms : List (TargetMajor md))
    (kinds : List (List (List NestFieldKind))) (nfs : List (List (Expr md))) (pos st : (NestState md))
    (isorts : List (List Level))
    (out out' : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))),
    -- 1  the k formers: the constant check, official's telescope loop, the
    --    sort, official's two agreements from member 1 on, then all k consed
    checkBlockInds (m := Ix.Kernel.CheckM md) (fueledOps μ F) env p₀ isRec
      = .ok (env₁, cvTas, p₁) ∧
    p = p₀.complete p₁ ∧
    -- 2  the constructors, per member, at the environment holding all k formers,
    --    each stored as declared
    checkBlockCtors (m := Ix.Kernel.CheckM md) (fueledOps μ F) env₁ env₁ p.toBlockShape
      (p.members.zip cvTas) = .ok (ctorsAs, sortsss) ∧
    -- 3  the walk's context; the classes the stream's recursor family eliminates
    --    (read off its raw recursor types, each checked as a major)
    blockNestCtx (m := Ix.Kernel.CheckM md) p.toBlockShape cvTas env₁.find?
      = .ok (ctx, holes) ∧
    checkBlockClasses (fueledOps μ F) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs
      = .ok (rd, Ms) ∧
    -- 4  the positivity function on the stored constructors (the root frame), and
    --    their member-abstracted types typed at the holes' context; its field
    --    kinds are the block's `is_rec`, its normal forms the model's fields
    --    with holes; then every outside class walked from its state
    checkBlockPositivity (m := Ix.Kernel.CheckM md) (fueledOps μ F) env₁ env₁.find? p
      cvTas ctorsAs = .ok (kinds, nfs, pos) ∧
    nestSeeds (fueledOps μ F) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st ∧
    -- 5  the formers carry the record at official's `is_rec`, the syntactic one
    isRec = blockRawRec p₀ ∧
    -- 6  every member's index binders' sorts
    checkBlockIdxSorts (m := Ix.Kernel.CheckM md) (fueledOps μ F) env₁ p.toBlockShape
      (p.members.zip cvTas) = .ok isorts ∧
    -- 7  the recursor stage: the GENERATED recursors, one per record of the
    --    stream's family, on the classes and the walk's table (the block's
    --    container bit), every generated rule firing
    checkBlockRec (m := Ix.Kernel.CheckM md) (fueledOps μ F)
      (consBlockCtors p.nP ctorsAs env₁) p (blockNestedBit p.toBlockShape kinds)
      ctx.params st.ctorNfs.toList rd Ms block cvTas = .ok out ∧
    -- 8  the stored recursors checked against the generated ones: the family the
    --    install conses
    checkStoredRecs (m := Ix.Kernel.CheckM md) (consBlockCtors p.nP ctorsAs env₁).find?
      p.toBlockShape rd block out = .ok out' ∧
    -- 9  every rule of that family, at the type it is consed with, fires
    (∀ (j : Nat) (t : (ConstantVal md) × (TargetMajor md) × List (Expr md)), out'[j]? = some t →
      ∀ rl ∈ tgtStoredRules (consBlockCtors p.nP ctorsAs env₁).find?
          (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) t.1
          (p.toBlockShape.majorIdxAt j) (p.toBlockShape.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) ∧
    -- 10 the install spine: the checked recursors with their rules at their majors,
    --    then the tables
    checkBlockTables (m := Ix.Kernel.CheckM md) p.toBlockShape
      (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
      (consBlockRecsT (consBlockCtors p.nP ctorsAs env₁).find?
        (·.constsResolve (consBlockCtors p.nP ctorsAs env₁)) p.toBlockShape 0 out'
        (consBlockCtors p.nP ctorsAs env₁)) = .ok env₂

/-- **The uniform install's run**: the pass at official's `is_rec` and
the install after it, at every setting of the Lean-faithfulness gates
(`BlockGate`: each gate only returns or throws). -/
theorem declBlockRun_of {μ : CheckMode} {F : Nat} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    {gate : Ix.Kernel.BlockGate md (Ix.Kernel.CheckM md)}
    (h : checkBlockGated (m := Ix.Kernel.CheckM md) gate (fueledOps μ F) env block p₀
      = .ok env₂) :
    DeclBlockRun μ F env block p₀ env₂ := by
  rw [Ix.Kernel.checkBlockGated] at h
  by_cases hnd : (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup
  case neg =>
    rw [if_neg hnd] at h
    exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  rw [if_pos hnd] at h
  obtain ⟨_, -, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨_, -, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨q, hP, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨_, -, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨env', hT, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨_, -, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain rfl : env' = env₂ := by
    simpa [pure, Except.pure] using h
  obtain ⟨p₁, ctx, holes, pos, st, hInd, hCtors, hctx, hcls, hK, hst, hpar, htbl, hp⟩ :=
    Ix.Kernel.checkBlockPass_inv hP
  obtain ⟨isorts, rs, rs', hsorts, hRec, hSt, hFire, hTbl⟩ := Ix.Kernel.checkBlockTail_inv hT
  rw [hpar, htbl] at hRec
  refine ⟨hnd.1, hnd.2, blockRawRec p₀, q.env₁, q.cvTas, p₁, q.p, q.ctorsAs, q.sortsss, ctx,
    holes, q.rd, q.cls, q.kinds, q.nfs, pos, st, isorts, rs, rs', hInd, hp, ?_, ?_, ?_, ?_, hst,
    rfl, hsorts, hRec, hSt, hFire, hTbl⟩
  · rw [hp]; exact hCtors
  · rw [hp]; exact hctx
  · rw [hp]; exact hcls
  · rw [hp]; exact hK

/-- **The executed installer's run** (`checkBlock`, at `leanGate`). -/
theorem declBlockRun_of_checkBlock {μ : CheckMode} {F : Nat} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    {recs? : Option (Ix.Kernel.BlockRecords md)}
    (h : checkBlock (m := Ix.Kernel.CheckM md) recs? (fueledOps μ F) env block p₀ = .ok env₂) :
    DeclBlockRun μ F env block p₀ env₂ :=
  declBlockRun_of h

end Ix.Kernel.Semantics
