module

public import IxCK.Kernel.Verify.BlockRel.Pos
public import IxCK.Kernel.Verify.BlockRel.Rec
public import IxCK.Kernel.Checker

public section

/-!
# Relational lemmas: the uniform installer (`BlockRel/Inst`)

Stage lemmas (`<f>_rel`, convention of `BlockRel/Kit.lean`) for every monadic
definition of `Inductives/{BlockInstall,BlockInstallF,BlockTail}.lean`, the
shared helpers they call (`checkConstantVal`, the telescope and field-sort
stages, the domain checks, the projection tables) and the shapeless decline
(`checkShapeless`, `Checker.lean`).

A stage that hands its operations one environment takes `OpsRelAt` at that
environment.  The whole-block entry points (`checkBlockPass`, `checkBlockTail`,
`checkBlock` and their index mirrors) check in environments they build
themselves, so they take the operation relation at every environment; the
recursor-stage mirror `checkBlockTailS` takes a `ShadowRel`.
-/

namespace Ix.Kernel

variable {M₁ M₂ : Type → Type} [Monad M₁] [Monad M₂]
  [MonadExcept (CheckError md) M₁] [MonadExcept (CheckError md) M₂]
variable {X : MonadRelX (md := md) M₁ M₂}
variable {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}

/-! ## Shared helpers -/

theorem checkConstantVal_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (cv : ConstantVal md) :
    X.R (checkConstantVal o₁ env cv) (checkConstantVal o₂ env cv) := by
  unfold checkConstantVal
  repeat' rel_step

theorem whnfTelescope_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) :
    ∀ (i n : Nat) (e : Expr md), X.R (whnfTelescope o₁ env i n e) (whnfTelescope o₂ env i n e)
  | i, 0, e => by
    unfold whnfTelescope
    repeat' rel_step
  | i, n + 1, e => by
    unfold whnfTelescope
    repeat' (first | rel_step | apply whnfTelescope_rel h)

theorem checkSumTele_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    X.R (checkSumTele o₁ env cv n cvTa₀) (checkSumTele o₂ env cv n cvTa₀) := by
  unfold checkSumTele
  repeat' (first | rel_step | apply whnfTelescope_rel h | apply checkConstantVal_rel h)

theorem checkSumTeleF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (cv : ConstantVal md)
    (n : Nat) (cvTa₀ : ConstantVal md) :
    X.R (checkSumTeleF o₁ fe cv n cvTa₀) (checkSumTeleF o₂ fe cv n cvTa₀) := by
  unfold checkSumTeleF
  repeat' (first | rel_step | apply whnfTelescope_rel h | apply checkConstantValF_rel h)

theorem checkStructDomsAt_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ j, X.R (checkStructDomsAt o₁ env off fvs doms j) (checkStructDomsAt o₂ env off fvs doms j)
  | 0 => by unfold checkStructDomsAt; exact X.pure' _
  | j + 1 => by
    unfold checkStructDomsAt
    repeat' (first | rel_step | apply checkStructDomsAt_rel h)

theorem checkStructDomsAtF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ j, X.R (checkStructDomsAtF o₁ fe off fvs doms j) (checkStructDomsAtF o₂ fe off fvs doms j)
  | 0 => by unfold checkStructDomsAtF; exact X.pure' _
  | j + 1 => by
    unfold checkStructDomsAtF
    repeat' (first | rel_step | apply checkStructDomsAtF_rel h)

theorem checkStructFieldSortsI_rel {env : Env md} (h : OpsRelAt X env o₁ o₂)
    (isProp large : Bool) (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j, X.R (checkStructFieldSortsI o₁ env isProp large s nP fvs idxArgs j)
      (checkStructFieldSortsI o₂ env isProp large s nP fvs idxArgs j)
  | 0 => by unfold checkStructFieldSortsI; exact X.pure' _
  | j + 1 => by
    unfold checkStructFieldSortsI
    repeat' (first | rel_step_b | apply checkStructFieldSortsI_rel h)

theorem checkStructFieldSortsIF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂)
    (isProp large : Bool) (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j, X.R (checkStructFieldSortsIF o₁ fe isProp large s nP fvs idxArgs j)
      (checkStructFieldSortsIF o₂ fe isProp large s nP fvs idxArgs j)
  | 0 => by unfold checkStructFieldSortsIF; exact X.pure' _
  | j + 1 => by
    unfold checkStructFieldSortsIF
    repeat' (first | rel_step_b | apply checkStructFieldSortsIF_rel h)

theorem checkStructProjTable_rel (T C : Key md) (lps : List LevelParam) (nP nF : Nat)
    (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md) (env : Env md) :
    X.R (checkStructProjTable T C lps nP nF resSort guards off cvCa env : M₁ (Env md))
      (checkStructProjTable T C lps nP nF resSort guards off cvCa env : M₂ (Env md)) := by
  unfold checkStructProjTable
  repeat' rel_step_b

theorem checkStructProjTableF_rel (w : StructWalkers md) (T C : Key md) (lps : List LevelParam)
    (nP nF : Nat) (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md)
    (fe : FEnv md) :
    X.R (checkStructProjTableF w T C lps nP nF resSort guards off cvCa fe : M₁ (FEnv md))
      (checkStructProjTableF w T C lps nP nF resSort guards off cvCa fe : M₂ (FEnv md)) := by
  unfold checkStructProjTableF
  repeat' rel_step_b

/-! ## Stage 1: the formers -/

theorem checkBlockTele_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (nP : Nat)
    (ms : MemberShape md) :
    X.R (checkBlockTele o₁ env nP ms) (checkBlockTele o₂ env nP ms) := by
  unfold checkBlockTele
  repeat' (first | rel_step | apply checkSumTele_rel h | apply checkConstantVal_rel h)

theorem checkBlockTeles_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (nP : Nat) :
    ∀ l : List (MemberShape md), X.R (checkBlockTeles o₁ env nP l) (checkBlockTeles o₂ env nP l)
  | [] => by unfold checkBlockTeles; exact X.pure' _
  | ms :: rest => by
    unfold checkBlockTeles
    repeat' (first | rel_step_b | apply checkBlockTele_rel h | apply checkBlockTeles_rel h nP rest)

theorem checkBlockDomsAt_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ j, X.R (checkBlockDomsAt o₁ env off fvs doms j) (checkBlockDomsAt o₂ env off fvs doms j)
  | 0 => by unfold checkBlockDomsAt; exact X.pure' _
  | j + 1 => by
    unfold checkBlockDomsAt
    repeat' (first | rel_step | apply checkBlockDomsAt_rel h)

theorem checkBlockAgree_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ l : List (ConstantVal md × Level),
      X.R (checkBlockAgree o₁ env nP cvTa0 s0 l) (checkBlockAgree o₂ env nP cvTa0 s0 l)
  | [] => by unfold checkBlockAgree; exact X.pure' _
  | (cvTa, s) :: rest => by
    unfold checkBlockAgree
    repeat' (first
      | rel_step_b | apply checkBlockDomsAt_rel h
      | apply checkBlockAgree_rel h nP cvTa0 s0 rest)

theorem checkBlockInds_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockParts md)
    (isRec : Bool) :
    X.R (checkBlockInds o₁ env p isRec) (checkBlockInds o₂ env p isRec) := by
  unfold checkBlockInds
  repeat' (first
    | rel_step_b | apply checkBlockTele_rel h | apply checkBlockTeles_rel h
    | apply checkBlockAgree_rel h)

/-! ## Stage 1b: the constructors -/

theorem checkBlockFieldSorts_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (isProp : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j, X.R (checkBlockFieldSorts o₁ env isProp s nP fvs idxArgs j)
      (checkBlockFieldSorts o₂ env isProp s nP fvs idxArgs j)
  | 0 => by unfold checkBlockFieldSorts; exact X.pure' _
  | j + 1 => by
    unfold checkBlockFieldSorts
    repeat' (first | rel_step_b | apply checkBlockFieldSorts_rel h)

/-- The constructor stage hands its operations `env₁` only (`env₀` is read by a
pure guard). -/
theorem checkBlockCtor_rel {env₁ : Env md} (h : OpsRelAt X env₁ o₁ o₂) (env₀ : Env md)
    (p : BlockShape md) (ms : MemberShape md) (cvTa cvC : ConstantVal md) (nF : Nat) :
    X.R (checkBlockCtor o₁ env₀ env₁ p ms cvTa cvC nF)
      (checkBlockCtor o₂ env₀ env₁ p ms cvTa cvC nF) := by
  unfold checkBlockCtor
  repeat' (first
    | rel_step_b | apply checkConstantVal_rel h | apply checkStructDomsAt_rel h
    | apply checkBlockFieldSorts_rel h)

theorem checkBlockMemberCtors_rel {env₁ : Env md} (h : OpsRelAt X env₁ o₁ o₂) (env₀ : Env md)
    (p : BlockShape md) (ms : MemberShape md) (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat),
      X.R (checkBlockMemberCtors o₁ env₀ env₁ p ms cvTa cs)
        (checkBlockMemberCtors o₂ env₀ env₁ p ms cvTa cs)
  | [] => by unfold checkBlockMemberCtors; exact X.pure' _
  | c :: cs => by
    unfold checkBlockMemberCtors
    repeat' (first
      | rel_step_b | apply checkBlockCtor_rel h
      | apply checkBlockMemberCtors_rel h env₀ p ms cvTa cs)

theorem checkBlockCtors_rel {env₁ : Env md} (h : OpsRelAt X env₁ o₁ o₂) (env₀ : Env md)
    (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      X.R (checkBlockCtors o₁ env₀ env₁ p l) (checkBlockCtors o₂ env₀ env₁ p l)
  | [] => by unfold checkBlockCtors; exact X.pure' _
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtors
    repeat' (first
      | rel_step_b | apply checkBlockMemberCtors_rel h
      | apply checkBlockCtors_rel h env₀ p rest)

/-! ## Positivity -/

theorem checkAbsCtorSorts_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md) :
    ∀ (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)),
      X.R (checkAbsCtorSorts o₁ env ctx cs os) (checkAbsCtorSorts o₂ env ctx cs os)
  | c :: cs, o :: os => by
    unfold checkAbsCtorSorts
    repeat' (first
      | rel_step_b | apply checkStructFieldSortsI_rel h
      | apply checkAbsCtorSorts_rel h ctx cs os)
  | [], _ => by unfold checkAbsCtorSorts; exact X.pure' _
  | _ :: _, [] => by unfold checkAbsCtorSorts; exact X.pure' _

theorem checkAbsCtorSortsAll_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md) :
    ∀ (css : List (List (ConstantVal md × Nat)))
      (oss : List (List (List NestFieldKind × Expr md))),
      X.R (checkAbsCtorSortsAll o₁ env ctx css oss) (checkAbsCtorSortsAll o₂ env ctx css oss)
  | cs :: css, os :: oss => by
    unfold checkAbsCtorSortsAll
    repeat' (first
      | rel_step_b | apply checkAbsCtorSorts_rel h
      | apply checkAbsCtorSortsAll_rel h ctx css oss)
  | [], _ => by unfold checkAbsCtorSortsAll; exact X.pure' _
  | _ :: _, [] => by unfold checkAbsCtorSortsAll; exact X.pure' _

theorem blockNestCtx_rel (p : BlockShape md) (cvTas : List (ConstantVal md))
    (find? : Key md → Option (ConstantInfo md)) :
    X.R (blockNestCtx p cvTas find? : M₁ (NestCtx md × List (Expr md)))
      (blockNestCtx p cvTas find? : M₂ (NestCtx md × List (Expr md))) := by
  unfold blockNestCtx
  repeat' rel_step_b

theorem checkBlockPositivity_rel {env₁ : Env md} (h : OpsRelAt X env₁ o₁ o₂)
    (find? : Key md → Option (ConstantInfo md)) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    X.R (checkBlockPositivity o₁ env₁ find? p cvTas ctorsAs)
      (checkBlockPositivity o₂ env₁ find? p cvTas ctorsAs) := by
  unfold checkBlockPositivity
  repeat' (first
    | rel_step_b | apply blockNestCtx_rel | apply nestUniform_rel
    | apply nestRoot_rel h | apply checkAbsCtorSortsAll_rel h)

/-! ## Stage 2: the tail helpers -/

theorem checkBlockIdxSorts_rel {env₁ : Env md} (h : OpsRelAt X env₁ o₁ o₂) (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      X.R (checkBlockIdxSorts o₁ env₁ p l) (checkBlockIdxSorts o₂ env₁ p l)
  | [] => by unfold checkBlockIdxSorts; exact X.pure' _
  | (ms, cvTa) :: rest => by
    unfold checkBlockIdxSorts
    repeat' (first
      | rel_step_b | apply checkStructFieldSortsI_rel h
      | apply checkBlockIdxSorts_rel h p rest)

/-! ## Index mirrors (`BlockInstallF`) -/

theorem checkBlockTeleF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (nP : Nat)
    (ms : MemberShape md) :
    X.R (checkBlockTeleF o₁ fe nP ms) (checkBlockTeleF o₂ fe nP ms) := by
  unfold checkBlockTeleF
  repeat' (first | rel_step | apply checkSumTeleF_rel h | apply checkConstantValF_rel h)

theorem checkBlockTelesF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (nP : Nat) :
    ∀ l : List (MemberShape md), X.R (checkBlockTelesF o₁ fe nP l) (checkBlockTelesF o₂ fe nP l)
  | [] => by unfold checkBlockTelesF; exact X.pure' _
  | ms :: rest => by
    unfold checkBlockTelesF
    repeat' (first
      | rel_step_b | apply checkBlockTeleF_rel h
      | apply checkBlockTelesF_rel h nP rest)

theorem checkBlockDomsAtF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ j, X.R (checkBlockDomsAtF o₁ fe off fvs doms j) (checkBlockDomsAtF o₂ fe off fvs doms j)
  | 0 => by unfold checkBlockDomsAtF; exact X.pure' _
  | j + 1 => by
    unfold checkBlockDomsAtF
    repeat' (first | rel_step | apply checkBlockDomsAtF_rel h)

theorem checkBlockAgreeF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ l : List (ConstantVal md × Level),
      X.R (checkBlockAgreeF o₁ fe nP cvTa0 s0 l) (checkBlockAgreeF o₂ fe nP cvTa0 s0 l)
  | [] => by unfold checkBlockAgreeF; exact X.pure' _
  | (cvTa, s) :: rest => by
    unfold checkBlockAgreeF
    repeat' (first
      | rel_step_b | apply checkBlockDomsAtF_rel h
      | apply checkBlockAgreeF_rel h nP cvTa0 s0 rest)

theorem checkBlockIndsF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (p : BlockParts md)
    (isRec : Bool) :
    X.R (checkBlockIndsF o₁ fe p isRec) (checkBlockIndsF o₂ fe p isRec) := by
  unfold checkBlockIndsF
  repeat' (first
    | rel_step_b | apply checkBlockTeleF_rel h | apply checkBlockTelesF_rel h
    | apply checkBlockAgreeF_rel h)

theorem checkBlockFieldSortsF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (isProp : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j, X.R (checkBlockFieldSortsF o₁ fe isProp s nP fvs idxArgs j)
      (checkBlockFieldSortsF o₂ fe isProp s nP fvs idxArgs j)
  | 0 => by unfold checkBlockFieldSortsF; exact X.pure' _
  | j + 1 => by
    unfold checkBlockFieldSortsF
    repeat' (first | rel_step_b | apply checkBlockFieldSortsF_rel h)

theorem checkBlockCtorF_rel {fe₁ : FEnv md} (h : OpsRelAt X fe₁.env o₁ o₂) (w : StructWalkers md)
    (fe₀ : FEnv md) (p : BlockShape md) (ms : MemberShape md) (cvTa cvC : ConstantVal md)
    (nF : Nat) :
    X.R (checkBlockCtorF o₁ w fe₀ fe₁ p ms cvTa cvC nF)
      (checkBlockCtorF o₂ w fe₀ fe₁ p ms cvTa cvC nF) := by
  unfold checkBlockCtorF
  repeat' (first
    | rel_step_b | apply checkConstantValF_rel h | apply checkStructDomsAtF_rel h
    | apply checkBlockFieldSortsF_rel h)

theorem checkBlockMemberCtorsF_rel {fe₁ : FEnv md} (h : OpsRelAt X fe₁.env o₁ o₂)
    (w : StructWalkers md) (fe₀ : FEnv md) (p : BlockShape md) (ms : MemberShape md)
    (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat),
      X.R (checkBlockMemberCtorsF o₁ w fe₀ fe₁ p ms cvTa cs)
        (checkBlockMemberCtorsF o₂ w fe₀ fe₁ p ms cvTa cs)
  | [] => by unfold checkBlockMemberCtorsF; exact X.pure' _
  | c :: cs => by
    unfold checkBlockMemberCtorsF
    repeat' (first
      | rel_step_b | apply checkBlockCtorF_rel h
      | apply checkBlockMemberCtorsF_rel h w fe₀ p ms cvTa cs)

theorem checkBlockCtorsF_rel {fe₁ : FEnv md} (h : OpsRelAt X fe₁.env o₁ o₂) (w : StructWalkers md)
    (fe₀ : FEnv md) (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      X.R (checkBlockCtorsF o₁ w fe₀ fe₁ p l) (checkBlockCtorsF o₂ w fe₀ fe₁ p l)
  | [] => by unfold checkBlockCtorsF; exact X.pure' _
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtorsF
    repeat' (first
      | rel_step_b | apply checkBlockMemberCtorsF_rel h
      | apply checkBlockCtorsF_rel h w fe₀ p rest)

theorem checkBlockIdxSortsF_rel {fe₁ : FEnv md} (h : OpsRelAt X fe₁.env o₁ o₂)
    (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      X.R (checkBlockIdxSortsF o₁ fe₁ p l) (checkBlockIdxSortsF o₂ fe₁ p l)
  | [] => by unfold checkBlockIdxSortsF; exact X.pure' _
  | (ms, cvTa) :: rest => by
    unfold checkBlockIdxSortsF
    repeat' (first
      | rel_step_b | apply checkStructFieldSortsIF_rel h
      | apply checkBlockIdxSortsF_rel h p rest)

theorem checkBlockTablesF_rel (w : StructWalkers md) (p : BlockShape md) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)))
      (fe : FEnv md),
      X.R (checkBlockTablesF w p l fe : M₁ (FEnv md)) (checkBlockTablesF w p l fe : M₂ (FEnv md))
  | [], fe => by unfold checkBlockTablesF; exact X.pure' _
  | (ms, ctorsA, sortss) :: rest, fe => by
    unfold checkBlockTablesF
    repeat' (first
      | rel_step_b | apply checkStructProjTableF_rel
      | apply checkBlockTablesF_rel w p rest)

/-! ## The pass and the tail (`BlockTail`) -/

theorem checkBlockPass_rel (h : ∀ env, OpsRelAt X env o₁ o₂) (env : Env md) (p₀ : BlockParts md)
    (isRec : Bool) :
    X.R (checkBlockPass o₁ env p₀ isRec) (checkBlockPass o₂ env p₀ isRec) := by
  unfold checkBlockPass
  repeat' (first
    | rel_step_b | apply checkBlockInds_rel (h _) | apply checkBlockCtors_rel (h _)
    | apply blockNestCtx_rel | apply checkBlockClasses_rel (h _) (h _)
    | apply checkBlockPositivity_rel (h _) | apply nestSeeds_rel (h _))

theorem checkBlockRec_rel (h : ∀ env, OpsRelAt X env o₁ o₂) (env : Env md) (p : BlockParts md)
    (nested singleCtorSub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    X.R (checkBlockRec o₁ env p nested singleCtorSub params tbl rd Ms auxList block cvTas)
      (checkBlockRec o₂ env p nested singleCtorSub params tbl rd Ms auxList block cvTas) := by
  unfold checkBlockRec
  exact genRecCheck_rel (ShadowRel.ofOps h) _ _ _ _ _ _ _ _ _ _ _

theorem checkBlockTables_rel (p : BlockShape md) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level)))
      (env : Env md),
      X.R (checkBlockTables p l env : M₁ (Env md)) (checkBlockTables p l env : M₂ (Env md))
  | [], env => by unfold checkBlockTables; exact X.pure' _
  | (ms, ctorsA, sortss) :: rest, env => by
    unfold checkBlockTables
    repeat' (first
      | rel_step_b | apply checkStructProjTable_rel
      | apply checkBlockTables_rel p rest)

theorem checkBlockTail_rel (h : ∀ env, OpsRelAt X env o₁ o₂) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) :
    X.R (checkBlockTail o₁ block q) (checkBlockTail o₂ block q) := by
  unfold checkBlockTail
  repeat' (first
    | rel_step_b | apply checkBlockIdxSorts_rel (h _) | apply checkBlockRec_rel h
    | apply streamRecsCheck_rel (h _) | apply checkBlockTables_rel)

/-- **The uniform installer, relationally**: two operation records related at
every environment give related runs of `checkBlock`. -/
theorem checkBlock_rel (h : ∀ env, OpsRelAt X env o₁ o₂) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    X.R (checkBlock o₁ env block p₀) (checkBlock o₂ env block p₀) := by
  unfold checkBlock
  repeat' (first | rel_step_b | apply checkBlockPass_rel h | apply checkBlockTail_rel h)

theorem checkBlockPassF_rel (h : ∀ env, OpsRelAt X env o₁ o₂) (w : StructWalkers md)
    (fe : FEnv md) (p₀ : BlockParts md) (isRec : Bool) :
    X.R (checkBlockPassF o₁ w fe p₀ isRec) (checkBlockPassF o₂ w fe p₀ isRec) := by
  unfold checkBlockPassF
  repeat' (first
    | rel_step_b | apply checkBlockIndsF_rel (h _)
    | apply checkBlockCtorsF_rel (h _) | apply blockNestCtx_rel
    | apply checkBlockClasses_rel (h _) (h _)
    | apply checkBlockPositivity_rel (h _) | apply nestSeeds_rel (h _))

/-- The recursor-stage mirror of the tail, over two `ShadowRel`-related records. -/
theorem checkBlockTailS_rel {so₁ : ShadowOps md M₁} {so₂ : ShadowOps md M₂}
    (hS : ShadowRel X so₁ so₂) (block : List (ConstantInfo md)) (q : BlockPass md (FEnv md)) :
    X.R (checkBlockTailS so₁ block q) (checkBlockTailS so₂ block q) := by
  unfold checkBlockTailS
  rw [hS.walkers]
  repeat' (first
    | rel_step_b | exact hS.flush | apply checkBlockIdxSortsF_rel (hS.opsAt _)
    | apply genRecCheck_rel hS | apply streamRecsCheck_rel (hS.opsRuleR _)
    | apply checkBlockTablesF_rel)

theorem checkBlockF_rel (h : ∀ env, OpsRelAt X env o₁ o₂) (fe : FEnv md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    X.R (checkBlockF o₁ fe block p₀) (checkBlockF o₂ fe block p₀) := by
  unfold checkBlockF
  repeat' (first
    | rel_step_b | apply checkBlockPassF_rel h
    | apply checkBlockTailS_rel (ShadowRel.ofOps h))

/-! ## The shapeless decline (`Checker.lean`) -/

theorem checkShapeless_rel {env : Env md} (h : OpsRelAt X env o₁ o₂)
    (block : List (ConstantInfo md)) :
    X.R (checkShapeless o₁ env block) (checkShapeless o₂ env block) := by
  unfold checkShapeless
  refine X.bind' (MonadRelX.foldlM' X (fun _ ci => ?_) _ _) (fun _ => X.throw' _)
  cases ci <;> repeat' (first | rel_step_b | apply checkConstantVal_rel h)

end Ix.Kernel
