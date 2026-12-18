module

public import IxCK.Kernel.Verify.BlockRel.Kit

public section

/-!
# Relational lemmas: nested positivity (`BlockRel/Pos`)

Stage lemmas (`<f>_rel`) for every monadic definition of
`IxCK/Kernel/Inductives/Positivity.lean`, against an abstract `MonadRelX`
(see `BlockRel/Kit.lean` for the convention).  The walkers parametrized by a
recursive continuation (`nestFields`, `nestCtors`, `nestFrame`, `nestContNew`,
`nestContKey`, `nestCont`) take a relational hypothesis on the two
continuations; `nestPos` instantiates it with itself at the smaller fuel.
-/

namespace Ix.Kernel

variable {M₁ M₂ : Type → Type} [Monad M₁] [Monad M₂]
  [MonadExcept (CheckError md) M₁] [MonadExcept (CheckError md) M₂]
variable {X : MonadRelX (md := md) M₁ M₂}

theorem nestUniform_rel (ctx : NestCtx md) (ctorss : List (List (ConstantVal md × Nat))) :
    X.R (nestUniform ctx ctorss : M₁ Unit) (nestUniform ctx ctorss : M₂ Unit) := by
  unfold nestUniform
  repeat' rel_step_b

theorem nestInstType_rel (ctx : NestCtx md) (hi : Nat) (key : NestKey md) :
    X.R (nestInstType ctx hi key : M₁ (Nat × Expr md)) (nestInstType ctx hi key) := by
  unfold nestInstType
  repeat' rel_step_b

theorem nestFields_rel
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₁ (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₂ (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog dep kb e st, X.R (rec₁ prog dep kb e st) (rec₂ prog dep kb e st))
    (prog : List (NestHole md)) (base : Nat) (err : CheckError md) :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md),
      X.R (nestFields rec₁ prog base err nF j cur st) (nestFields rec₂ prog base err nF j cur st)
  | 0, j, cur, st => by
    unfold nestFields
    exact X.pure' _
  | nF + 1, j, cur, st => by
    unfold nestFields
    repeat' (first | rel_step_b | apply hrec | apply nestFields_rel hrec)

theorem nestCtors_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md)
    {rec₁ : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₁ (NestFieldKind × Expr md × NestState md)}
    {rec₂ : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₂ (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ c prog dep kb e st, X.R (rec₁ c prog dep kb e st) (rec₂ c prog dep kb e st))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    ∀ (cs : List (ConstantVal md × Nat)) (st : NestState md),
      X.R (nestCtors ctx o₁ env rec₁ prog hi us ds names holes cs st)
        (nestCtors ctx o₂ env rec₂ prog hi us ds names holes cs st)
  | [], st => by
    unfold nestCtors
    exact X.pure' _
  | (cv, nF) :: cs, st => by
    unfold nestCtors
    repeat' (first
      | rel_step_b
      | apply nestFields_rel (hrec _)
      | apply nestCtors_rel h ctx hrec)

theorem nestGroupCtors_rel (ctx : NestCtx md) (nPc : Nat) :
    ∀ cs : List (Key md),
      X.R (nestGroupCtors ctx nPc cs : M₁ (List (ConstantVal md × Nat))) (nestGroupCtors ctx nPc cs)
  | [] => by
    unfold nestGroupCtors
    exact X.pure' _
  | c :: cs => by
    unfold nestGroupCtors
    repeat' (first | rel_step_b | apply nestGroupCtors_rel ctx nPc)

theorem nestGrowGroup_rel (ctx : NestCtx md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    ∀ (cs : List (Key md)) (grp : List (Key md × Expr md)),
      X.R (nestGrowGroup ctx hi us ds cs grp : M₁ (List (Key md × Expr md)))
        (nestGrowGroup ctx hi us ds cs grp)
  | [], grp => by
    unfold nestGrowGroup
    exact X.pure' _
  | c :: cs, grp => by
    unfold nestGrowGroup
    repeat' (first | rel_step_b | apply nestInstType_rel | apply nestGrowGroup_rel ctx hi us ds)

theorem nestFrame_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md)
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₁ (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₂ (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog dep kb e st, X.R (rec₁ prog dep kb e st) (rec₂ prog dep kb e st))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List (Key md × Expr md)) (st : NestState md) :
    X.R (nestFrame ctx o₁ env rec₁ prog hi us ds nPc grp st)
      (nestFrame ctx o₂ env rec₂ prog hi us ds nPc grp st) := by
  unfold nestFrame
  repeat' (first
    | rel_step_b
    | apply nestGroupCtors_rel
    | exact nestCtors_rel (rec₁ := fun _ => rec₁) (rec₂ := fun _ => rec₂) h ctx
        (fun _ => hrec) _ _ _ _ _ _ _ _)

theorem nestContNew_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md)
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₁ (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₂ (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog dep kb e st, X.R (rec₁ prog dep kb e st) (rec₂ prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    X.R (nestContNew ctx o₁ env rec₁ prog kb n us ds nPc cty st)
      (nestContNew ctx o₂ env rec₂ prog kb n us ds nPc cty st) := by
  unfold nestContNew
  repeat' (first | rel_step_b | apply nestGrowGroup_rel | apply nestFrame_rel h ctx hrec)

theorem nestContKey_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md)
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₁ (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₂ (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog dep kb e st, X.R (rec₁ prog dep kb e st) (rec₂ prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    X.R (nestContKey ctx o₁ env rec₁ prog kb n us ds nPc cty st)
      (nestContKey ctx o₂ env rec₂ prog kb n us ds nPc cty st) := by
  unfold nestContKey
  repeat' (first | rel_step_b | apply nestContNew_rel h ctx hrec)

theorem nestCont_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md)
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₁ (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      M₂ (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog dep kb e st, X.R (rec₁ prog dep kb e st) (rec₂ prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level)
    (args : List (Expr md)) (st : NestState md) :
    X.R (nestCont ctx o₁ env rec₁ prog kb n us args st)
      (nestCont ctx o₂ env rec₂ prog kb n us args st) := by
  unfold nestCont
  repeat' (first | rel_step_b | apply nestInstType_rel | apply nestContKey_rel h ctx hrec)

theorem nestPos_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md) :
    ∀ (fuel : Nat) (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md) (st : NestState md),
      X.R (nestPos o₁ env ctx fuel prog dep kb e st) (nestPos o₂ env ctx fuel prog dep kb e st)
  | 0, prog, dep, kb, e, st => by
    unfold nestPos
    exact X.throw' _
  | fuel + 1, prog, dep, kb, e, st => by
    unfold nestPos
    repeat' (first
      | rel_step_b
      | apply nestPos_rel h ctx fuel
      | apply nestCont_rel h ctx (nestPos_rel h ctx fuel))

theorem nestRoot_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md) (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (st : NestState md),
      X.R (nestRoot o₁ env ctx holes css st) (nestRoot o₂ env ctx holes css st)
  | [], st => by
    unfold nestRoot
    exact X.pure' _
  | cs :: css, st => by
    unfold nestRoot
    repeat' (first
      | rel_step_b
      | apply nestRoot_rel h ctx holes
      | exact nestCtors_rel h ctx (fun c => nestPos_rel h ctx (whnfWalkFuel c))
          _ _ _ _ _ _ _ _)

theorem nestSeeds_rel {env : Env md} {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md) :
    ∀ (ks : List (NestKey md × Nat)) (st : NestState md),
      X.R (nestSeeds o₁ env ctx ks st) (nestSeeds o₂ env ctx ks st)
  | [], st => by
    unfold nestSeeds
    exact X.pure' _
  | (key, nPc) :: ks, st => by
    unfold nestSeeds
    repeat' (first
      | rel_step_b
      | apply nestInstType_rel
      | apply nestSeeds_rel h ctx
      | apply nestContKey_rel h ctx (nestPos_rel h ctx _))

theorem nestedBlockPositivity_rel {env : Env md} {o₁ : (CheckerOps md) M₁}
    {o₂ : (CheckerOps md) M₂} (h : OpsRelAt X env o₁ o₂) (ctx : NestCtx md)
    (ctorss : List (List (ConstantVal md × Nat))) :
    X.R (nestedBlockPositivity o₁ env ctx ctorss) (nestedBlockPositivity o₂ env ctx ctorss) := by
  unfold nestedBlockPositivity
  repeat' (first | rel_step_b | apply nestUniform_rel | apply nestRoot_rel h ctx)

end Ix.Kernel
