module

public import IxCK.Kernel.Verify.Inductives.BlockFastRulesJ

set_option linter.unusedSimpArgs false

public section

/-!
# The positivity walk's transport to agreeing operations

Every operation the positivity walk calls (`Inductives/Positivity.lean`, `nestPos` and the
container frames, the root frame, the seeds, and the installer's fields' universes at the
holes, `checkAbsCtorSorts`) runs at the one environment it is handed. So at operations that
agree at that environment (`OpsAgreeAt`) the walk's run in `CheckM md`, its errors dropped, is
its run in `SilentM md`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

variable {md : Mode}

section Pos

variable {G : CheckerOps md (CheckM md)} {ops : CheckerOps md (SilentM md)} {env : Env md}

theorem toSilent_nestInstType (ctx : NestCtx md) (hi : Nat) (key : NestKey md) :
    toSilent (nestInstType (m := CheckM md) ctx hi key) = nestInstType (m := SilentM md) ctx hi key := by
  unfold nestInstType
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
    toSilent_liftFueled]

theorem toSilent_blockNestCtx (p : BlockShape md) (cvTas : List (ConstantVal md))
    (find? : Key md → Option (ConstantInfo md)) :
    toSilent (blockNestCtx (m := CheckM md) p cvTas find?) =
      blockNestCtx (m := SilentM md) p cvTas find? := by
  unfold blockNestCtx
  simp only [toSilent_bind, toSilent_pure, toSilent_unwrapOr]

theorem toSilent_nestUniform (ctx : NestCtx md) (ctorss : List (List (ConstantVal md × Nat))) :
    toSilent (nestUniform (m := CheckM md) ctx ctorss) = nestUniform (m := SilentM md) ctx ctorss := by
  unfold nestUniform
  split <;> rfl

theorem toSilent_nestFields
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ prog d kb e st, toSilent (rec₁ prog d kb e st) = rec₂ prog d kb e st)
    (prog : List (NestHole md)) (base : Nat) (err : CheckError md) :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md),
      toSilent (nestFields rec₁ prog base err nF j cur st) =
        nestFields rec₂ prog base err nF j cur st
  | 0, _, _, _ => rfl
  | nF + 1, j, cur, st => by
    unfold nestFields
    split
    · simp only [toSilent_bind, toSilent_pure, hrec, toSilent_nestFields hrec prog base err nF]
    · rfl

theorem toSilent_nestCtorsAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md)
    {rec₁ : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {rec₂ : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ c prog d kb e st, toSilent (rec₁ c prog d kb e st) = rec₂ c prog d kb e st)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    ∀ (cs : List (ConstantVal md × Nat)) (st : NestState md),
      toSilent (nestCtors ctx G env rec₁ prog hi us ds names holes cs st) =
        nestCtors ctx ops env rec₂ prog hi us ds names holes cs st
  | [], _ => rfl
  | (cv, nF) :: cs, st => by
    unfold nestCtors
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
      hA.inferType, hA.ensureSort, toSilent_nestFields (hrec _),
      toSilent_nestCtorsAt hA ctx hrec prog hi us ds names holes cs]

theorem toSilent_nestGroupCtors (ctx : NestCtx md) (nPc : Nat) :
    ∀ cs : List (Key md),
      toSilent (nestGroupCtors (m := CheckM md) ctx nPc cs) =
        nestGroupCtors (m := SilentM md) ctx nPc cs
  | [] => rfl
  | c :: cs => by
    unfold nestGroupCtors
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
      toSilent_nestGroupCtors ctx nPc cs]

theorem toSilent_nestGrowGroup (ctx : NestCtx md) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) :
    ∀ (cs : List (Key md)) (grp : List (Key md × Expr md)),
      toSilent (nestGrowGroup (m := CheckM md) ctx hi us ds cs grp) =
        nestGrowGroup (m := SilentM md) ctx hi us ds cs grp
  | [], _ => rfl
  | c :: cs, grp => by
    unfold nestGrowGroup
    simp only [toSilent_bind, toSilent_nestInstType]
    congr 1; funext r
    exact toSilent_nestGrowGroup ctx hi us ds cs _

section Rec

variable
    {rec₁ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}

theorem toSilent_nestFrameAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md)
    (hrec : ∀ prog d kb e st, toSilent (rec₁ prog d kb e st) = rec₂ prog d kb e st)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List (Key md × Expr md)) (st : NestState md) :
    toSilent (nestFrame ctx G env rec₁ prog hi us ds nPc grp st) =
      nestFrame ctx ops env rec₂ prog hi us ds nPc grp st := by
  unfold nestFrame
  simp only [toSilent_bind, toSilent_pure, hA.inferType, toSilent_nestGroupCtors,
    toSilent_nestCtorsAt hA ctx (fun _ => hrec)]

theorem toSilent_nestContNewAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md)
    (hrec : ∀ prog d kb e st, toSilent (rec₁ prog d kb e st) = rec₂ prog d kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    toSilent (nestContNew ctx G env rec₁ prog kb n us ds nPc cty st) =
      nestContNew ctx ops env rec₂ prog kb n us ds nPc cty st := by
  unfold nestContNew
  simp only [toSilent_bind, toSilent_pure, toSilent_nestGrowGroup,
    toSilent_nestFrameAt hA ctx hrec]

theorem toSilent_nestContKeyAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md)
    (hrec : ∀ prog d kb e st, toSilent (rec₁ prog d kb e st) = rec₂ prog d kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    toSilent (nestContKey ctx G env rec₁ prog kb n us ds nPc cty st) =
      nestContKey ctx ops env rec₂ prog kb n us ds nPc cty st := by
  unfold nestContKey
  simp only [toSilent_ite, toSilent_throw, toSilent_pure, toSilent_nestContNewAt hA ctx hrec]

theorem toSilent_nestContAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md)
    (hrec : ∀ prog d kb e st, toSilent (rec₁ prog d kb e st) = rec₂ prog d kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md))
    (st : NestState md) :
    toSilent (nestCont ctx G env rec₁ prog kb n us args st) =
      nestCont ctx ops env rec₂ prog kb n us args st := by
  unfold nestCont
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
    toSilent_nestInstType, toSilent_nestContKeyAt hA ctx hrec]

end Rec

theorem toSilent_nestPosAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md) :
    ∀ (fuel : Nat) (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md) (st : NestState md),
      toSilent (nestPos G env ctx fuel prog dep kb e st) = nestPos ops env ctx fuel prog dep kb e st
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, prog, dep, kb, e, st => by
    unfold nestPos
    simp only [toSilent_bind, hA.whnf]
    congr 1; funext w
    split
    · rfl
    · split
      · simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
          toSilent_nestPosAt hA ctx fuel]
      · split
        · split
          · simp only [toSilent_ite, toSilent_throw, toSilent_pure]
          · rfl
        · simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
            toSilent_nestContAt hA ctx (toSilent_nestPosAt hA ctx fuel)]
        · rfl

theorem toSilent_nestRootAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md)
    (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (st : NestState md),
      toSilent (nestRoot G env ctx holes css st) = nestRoot ops env ctx holes css st
  | [], _ => rfl
  | cs :: css, st => by
    unfold nestRoot
    simp only [toSilent_bind, toSilent_pure,
      toSilent_nestCtorsAt hA ctx (fun c => toSilent_nestPosAt hA ctx (whnfWalkFuel c)),
      toSilent_nestRootAt hA ctx holes css]

theorem toSilent_nestSeedsAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md) :
    ∀ (ks : List (NestKey md × Nat)) (st : NestState md),
      toSilent (nestSeeds G env ctx ks st) = nestSeeds ops env ctx ks st
  | [], _ => rfl
  | (key, nPc) :: ks, st => by
    unfold nestSeeds
    simp only [toSilent_bind, toSilent_nestInstType]
    congr 1; funext r
    simp only [toSilent_bind, toSilent_nestContKeyAt hA ctx (toSilent_nestPosAt hA ctx _)]
    congr 1; funext r'
    exact toSilent_nestSeedsAt hA ctx ks _

theorem toSilent_checkAbsCtorSortsAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md) :
    ∀ (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)),
      toSilent (checkAbsCtorSorts G env ctx cs os) = checkAbsCtorSorts ops env ctx cs os
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, o :: os => by
    unfold checkAbsCtorSorts
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
      toSilent_checkStructFieldSortsIAt hA, toSilent_checkAbsCtorSortsAt hA ctx cs os]

theorem toSilent_checkAbsCtorSortsAllAt (hA : OpsAgreeAt G ops env) (ctx : NestCtx md) :
    ∀ (css : List (List (ConstantVal md × Nat))) (oss : List (List (List NestFieldKind × Expr md))),
      toSilent (checkAbsCtorSortsAll G env ctx css oss) = checkAbsCtorSortsAll ops env ctx css oss
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | cs :: css, os :: oss => by
    unfold checkAbsCtorSortsAll
    simp only [toSilent_bind, toSilent_checkAbsCtorSortsAt hA,
      toSilent_checkAbsCtorSortsAllAt hA ctx css oss]

theorem toSilent_checkBlockPositivityAt (hA : OpsAgreeAt G ops env)
    (find? : Key md → Option (ConstantInfo md)) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    toSilent (checkBlockPositivity G env find? p cvTas ctorsAs) =
      checkBlockPositivity ops env find? p cvTas ctorsAs := by
  unfold checkBlockPositivity
  simp only [toSilent_bind, toSilent_pure, toSilent_blockNestCtx, toSilent_nestUniform,
    toSilent_nestRootAt hA, toSilent_checkAbsCtorSortsAllAt hA]

end Pos

end Ix.Kernel
