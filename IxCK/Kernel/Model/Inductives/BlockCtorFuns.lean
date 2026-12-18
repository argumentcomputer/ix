module

public import IxCK.Kernel.Model.Inductives.BlockData
public section

/-!
# The constructors' data functions at a block member

Every constructor of ONE member, picked as a function of its position,
from its stage (`blockCtorDataJ`).  No field is classified.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal IndCaps
  BinderMeta)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode} {env : (Env md)}

/-- A block constructor's data, bundled for the choice. -/
structure BlockCtorPick (md : Ix.Kernel.Mode) where
  idxArgs : List (Expr md)
  ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)
  Es : (LevelParam → Nat) → List AnnotTerm
  srcs : List (Option Nat)
  fvsP : List (Expr md)
  xFvs : List (Expr md)
  xrest : (Expr md)

/-- **The constructors' data functions at one member of a block**:
every constructor's data, from its stage. -/
theorem blockCtorFunsJ {J : Judgements md} {m : EnvModel V env} (hJ : JudgeSound J m)
    (hI : JudgeInv J) (hS : ∀ ψ, SortClaimJ J m ψ) {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : (ConstantVal md)}
    {env₁ : (Env md)} {caps : IndCaps md} {bs : List ((Expr md) × BinderMeta)}
    {ctorsA : List ((ConstantVal md) × Nat)} {sT : Level}
    (hfT : env.find? T = some (.indInfo cvTa caps))
    (hlpsT : cvTa.levelParams = lps)
    (hsT : ∀ ψ : LevelParam → Nat, sT.eval ψ = resSort.eval ψ)
    (hstripT : cvTa.type.stripPis (nP + nIdx) = some (bs, .sort sT))
    (hrunOf : ∀ (j : Nat) (cA : (ConstantVal md) × Nat), ctorsA[j]? = some cA →
      ∃ (c : (ConstantVal md) × Nat) (sorts : List Level),
        SumCtorRunJ J env₁ env T lps nP nIdx resSort isProp large c.1 cA.2 cvTa cA.1 sorts) :
    ∃ (idxF : Nat → List (Expr md)) (dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm))
      (esF : Nat → (LevelParam → Nat) → List AnnotTerm) (srcsF : Nat → List (Option Nat))
      (fvsPF xFvsF : Nat → List (Expr md)) (xrestF : Nat → (Expr md)),
      ∀ (j : Nat) (cA : (ConstantVal md) × Nat), ctorsA[j]? = some cA →
        BlockCtorDataI m T lps cA.1 nP cA.2 nIdx resSort isProp large
          (idxF j) (dsF j) (esF j) (srcsF j) (fvsPF j) (xFvsF j) (xrestF j) := by
  have hex : ∀ j : Nat, ∃ q : BlockCtorPick md, ∀ cA : (ConstantVal md) × Nat, ctorsA[j]? = some cA →
      BlockCtorDataI m T lps cA.1 nP cA.2 nIdx resSort isProp large
        q.idxArgs q.ds q.Es q.srcs q.fvsP q.xFvs q.xrest := by
    intro j
    cases hj : ctorsA[j]? with
    | none => exact ⟨⟨[], fun _ => [], fun _ => [], [], [], [], .bvar 0⟩, fun _ h => nomatch h⟩
    | some cA =>
      obtain ⟨c, sorts, hCtor⟩ := hrunOf j cA hj
      obtain ⟨idxArgs, ds, Es, srcs, fvsP, xFvs, xrest, hD⟩ :=
        blockCtorDataJ hJ hI hS hCtor hfT hlpsT hsT hstripT
      refine ⟨⟨idxArgs, ds, Es, srcs, fvsP, xFvs, xrest⟩, fun cA' h => ?_⟩
      obtain rfl := Option.some.inj h
      exact hD
  let q : Nat → BlockCtorPick md := fun j => Classical.choose (hex j)
  exact ⟨fun j => (q j).idxArgs, fun j => (q j).ds, fun j => (q j).Es, fun j => (q j).srcs,
    fun j => (q j).fvsP, fun j => (q j).xFvs, fun j => (q j).xrest,
    fun j => Classical.choose_spec (hex j)⟩

end Ix.Kernel.Model
