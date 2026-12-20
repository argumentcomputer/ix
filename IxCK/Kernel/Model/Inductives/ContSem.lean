module

public import IxCK.Kernel.Model.Inductives.ContWalk
import IxCK.Kernel.Verify.Inductives.NestContInv
import IxCK.Kernel.Model.Inductives.ContFrame
import IxCK.Kernel.Model.Inductives.ContLeaf
import IxCK.Kernel.Model.Inductives.ContN2
import IxCK.Kernel.SetTheory.Derive.Univ
import IxCK.Kernel.SetTheory.Derive.Graphs
import IxCK.Kernel.Verify.Cached.Erase
import IxCK.Kernel.Verify.Inductives.NestScope
import IxCK.Kernel.Model.Rules.IotaSoundKit

public import IxCK.Kernel.Model.Annot.EnvModelM

public section

/-!
# The container case's coverage

Coverage (`ContCover`): every stored inductive the positivity walk
may meet as a container is a member of a recorded block whose
constructors are the ones `nestContainer` lists.  The container case
itself is proved by induction on the positivity derivation
(`PosDerivMono.lean`); this file keeps its coverage
premise and the pieces the accessibility twin (`ContAcc.lean`) shares.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Model.Rules
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal IndCaps CheckM NestCtx NestKey NestHole NestState
  NestFieldKind CheckError instPisWith NestCtorNf)

universe w

variable {V : Type w} [SetTheory V] {env : (Env md)} {φ : LevelParam → Nat}

/-! ## Coverage (a named premise) -/

/-- A recorded block, as the container case reads it: its member names
distinct and recorded as their formers' `all`, and each member's
constructor list (`nestContainer`) its recorded constructors, in order,
at one parameter count. -/
structure ContBlockOk (env : (Env md)) (ctx : (NestCtx md)) (D : LfpDatum md V) : Prop where
  nodup : D.names.Nodup
  all : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
    caps.all = D.names
  ctors : ∀ c, c < D.k → ∃ nP' L, Ix.Kernel.nestContainer ctx (D.member c) = some (nP', L) ∧
    L.length = D.nctors c ∧ ∀ j (hj : j < L.length),
      env.find? (D.ctorName c j) = some (.ctorInfo L[j].1 nP' L[j].2)
  /-- a member WITHOUT constructors: the
  parameter count `nestContainer` reads for it (its former's recorded
  `IndCaps.nparams`) is the block's, and its former's level parameters
  are distinct and the block's — what the first constructor's record
  says of a member with constructors (`LfpCtorReads`, the frame's
  `Name.nodup` check) -/
  noCtors : ∀ c, c < D.k → ∀ nP', Ix.Kernel.nestContainer ctx (D.member c) = some (nP', []) →
    ∃ cv caps, env.find? (D.member c) = some (.indInfo cv caps) ∧ cv.levelParams.Nodup ∧
      (∀ ψ, (D.params ψ).length = nP') ∧
      ∀ mm, mm < D.k → ∃ cvm capsm, env.find? (D.member mm) = some (.indInfo cvm capsm) ∧
        cvm.levelParams = cv.levelParams

/-- **Coverage**: the walk's context reads the
environment, every stored inductive but `Quot` that is not a member of
the block being checked is a member of a recorded block, and every
recorded block is read as `ContBlockOk` says. -/
structure ContCover {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) (ctx : (NestCtx md)) : Prop where
  find : ∀ n, ctx.find? n = env.find? n
  cover : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → cv.HasInstSort →
    ctx.names.contains n = false → n ≠ Ix.Kernel.quotName →
    ∃ D ∈ mp.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = n
  block : ∀ D ∈ mp.lfpBlocks, ContBlockOk env ctx D

/-! ## Pieces -/

/-- The key frame seen through empty frames on top. -/
theorem keyFrame_lift (dsa : List AnnotTerm) (h : Nat) (vs : List V) (ρ : Nat → V) :
    keyFrame (dsa.map (AnnotTerm.liftN vs.length · 0)) (h + vs.length) (consList vs ρ)
      = keyFrame dsa h ρ := by
  unfold keyFrame
  rw [List.map_map]
  congr 1
  · exact List.map_congr_left fun a _ => interp_liftN_consList vs ρ a
  · funext j
    rw [show j + (h + vs.length) = (j + h) + vs.length by omega, consList_apply_add]

/-- A recorded block's names and members, from its record. -/
theorem lfp_namesLen {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env) {D : LfpDatum md V}
    (hD : D ∈ mp.lfpBlocks) : D.names.length = D.k :=
  (mp.lfp_ok D hD).2.2.2.1

/-- The arguments' leaves are the application's. -/
theorem leaves_mkAppN_arg {l : Nat × (Expr md)} :
    ∀ {xs : List (Expr md)} {f x : (Expr md)}, x ∈ xs → l ∈ x.fvarLeaves → l ∈ (Expr.mkAppN f xs).fvarLeaves
  | [], _, _, hx, _ => nomatch hx
  | y :: ys, f, x, hx, hl => by
    simp only [Expr.mkAppN]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact leaves_mkAppN_head (by simp [Expr.fvarLeaves, hl])
    · exact leaves_mkAppN_arg hx hl
where
  leaves_mkAppN_head : ∀ {xs : List (Expr md)} {f : (Expr md)}, l ∈ f.fvarLeaves →
      l ∈ (Expr.mkAppN f xs).fvarLeaves
    | [], _, h => h
    | y :: ys, f, h => by
      simp only [Expr.mkAppN]
      exact leaves_mkAppN_head (by simp [Expr.fvarLeaves, h])

theorem nestContainer_find {ctx : (NestCtx md)} {C : Key md} {q : Nat × List ((ConstantVal md) × Nat)}
    (h : Ix.Kernel.nestContainer ctx C = some q) :
    ∃ cv caps, ctx.find? C = some (.indInfo cv caps) := by
  unfold Ix.Kernel.nestContainer at h
  split at h
  · rename_i cv caps hf; exact ⟨cv, caps, hf⟩
  · exact nomatch h

end Ix.Kernel.Model
