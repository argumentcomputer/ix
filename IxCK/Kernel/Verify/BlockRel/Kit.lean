module

public import IxCK.Kernel.Verify.PairM
public import IxCK.Kernel.Inductives.BlockTail

public section

/-!
# Relational kit for the uniform inductive installer (`BlockRel/Kit`)

The uniform installer (`IxCK/Kernel/Inductives/BlockTail.lean` and the stages
it calls) is monad-polymorphic over a `CheckerOps` record.  Every bridge the
host lane needs about it relates two instantiations of the SAME function at
two operation records:

* the fueled family at a fuel versus the fueled operations (`datF`);
* the error-payload erasure `toSilent` versus the silent operations;
* a refinement of the level comparison versus the plain operations;
* the cached driver's operations at one environment versus the fueled family
  (`SimC`, at that environment).

All four are logical relations closed under `pure`, `bind` and `throw`
(`MonadRel`, `IxCK/Kernel/Verify/PairM.lean`).  `MonadRelX` adds `map` and
`seqRight`.  A stage is proved ONCE against an abstract `MonadRelX` and an
operation relation at the one environment the stage checks in (`OpsRelAt`);
each bridge is an instantiation.

Convention for the stage lemmas (`<f>_rel`): same arguments on both sides,
the operation records `o₁`/`o₂` related at the environment the stage passes
to them, conclusion `X.R (f o₁ …) (f o₂ …)`.
-/

namespace Ix.Kernel

variable {M₁ M₂ : Type → Type} [Monad M₁] [Monad M₂]
  [MonadExcept (CheckError md) M₁] [MonadExcept (CheckError md) M₂]

/-- A logical relation closed under the monadic operations the installer's
bodies use, `map` and `seqRight` included. -/
structure MonadRelX (M₁ M₂ : Type → Type) [Monad M₁] [Monad M₂]
    [MonadExcept (CheckError md) M₁] [MonadExcept (CheckError md) M₂]
    extends MonadRel (md := md) M₁ M₂ where
  map_rel : ∀ {α β : Type} (f : α → β) {x₁ : M₁ α} {x₂ : M₂ α},
    R x₁ x₂ → R (f <$> x₁) (f <$> x₂)
  seqRight_rel : ∀ {α β : Type} {x₁ : M₁ α} {x₂ : M₂ α} {y₁ : M₁ β} {y₂ : M₂ β},
    R x₁ x₂ → R y₁ y₂ → R (x₁ *> y₁) (x₂ *> y₂)
  /-- A thrown error followed by anything: both sides throw (the dead continuation of a
  guard is never walked). -/
  throw_bind_rel : ∀ {α β : Type} (e : CheckError md) (f₁ : α → M₁ β) (f₂ : α → M₂ β),
    R ((throw e : M₁ α) >>= f₁) ((throw e : M₂ α) >>= f₂)

/-- Over two lawful monads whose `throw` absorbs a continuation, a `MonadRel` is a
`MonadRelX`. -/
def MonadRelX.ofLawful [LawfulMonad M₁] [LawfulMonad M₂] (rel : MonadRel (md := md) M₁ M₂)
    (hthrow₁ : ∀ {α β : Type} (e : CheckError md) (f : α → M₁ β), (throw e : M₁ α) >>= f = throw e)
    (hthrow₂ : ∀ {α β : Type} (e : CheckError md) (f : α → M₂ β), (throw e : M₂ α) >>= f = throw e) :
    MonadRelX (md := md) M₁ M₂ where
  toMonadRel := rel
  map_rel := by
    intro α β f x₁ x₂ h
    rw [map_eq_pure_bind, map_eq_pure_bind]
    exact rel.bind_rel h fun a => rel.pure_rel (f a)
  seqRight_rel := by
    intro α β x₁ x₂ y₁ y₂ hx hy
    rw [seqRight_eq_bind, seqRight_eq_bind]
    exact rel.bind_rel hx fun _ => hy
  throw_bind_rel e f₁ f₂ := by
    rw [hthrow₁, hthrow₂]
    exact rel.throw_rel e

/-- Two operation records related at one environment: every entry point
called at `env`, and the level comparison. -/
structure OpsRelAt (X : MonadRelX (md := md) M₁ M₂) (env : Env md)
    (o₁ : (CheckerOps md) M₁) (o₂ : (CheckerOps md) M₂) : Prop where
  annotate : ∀ d e, X.R (o₁.annotate env d e) (o₂.annotate env d e)
  inferType : ∀ d e, X.R (o₁.inferType env d e) (o₂.inferType env d e)
  isDefEq : ∀ d a b, X.R (o₁.isDefEq env d a b) (o₂.isDefEq env d a b)
  ensureSort : ∀ d e, X.R (o₁.ensureSort env d e) (o₂.ensureSort env d e)
  whnf : ∀ d e, X.R (o₁.whnf env d e) (o₂.whnf env d e)
  leqLevel : ∀ u v, X.R (o₁.leqLevel u v) (o₂.leqLevel u v)

/-- Two recursor-stage operation records (`ShadowOps`) related at every
index, for the single-relation bridges (`datF`, `toSilent`, refinement). -/
structure ShadowRel (X : MonadRelX (md := md) M₁ M₂) (so₁ : ShadowOps md M₁)
    (so₂ : ShadowOps md M₂) : Prop where
  opsAt : ∀ fe : FEnv md, OpsRelAt X fe.env (so₁.opsAt fe) (so₂.opsAt fe)
  opsRuleR : ∀ fe : FEnv md, OpsRelAt X fe.env (so₁.opsRuleR fe) (so₂.opsRuleR fe)
  flush : X.R so₁.flush so₂.flush
  walkers : so₁.walkers = so₂.walkers

namespace MonadRelX

variable (X : MonadRelX (md := md) M₁ M₂)

theorem pure' {α : Type} (a : α) : X.R (pure a : M₁ α) (pure a : M₂ α) := X.pure_rel a

theorem throw' {α : Type} (e : CheckError md) : X.R (throw e : M₁ α) (throw e : M₂ α) :=
  X.throw_rel e

theorem bind' {α β : Type} {x₁ : M₁ α} {x₂ : M₂ α} {f₁ : α → M₁ β} {f₂ : α → M₂ β}
    (hx : X.R x₁ x₂) (hf : ∀ a, X.R (f₁ a) (f₂ a)) : X.R (x₁ >>= f₁) (x₂ >>= f₂) :=
  X.bind_rel hx hf

theorem ite' {α : Type} {c : Prop} [Decidable c] {x₁ y₁ : M₁ α} {x₂ y₂ : M₂ α}
    (hx : c → X.R x₁ x₂) (hy : ¬ c → X.R y₁ y₂) :
    X.R (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact hx hc
  · rw [if_neg hc, if_neg hc]; exact hy hc

theorem unwrapOr' {α : Type} (o : Option α) (err : CheckError md) :
    X.R (unwrapOr o err : M₁ α) (unwrapOr o err : M₂ α) := by
  cases o
  · exact X.throw_rel err
  · exact X.pure_rel _

theorem liftFueled' {α : Type} (what : String) (o : Option α) :
    X.R (liftFueled what o : M₁ α) (liftFueled what o : M₂ α) := by
  cases o
  · exact X.throw_rel _
  · exact X.pure_rel _

/-- `unless c do x`, as the do-notation elaborates it. -/
theorem unless' {c : Prop} [Decidable c] {x₁ : M₁ PUnit} {x₂ : M₂ PUnit} (hx : X.R x₁ x₂) :
    X.R (if c then (pure PUnit.unit : M₁ PUnit) else x₁) (if c then pure PUnit.unit else x₂) :=
  X.ite' (fun _ => X.pure_rel _) (fun _ => hx)

theorem mapM' {α β : Type} {f₁ : α → M₁ β} {f₂ : α → M₂ β} (hf : ∀ a, X.R (f₁ a) (f₂ a)) :
    ∀ l : List α, X.R (l.mapM f₁) (l.mapM f₂)
  := by
  intro l
  unfold List.mapM
  suffices h : ∀ (l : List α) (acc : List β),
      X.R (List.mapM.loop f₁ l acc) (List.mapM.loop f₂ l acc) from h l []
  intro l
  induction l with
  | nil => intro acc; simp only [List.mapM.loop]; exact X.pure_rel _
  | cons a l ih =>
    intro acc
    simp only [List.mapM.loop]
    exact X.bind_rel (hf a) fun b => ih _

theorem foldlM' {α β : Type} {f₁ : β → α → M₁ β} {f₂ : β → α → M₂ β}
    (hf : ∀ b a, X.R (f₁ b a) (f₂ b a)) :
    ∀ (l : List α) (b : β), X.R (l.foldlM f₁ b) (l.foldlM f₂ b)
  | [], b => X.pure_rel b
  | a :: l, b => by
    simp only [List.foldlM_cons]
    exact X.bind_rel (hf b a) fun b' => foldlM' hf l b'

theorem filterMapM' {α β : Type} {f₁ : α → M₁ (Option β)} {f₂ : α → M₂ (Option β)}
    (hf : ∀ a, X.R (f₁ a) (f₂ a)) :
    ∀ l : List α, X.R (l.filterMapM f₁) (l.filterMapM f₂) := by
  intro l
  unfold List.filterMapM
  suffices h : ∀ (l : List α) (acc : List β),
      X.R (List.filterMapM.loop f₁ l acc) (List.filterMapM.loop f₂ l acc) from h l []
  intro l
  induction l with
  | nil => intro acc; simp only [List.filterMapM.loop]; exact X.pure_rel _
  | cons a l ih =>
    intro acc
    simp only [List.filterMapM.loop]
    refine X.bind_rel (hf a) fun o => ?_
    cases o
    · exact ih acc
    · exact ih _

theorem forIn' {α β : Type} {f₁ : α → β → M₁ (ForInStep β)} {f₂ : α → β → M₂ (ForInStep β)}
    (hf : ∀ a b, X.R (f₁ a b) (f₂ a b)) :
    ∀ (l : List α) (b : β), X.R (forIn l b f₁) (forIn l b f₂)
  | [], b => by simp only [List.forIn_nil]; exact X.pure_rel _
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine X.bind_rel (hf a b) fun r => ?_
    cases r with
    | done b' => exact X.pure_rel _
    | yield b' => exact forIn' hf l b'

end MonadRelX

/-- The same record on both sides of a reflexive relation. -/
theorem OpsRelAt.mono {X : MonadRelX (md := md) M₁ M₂} {env : Env md}
    {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}
    (h : ∀ env', OpsRelAt X env' o₁ o₂) : OpsRelAt X env o₁ o₂ := h env

/-- `ShadowOps.ofOps` of two records related everywhere. -/
theorem ShadowRel.ofOps {X : MonadRelX (md := md) M₁ M₂}
    {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂} (h : ∀ env, OpsRelAt X env o₁ o₂) :
    ShadowRel X (ShadowOps.ofOps o₁) (ShadowOps.ofOps o₂) where
  opsAt fe := h fe.env
  opsRuleR fe := h fe.env
  flush := X.pure_rel ()
  walkers := rfl

/-- One step of a relational walk over a do-block: close `pure`/`throw`/`unwrapOr`/`liftFueled`
and operation calls (from an `OpsRelAt` hypothesis in context), split a `bind`, an `if`, a
`map`, a `seqRight` or a `match`, or zeta-reduce the join points the do-notation introduces.
Walk a whole stage with `repeat' (first | rel_step | apply <stage>_rel h | …)`. -/
macro "rel_step" : tactic => `(tactic| first
  | with_reducible exact MonadRelX.throw_bind_rel _ _ _ _
  | with_reducible exact MonadRelX.pure' _ _
  | with_reducible exact MonadRelX.throw' _ _
  | with_reducible exact MonadRelX.unwrapOr' _ _ _
  | with_reducible exact MonadRelX.liftFueled' _ _ _
  | (with_reducible apply OpsRelAt.annotate; assumption)
  | (with_reducible apply OpsRelAt.inferType; assumption)
  | (with_reducible apply OpsRelAt.isDefEq; assumption)
  | (with_reducible apply OpsRelAt.ensureSort; assumption)
  | (with_reducible apply OpsRelAt.whnf; assumption)
  | (with_reducible apply OpsRelAt.leqLevel; assumption)
  | with_reducible (refine MonadRelX.bind' _ ?_ (fun _ => ?_))
  | with_reducible (refine MonadRelX.ite' _ (fun _ => ?_) (fun _ => ?_))
  | with_reducible (refine MonadRelX.map_rel _ _ ?_)
  | with_reducible (refine MonadRelX.seqRight_rel _ ?_ ?_)
  | split)

/-- `rel_step`, falling back to beta/zeta reduction (`dsimp only`) when the goal
hides its next construct behind a join-point redex. -/
macro "rel_step_b" : tactic => `(tactic| first | rel_step | dsimp only)

end Ix.Kernel
