module

public import IxCK.Kernel.Verify.BlockRel.Inst
public import IxCK.Kernel.Verify.Fueled
public import IxCK.Kernel.Checker.Silent

public section

/-!
# The three single-relation instances of the installer kit (`BlockRel/Nat`)

Instances of `MonadRelX` (`BlockRel/Kit.lean`) through which the stage lemmas of
`BlockRel/{Inst,Pos,Rec}.lean` become the host bridges' equations:

* `fuelRelX F`: a monotone fueled family against its run at fuel `F`
  (`p.val F = c`).  Instantiated at `fueledOpsM`/`fueledOps` it gives
  `checkBlock_datF` and `checkShapeless_datF` (`Verify/BridgeDecl.lean`, where
  `fueledOpsM` lives).
* `silentRelX`: the error-payload erasure (`toSilent c = s`).  Instantiated at
  `fueledOps`/`fueledOpsSilent` it gives `toSilent_checkBlock` and
  `toSilent_checkShapeless` (`Verify/Silent.lean`, where the operation
  equations live).
* `refineRelX`: refinement of silent runs (`x = ok a → y = ok a`), for a level
  comparison that decides a sub-relation of the plain one
  (`Binding/Witness.lean`).

The operation relations each needs are stated next to the operation records
they mention; this file depends on neither.
-/

namespace Ix.Kernel

/-! ## Fueled families at a fuel -/

/-- A monotone fueled family related to its run at fuel `F`. -/
@[expose] def fuelRelX (F : Nat) : MonadRelX (md := md) (FueledM md) (CheckM md) where
  R p c := p.val F = c
  pure_rel _ := rfl
  bind_rel {α β x₁ x₂ f₁ f₂} hx hf := by
    have hx : x₁.val F = x₂ := hx
    show (x₁.val F >>= fun a => (f₁ a).val F) = x₂ >>= f₂
    rw [hx]
    congr 1
    funext a
    exact hf a
  throw_rel _ := rfl
  map_rel {α β} f {x₁ x₂} hx := by
    have hx : x₁.val F = x₂ := hx
    show (x₁.val F >>= fun a => pure (f a)) = f <$> x₂
    rw [hx]
    cases x₂ <;> rfl
  seqRight_rel {α β x₁ x₂ y₁ y₂} hx hy := by
    have hx : x₁.val F = x₂ := hx
    have hy : y₁.val F = y₂ := hy
    show (x₁.val F >>= fun _ => y₁.val F) = x₂ *> y₂
    rw [hx, hy]
    cases x₂ <;> rfl
  throw_bind_rel _ _ _ := rfl

theorem fuelRelX_R {α : Type} {F : Nat} {p : FueledM md α} {c : CheckM md α} :
    (fuelRelX F).R p c ↔ p.val F = c := Iff.rfl

/-! ## Error-payload erasure -/

/-- A plain run related to its error-erased twin. -/
@[expose] def silentRelX : MonadRelX (md := md) (CheckM md) (SilentM md) where
  R c s := toSilent c = s
  pure_rel _ := rfl
  bind_rel {α β x₁ x₂ f₁ f₂} hx hf := by
    have hx : toSilent x₁ = x₂ := hx
    subst hx
    cases x₁ with
    | error _ => rfl
    | ok a => exact hf a
  throw_rel _ := rfl
  map_rel {α β} f {x₁ x₂} hx := by
    have hx : toSilent x₁ = x₂ := hx
    subst hx
    cases x₁ <;> rfl
  seqRight_rel {α β x₁ x₂ y₁ y₂} hx hy := by
    have hx : toSilent x₁ = x₂ := hx
    have hy : toSilent y₁ = y₂ := hy
    subst hx hy
    cases x₁ <;> rfl
  throw_bind_rel _ _ _ := rfl

theorem silentRelX_R {α : Type} {c : CheckM md α} {s : SilentM md α} :
    (silentRelX (md := md)).R c s ↔ toSilent c = s := Iff.rfl

/-! ## Refinement of silent runs -/

/-- Success on the left is success with the same value on the right. -/
@[expose] def refineRelX : MonadRelX (md := md) (SilentM md) (SilentM md) where
  R x y := ∀ a, x = .ok a → y = .ok a
  pure_rel _ := fun _ h => h
  bind_rel {α β x₁ x₂ f₁ f₂} hx hf := by
    intro b h
    cases hx1 : x₁ with
    | error _ => rw [hx1] at h; exact nomatch h
    | ok a =>
      rw [hx1] at h
      rw [hx a hx1]
      exact hf a b h
  throw_rel _ := fun _ h => nomatch h
  map_rel {α β} f {x₁ x₂} hx := by
    intro b h
    cases hx1 : x₁ with
    | error _ => rw [hx1] at h; exact nomatch h
    | ok a =>
      rw [hx1] at h
      rw [hx a hx1]
      exact h
  seqRight_rel {α β x₁ x₂ y₁ y₂} hx hy := by
    intro b h
    cases hx1 : x₁ with
    | error _ => rw [hx1] at h; exact nomatch h
    | ok a =>
      rw [hx1] at h
      rw [hx a hx1]
      exact hy b h
  throw_bind_rel _ _ _ := fun _ h => nomatch h

theorem refineRelX_R {α : Type} {x y : SilentM md α} :
    (refineRelX (md := md)).R x y ↔ ∀ a, x = .ok a → y = .ok a := Iff.rfl

/-- The refinement relation's operation hypothesis for two records that agree
everywhere except the level comparison, the left one refining the right. -/
theorem refineRelX_opsAt {o₁ o₂ : (CheckerOps md) (SilentM md)}
    (hann : ∀ env, o₁.annotate env = o₂.annotate env)
    (hinf : ∀ env, o₁.inferType env = o₂.inferType env)
    (hdeq : ∀ env, o₁.isDefEq env = o₂.isDefEq env)
    (hsort : ∀ env, o₁.ensureSort env = o₂.ensureSort env)
    (hwhnf : ∀ env, o₁.whnf env = o₂.whnf env)
    (hleq : ∀ u v b, o₁.leqLevel u v = .ok b → o₂.leqLevel u v = .ok b) (env : Env md) :
    OpsRelAt refineRelX env o₁ o₂ where
  annotate d e := fun a h => by rw [← hann]; exact h
  inferType d e := fun a h => by rw [← hinf]; exact h
  isDefEq d x y := fun a h => by rw [← hdeq]; exact h
  ensureSort d e := fun a h => by rw [← hsort]; exact h
  whnf d e := fun a h => by rw [← hwhnf]; exact h
  leqLevel u v := hleq u v

/-- `checkBlock` refines along a refinement of the operations. -/
theorem checkBlock_refine {o₁ o₂ : (CheckerOps md) (SilentM md)}
    (h : ∀ env, OpsRelAt refineRelX env o₁ o₂) {env env' : Env md}
    {block : List (ConstantInfo md)} {p : BlockParts md}
    (hok : checkBlock o₁ env block p = .ok env') : checkBlock o₂ env block p = .ok env' :=
  checkBlock_rel h env block p env' hok

end Ix.Kernel
