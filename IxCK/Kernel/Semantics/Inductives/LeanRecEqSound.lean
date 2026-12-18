module

public import IxCK.Kernel.Inductives.LeanRecEq
public import IxCK.Kernel.Semantics.Inductives.WrapRel
public import IxCK.Kernel.Verify.Level
public import IxCK.Kernel.CoreDefs

@[expose] public section

/-!
# `leanRecEq` is sound

What `leanRecEq` (`IxCK/Kernel/Inductives/LeanRecEq.lean`) returns is built from the generated
recursor (`LeanBuilt`): the same node kinds, bound variables, keys and literals; stored levels
equivalent to the generated ones and defined at the recursor's level parameters; every binder's
datum the generated one; at a binder domain, the generated domain after zero or more wrapper
consumptions (`ConsumesTo`). A stored `let` the walk meets is compared by its ζ-reduct
(`leanPlainZ`), so what is built from it is built from the generated term too. Hence:

* `leanRecEq_sound`: the generated type and right-hand sides are `WrapRel`-related to the built
  ones;
* the built terms have no free variable and no `let` (`LeanBuilt.hasFvar_false`,
  `LeanBuilt.letFree_true`), and inherit from the generated ones their bound on loose bound
  variables, the resolution of their constants in any environment, and the definedness of their
  level parameters
  (`LeanBuilt.looseBVarsBounded_of`, `LeanBuilt.constsResolve_of`,
  `LeanBuilt.allLevelParamsDefined_of`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Key Expr Level LevelParam ConstantInfo Mode Literal Env)

/-! ## The walk's output, as a relation -/

/-- `t` reaches `a` by zero or more wrapper consumptions (`consumeWrapper`). -/
inductive ConsumesTo (find? : Key md → Option (ConstantInfo md)) : Expr md → Expr md → Prop
  | refl (t : Expr md) : ConsumesTo find? t t
  | step {t a b : Expr md} : consumeWrapper find? t = some a → ConsumesTo find? a b →
      ConsumesTo find? t b

/-- A stored level the walk accepts against the generated level `u`. -/
def LeanLevelOk (lps : List LevelParam) (u v : Level) : Prop :=
  Level.isEquiv u v = some true ∧ v.allParamsDefined lps = true

/-- **What the walk builds** from a generated term `g`: the same node kinds, bound variables,
keys and literals; levels equivalent and defined at `lps`; every binder's datum the generated
one; at a binder domain, the generated domain after zero or more wrapper consumptions. -/
inductive LeanBuilt (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam) :
    Expr md → Expr md → Prop
  | bvar (i : Nat) : LeanBuilt find? lps (.bvar i) (.bvar i)
  | sort {u v : Level} : LeanLevelOk lps u v → LeanBuilt find? lps (.sort u) (.sort v)
  | const {n : Key md} {us vs : List Level} :
      Forall₂ (LeanLevelOk lps) us vs → LeanBuilt find? lps (.const n us) (.const n vs)
  | lit (l : Literal) : LeanBuilt find? lps (.lit l) (.lit l)
  | app {f a f' a' : Expr md} :
      LeanBuilt find? lps f f' → LeanBuilt find? lps a a' →
      LeanBuilt find? lps (.app f a) (.app f' a')
  | lam {t a b t' b' : Expr md} {m m' : Ix.Kernel.BinderMeta} :
      m'.pw = m.pw → ConsumesTo find? t a → LeanBuilt find? lps a t' →
      LeanBuilt find? lps b b' → LeanBuilt find? lps (.lam t b m) (.lam t' b' m')
  | forallE {t a b t' b' : Expr md} {m m' : Ix.Kernel.BinderMeta} :
      m'.pw = m.pw → ConsumesTo find? t a → LeanBuilt find? lps a t' →
      LeanBuilt find? lps b b' → LeanBuilt find? lps (.forallE t b m) (.forallE t' b' m')
  | proj {s : Key md} {i : Nat} {e e' : Expr md} :
      LeanBuilt find? lps e e' → LeanBuilt find? lps (.proj s i e) (.proj s i e')

/-- A binder domain the walk builds: some consumption of the generated domain, then built. -/
def LeanBuiltDom (find? : Key md → Option (ConstantInfo md)) (lps : List LevelParam)
    (t t' : Expr md) : Prop :=
  ∃ a, ConsumesTo find? t a ∧ LeanBuilt find? lps a t'

/-! ## Combinators -/

theorem except_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, by simpa [Except.map] using h⟩

theorem leanBoth_ok {α β : Type} {x : Except LeanRecFail α} {y : Except LeanRecFail β}
    {p : α × β} (h : leanBoth x y = .ok p) : x = .ok p.1 ∧ y = .ok p.2 := by
  cases x with
  | ok a =>
    cases y with
    | ok b => cases h; exact ⟨rfl, rfl⟩
    | error e => cases e <;> exact nomatch h
  | error e =>
    cases e <;> cases y <;> (try rename_i e'; cases e') <;> exact nomatch h

/-- Both sides accepted, read off a mapped `leanBoth`. -/
theorem leanBoth_map_ok {α β γ : Type} {x : Except LeanRecFail α} {y : Except LeanRecFail β}
    {f : α × β → γ} {c : γ} (h : (leanBoth x y).map f = .ok c) :
    ∃ a b, x = .ok a ∧ y = .ok b ∧ f (a, b) = c := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := except_map_ok h
  obtain ⟨hx, hy⟩ := leanBoth_ok hab
  exact ⟨a, b, hx, hy, rfl⟩

theorem leanLevel_ok {lps : List LevelParam} {u v w : Level}
    (h : leanLevel lps u v = .ok w) : w = v ∧ LeanLevelOk lps u v := by
  unfold leanLevel at h
  split at h
  · rename_i heq
    split at h
    · rename_i hdef
      cases h
      exact ⟨rfl, heq, hdef⟩
    · exact nomatch h
  · exact nomatch h
  · exact nomatch h

theorem leanLevels_ok {lps : List LevelParam} :
    ∀ {us vs ws : List Level}, leanLevels lps us vs = .ok ws →
      ws = vs ∧ Forall₂ (LeanLevelOk lps) us vs
  | [], [], ws, h => by
    simp only [leanLevels] at h; cases h; exact ⟨rfl, .nil⟩
  | u :: us, v :: vs, ws, h => by
    simp only [leanLevels] at h
    obtain ⟨w, ws', h1, h2, rfl⟩ := leanBoth_map_ok h
    obtain ⟨rfl, hl⟩ := leanLevel_ok h1
    obtain ⟨rfl, hls⟩ := leanLevels_ok h2
    exact ⟨rfl, .cons hl hls⟩
  | [], _ :: _, _, h => by simp [leanLevels] at h
  | _ :: _, [], _, h => by simp [leanLevels] at h

/-! ## The walk builds `LeanBuilt` -/

theorem leanPlain_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam} :
    ∀ {g d x : Expr md}, leanPlain lps g d = .ok x → LeanBuilt find? lps g x := by
  intro g
  induction g with
  | bvar i =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    split at h
    · rename_i hij; cases h; rw [eq_of_beq hij]; exact .bvar _
    · exact nomatch h
  | fvar i t _ => intro d x h; cases d <;> exact nomatch h
  | sort u =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    obtain ⟨w, hw, rfl⟩ := except_map_ok h
    obtain ⟨rfl, hl⟩ := leanLevel_ok hw
    exact .sort hl
  | const n us =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    split at h
    · rename_i hn
      obtain ⟨ws, hws, rfl⟩ := except_map_ok h
      obtain ⟨rfl, hl⟩ := leanLevels_ok hws
      rw [eq_of_beq hn]
      exact .const hl
    · exact nomatch h
  | app f a ihf iha =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    obtain ⟨x1, x2, h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .app (ihf h1) (iha h2)
  | lam t b m iht ihb =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    obtain ⟨x1, x2, h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .lam rfl (.refl _) (iht h1) (ihb h2)
  | forallE t b m iht ihb =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    obtain ⟨x1, x2, h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .forallE rfl (.refl _) (iht h1) (ihb h2)
  | letE t v b l _ _ _ => intro d x h; cases d <;> exact nomatch h
  | lit l =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    split at h
    · rename_i hl; cases h; rw [eq_of_beq hl]; exact .lit _
    · exact nomatch h
  | proj s i e ih =>
    intro d x h
    cases d <;> (try simp only [leanPlain] at h) <;> (try (cases h; done))
    split at h
    · rename_i hsi
      simp only [Bool.and_eq_true, beq_iff_eq] at hsi
      obtain ⟨rfl, rfl⟩ := hsi
      obtain ⟨x', hx, rfl⟩ := except_map_ok h
      exact .proj (ih hx)
    · exact nomatch h

/-- At a stored `let`, `leanPlainZ` is the ζ-reduct's `leanPlain` or a difference. -/
theorem leanPlainZ_letE_eq {lps : List LevelParam} {z : Bool} {g t v b : Expr md}
    {m : Ix.Kernel.LetMeta} :
    leanPlainZ lps z g (.letE t v b m) =
      if z then leanPlain lps g (zetaLets (.letE t v b m)) else .error .differ := by
  cases g <;> rfl

theorem leanPlainZ_letE {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} {g t v b x : Expr md} {m : Ix.Kernel.LetMeta}
    (h : leanPlainZ lps z g (.letE t v b m) = .ok x) : LeanBuilt find? lps g x := by
  rw [leanPlainZ_letE_eq] at h
  split at h
  · exact leanPlain_built h
  · exact nomatch h

theorem leanPlainZ_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} : ∀ {g d x : Expr md}, leanPlainZ lps z g d = .ok x → LeanBuilt find? lps g x := by
  intro g
  induction g with
  | bvar i =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    split at h
    · rename_i hij; cases h; rw [eq_of_beq hij]; exact .bvar _
    · exact nomatch h
  | fvar i t _ =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals exact nomatch h
  | sort u =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    obtain ⟨w, hw, rfl⟩ := except_map_ok h
    obtain ⟨rfl, hl⟩ := leanLevel_ok hw
    exact .sort hl
  | const n us =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    split at h
    · rename_i hn
      obtain ⟨ws, hws, rfl⟩ := except_map_ok h
      obtain ⟨rfl, hl⟩ := leanLevels_ok hws
      rw [eq_of_beq hn]
      exact .const hl
    · exact nomatch h
  | app f a ihf iha =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    obtain ⟨x1, x2, h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .app (ihf h1) (iha h2)
  | lam t b m iht ihb =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    obtain ⟨x1, x2, h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .lam rfl (.refl _) (iht h1) (ihb h2)
  | forallE t b m iht ihb =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    obtain ⟨x1, x2, h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .forallE rfl (.refl _) (iht h1) (ihb h2)
  | letE t v b l _ _ _ =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals exact nomatch h
  | lit l =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    split at h
    · rename_i hl; cases h; rw [eq_of_beq hl]; exact .lit _
    · exact nomatch h
  | proj s i e ih =>
    intro d x h
    cases d
    case letE => exact leanPlainZ_letE h
    all_goals (try simp only [leanPlainZ] at h) <;> (try (cases h; done))
    split at h
    · rename_i hsi
      simp only [Bool.and_eq_true, beq_iff_eq] at hsi
      obtain ⟨rfl, rfl⟩ := hsi
      obtain ⟨x', hx, rfl⟩ := except_map_ok h
      exact .proj (ih hx)
    · exact nomatch h

theorem consumeLeanOnce_wrapper {find? : Key md → Option (ConstantInfo md)} {t a : Expr md}
    (h : consumeLeanOnce find? t = some a) : consumeWrapper find? t = some a := by
  unfold consumeLeanOnce at h
  unfold consumeWrapper
  split at h
  · next w us a' rest hf ha =>
    rw [hf, ha]
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [hc.2, if_true]
      exact h
    · exact nomatch h
  · exact nomatch h

theorem consumeLeanAllF_consumes {find? : Key md → Option (ConstantInfo md)} :
    ∀ {fuel : Nat} {t a : Expr md} {k : Nat}, consumeLeanAllF find? fuel t = some (a, k) →
      ConsumesTo find? t a
  | 0, t, a, k, h => by
    simp only [consumeLeanAllF] at h
    split at h
    · exact nomatch h
    · cases h; exact .refl _
  | fuel + 1, t, a, k, h => by
    simp only [consumeLeanAllF] at h
    split at h
    · split at h
      · rename_i a' ha'
        obtain ⟨⟨b, k'⟩, hb, hbk⟩ := Option.map_eq_some_iff.mp h
        cases hbk
        exact .step (consumeLeanOnce_wrapper ha') (consumeLeanAllF_consumes hb)
      · exact nomatch h
    · cases h; exact .refl _

theorem leanDomAddr_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} :
    ∀ {fuel k : Nat} {g d x : Expr md} {k' : Nat},
      leanDomAddr find? lps z fuel k g d = .ok (x, k') → LeanBuiltDom find? lps g x
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, k, g, d, x, k', h => by
    simp only [leanDomAddr] at h
    split at h
    · rename_i x' hx'
      cases h
      exact ⟨g, .refl _, leanPlainZ_built hx'⟩
    · split at h
      · split at h
        · rename_i a ha
          obtain ⟨b, hb, hbx⟩ := leanDomAddr_built h
          exact ⟨b, .step (consumeLeanOnce_wrapper ha) hb, hbx⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h

theorem leanDom_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} {g d x : Expr md} {k : Nat} (h : leanDom find? lps z g d = .ok (x, k)) :
    LeanBuiltDom find? lps g x := by
  unfold leanDom at h
  split at h
  · split at h
    · exact leanDomAddr_built h
    · split at h
      · rename_i a k₀ ha
        obtain ⟨x', hx', hxe⟩ := except_map_ok h
        cases hxe
        exact ⟨a, consumeLeanAllF_consumes ha, leanPlainZ_built hx'⟩
      · exact nomatch h
  · exact leanDomAddr_built h
  · exact leanDomAddr_built h

mutual

theorem leanBinders_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} :
    ∀ {fuel : Nat} {ps : List LeanPos} {e : LeanEnd} {g d x : Expr md} {c : List (List Nat)},
      leanBinders find? lps z fuel ps e g d = .ok (x, c) → LeanBuilt find? lps g x
  | 0, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, [], .plain, g, d, x, c, h => by
    simp only [leanBinders] at h
    obtain ⟨x', hx', hxe⟩ := except_map_ok h
    cases hxe
    exact leanPlainZ_built hx'
  | fuel + 1, [], .spine n, g, d, x, c, h => by
    simp only [leanBinders] at h
    exact leanSpine_built h
  | fuel + 1, p :: ps, e, g, d, x, c, h => by
    cases g <;> cases d <;> (try simp only [leanBinders] at h) <;> (try (cases h; done))
    · obtain ⟨⟨x1, c1⟩, ⟨x2, c2⟩, h1, h2, hxe⟩ := leanBoth_map_ok h
      cases hxe
      obtain ⟨a, ha, hax⟩ := leanAt_built h1
      exact .lam rfl ha hax (leanBinders_built h2)
    · obtain ⟨⟨x1, c1⟩, ⟨x2, c2⟩, h1, h2, hxe⟩ := leanBoth_map_ok h
      cases hxe
      obtain ⟨a, ha, hax⟩ := leanAt_built h1
      exact .forallE rfl ha hax (leanBinders_built h2)

theorem leanAt_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} :
    ∀ {fuel : Nat} {p : LeanPos} {t t' x : Expr md} {c : List Nat},
      leanAt find? lps z fuel p t t' = .ok (x, c) → LeanBuiltDom find? lps t x
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, .lean, t, t', x, c, h => by
    simp only [leanAt] at h
    obtain ⟨⟨x', k⟩, hx', hxe⟩ := except_map_ok h
    cases hxe
    exact leanDom_built hx'
  | fuel + 1, .plain, t, t', x, c, h => by
    simp only [leanAt] at h
    obtain ⟨x', hx', hxe⟩ := except_map_ok h
    cases hxe
    exact ⟨t, .refl _, leanPlainZ_built hx'⟩
  | fuel + 1, .motive, t, t', x, c, h => by
    simp only [leanAt] at h
    obtain ⟨⟨x', cs⟩, hx', hxe⟩ := except_map_ok h
    cases hxe
    exact ⟨t, .refl _, leanBinders_built hx'⟩
  | fuel + 1, .minor n, t, t', x, c, h => by
    simp only [leanAt] at h
    obtain ⟨⟨x', cs⟩, hx', hxe⟩ := except_map_ok h
    cases hxe
    exact ⟨t, .refl _, leanBinders_built hx'⟩
  | fuel + 1, .ih, t, t', x, c, h => by
    simp only [leanAt] at h
    obtain ⟨⟨x', cs⟩, hx', hxe⟩ := except_map_ok h
    cases hxe
    exact ⟨t, .refl _, leanBinders_built hx'⟩

theorem leanSpine_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {z : Bool} :
    ∀ {fuel n : Nat} {g d x : Expr md} {c : List (List Nat)},
      leanSpine find? lps z fuel n g d = .ok (x, c) → LeanBuilt find? lps g x
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, 0, g, d, x, c, h => by
    simp only [leanSpine] at h
    obtain ⟨x', hx', hxe⟩ := except_map_ok h
    cases hxe
    exact leanPlainZ_built hx'
  | fuel + 1, n + 1, g, d, x, c, h => by
    cases g <;> cases d <;> (try simp only [leanSpine] at h) <;> (try (cases h; done))
    obtain ⟨⟨x1, c1⟩, ⟨x2, c2⟩, h1, h2, hxe⟩ := leanBoth_map_ok h
    cases hxe
    exact .app (leanSpine_built h1) (leanBinders_built h2)

end

theorem leanRule_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {sh : LeanRecShape} {ct : List (List Nat)} {r : Nat × Nat} {g d x : Expr md}
    (h : leanRule find? lps sh ct r g d = .ok x) : LeanBuilt find? lps g x := by
  obtain ⟨s, nF⟩ := r
  unfold leanRule at h
  dsimp only at h
  split at h
  · split at h
    · rename_i x' cr hb
      split at h
      · cases h; exact leanBinders_built hb
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem leanRules_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {sh : LeanRecShape} {ct : List (List Nat)} :
    ∀ {rs : List (Nat × Nat)} {gs ds xs : List (Expr md)},
      leanRules find? lps sh ct rs gs ds = .ok xs → Forall₂ (LeanBuilt find? lps) gs xs
  | [], [], [], xs, h => by simp only [leanRules] at h; cases h; exact .nil
  | r :: rs, g :: gs, d :: ds, xs, h => by
    simp only [leanRules] at h
    obtain ⟨x, xs', h1, h2, rfl⟩ := leanBoth_map_ok h
    exact .cons (leanRule_built h1) (leanRules_built h2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => nomatch h

/-- **What `leanRecEq` returns is built from the generated recursor.** -/
theorem leanRecEq_built {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {sh : LeanRecShape} {gTy dTy ty : Expr md} {gRhss dRhss rhss : List (Expr md)}
    (h : leanRecEq find? lps sh gTy gRhss dTy dRhss = .ok (ty, rhss)) :
    LeanBuilt find? lps gTy ty ∧ Forall₂ (LeanBuilt find? lps) gRhss rhss := by
  unfold leanRecEq at h
  split at h
  · rename_i ty' ct hb
    obtain ⟨rhss', hr, hre⟩ := except_map_ok h
    cases hre
    exact ⟨leanBinders_built hb, leanRules_built hr⟩
  · exact nomatch h

/-! ## Soundness: `WrapRel` -/

theorem ConsumesTo.wrapDom {find? : Key md → Option (ConstantInfo md)} {t a t' : Expr md}
    (hc : ConsumesTo find? t a) (h : WrapRel find? a t') : WrapDom find? t t' := by
  induction hc with
  | refl => exact .keep h
  | step hs _ ih => exact .consume hs (ih h)

theorem forall₂_evalEq {lps : List LevelParam} :
    ∀ {us vs : List Level}, Forall₂ (LeanLevelOk lps) us vs →
      Forall₂ (fun u v => ∀ φ : LevelParam → Nat, u.eval φ = v.eval φ) us vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (Level.isEquiv_sound h.1) (forall₂_evalEq hs)

theorem LeanBuilt.wrapRel {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {g x : Expr md} (h : LeanBuilt find? lps g x) : WrapRel find? g x := by
  induction h with
  | bvar i => exact .bvar i
  | sort hl => exact .sort (Level.isEquiv_sound hl.1)
  | const hl => exact .const (forall₂_evalEq hl)
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lam hpw hc _ _ iht ihb => exact .lam hpw.symm (hc.wrapDom iht) ihb
  | forallE hpw hc _ _ iht ihb => exact .forallE hpw.symm (hc.wrapDom iht) ihb
  | proj _ ih => exact .proj ih

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → Forall₂ S xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (hRS _ _ h) (forall₂_imp hRS hs)

/-- **`leanRecEq` is sound**: the generated recursor's type and right-hand sides are
`WrapRel`-related to the built ones. -/
theorem leanRecEq_sound {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {sh : LeanRecShape} {gTy dTy ty : Expr md} {gRhss dRhss rhss : List (Expr md)}
    (h : leanRecEq find? lps sh gTy gRhss dTy dRhss = .ok (ty, rhss)) :
    WrapRel find? gTy ty ∧ Forall₂ (WrapRel find?) gRhss rhss :=
  let ⟨hty, hr⟩ := leanRecEq_built h
  ⟨hty.wrapRel, forall₂_imp (fun _ _ hb => LeanBuilt.wrapRel hb) hr⟩

/-! ## What the built terms inherit -/

/-- A property that holds of an application exactly when it holds of both sides holds of every
argument of a spine it holds of. -/
theorem getAppArgs_of_app {P : Expr md → Bool} (hP : ∀ f a, P (.app f a) = (P f && P a)) :
    ∀ {e a : Expr md}, a ∈ e.getAppArgs → P e = true → P a = true := by
  intro e
  induction e with
  | app f a' ihf _ =>
    intro a ha he
    rw [hP] at he
    simp only [Bool.and_eq_true] at he
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ihf ha he.1
    · exact he.2
  | _ => intro a ha; simp [Expr.getAppArgs] at ha

theorem consumeWrapper_mem {find? : Key md → Option (ConstantInfo md)} {t a : Expr md}
    (h : consumeWrapper find? t = some a) : a ∈ t.getAppArgs := by
  unfold consumeWrapper at h
  split at h
  · rename_i a' rest hargs
    split at h
    · cases h; rw [hargs]; exact List.mem_cons_self
    · exact nomatch h
  · exact nomatch h

theorem ConsumesTo.of_app {find? : Key md → Option (ConstantInfo md)} {P : Expr md → Bool}
    (hP : ∀ f a, P (.app f a) = (P f && P a)) {t a : Expr md} (hc : ConsumesTo find? t a)
    (ht : P t = true) : P a = true := by
  induction hc with
  | refl => exact ht
  | step hs _ ih => exact ih (getAppArgs_of_app hP (consumeWrapper_mem hs) ht)

/-- The built terms have no free variable. -/
theorem LeanBuilt.hasFvar_false {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {g x : Expr md} (h : LeanBuilt find? lps g x) : x.hasFvar = false := by
  induction h <;> first | rfl | simp_all [Expr.hasFvar]

/-- The built terms have no `let`. -/
theorem LeanBuilt.letFree_true {find? : Key md → Option (ConstantInfo md)} {lps : List LevelParam}
    {g x : Expr md} (h : LeanBuilt find? lps g x) : letFree x = true := by
  induction h with
  | app _ _ ihf iha => simp only [letFree, ihf, iha, Bool.and_self]
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    simp only [letFree, iht, ihb, Bool.and_self]
  | proj _ ih => simp only [letFree, ih]
  | _ => rfl

theorem LeanBuilt.looseBVarsBounded_of {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} {g x : Expr md} (h : LeanBuilt find? lps g x) :
    ∀ n, g.looseBVarsBounded n = true → x.looseBVarsBounded n = true := by
  induction h with
  | lam _ hc _ _ iht ihb | forallE _ hc _ _ iht ihb =>
    intro n hg
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hg ⊢
    exact ⟨iht n (hc.of_app (P := fun e => e.looseBVarsBounded n) (fun _ _ => rfl) hg.1),
      ihb _ hg.2⟩
  | _ => intro n hg; simp_all [Expr.looseBVarsBounded]

theorem LeanBuilt.constsResolve_of {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} {g x : Expr md} (h : LeanBuilt find? lps g x) :
    ∀ E : Env md, g.constsResolve E = true → x.constsResolve E = true := by
  induction h with
  | lam _ hc _ _ iht ihb | forallE _ hc _ _ iht ihb =>
    intro E hg
    simp only [Expr.constsResolve, Bool.and_eq_true] at hg ⊢
    exact ⟨iht E (hc.of_app (P := fun e => e.constsResolve E) (fun _ _ => rfl) hg.1),
      ihb _ hg.2⟩
  | _ => intro E hg; simp_all [Expr.constsResolve]

theorem forall₂_allParamsDefined {lps : List LevelParam} :
    ∀ {us vs : List Level}, Forall₂ (LeanLevelOk lps) us vs →
      vs.all (Level.allParamsDefined lps) = true
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h.2, forall₂_allParamsDefined hs⟩

/-- The built terms' levels are defined at `lps` wherever the generated binders' data are
(the built binders carry the generated data). -/
theorem LeanBuilt.allLevelParamsDefined_of {find? : Key md → Option (ConstantInfo md)}
    {lps : List LevelParam} {g x : Expr md} (h : LeanBuilt find? lps g x) :
    g.allLevelParamsDefined lps = true → x.allLevelParamsDefined lps = true := by
  induction h with
  | sort hl => intro _; exact hl.2
  | const hl => intro _; exact forall₂_allParamsDefined hl
  | lam hpw hc _ _ iht ihb | forallE hpw hc _ _ iht ihb =>
    intro hg
    simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at hg ⊢
    refine ⟨⟨iht (hc.of_app (P := fun e => e.allLevelParamsDefined lps) (fun _ _ => rfl)
      hg.1.1), ihb hg.1.2⟩, ?_⟩
    rw [hpw]; exact hg.2
  | _ => intro hg; simp_all [Ix.Kernel.Expr.allLevelParamsDefined]

end Ix.Kernel.Semantics
