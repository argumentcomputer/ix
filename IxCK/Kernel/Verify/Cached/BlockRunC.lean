module

public import IxCK.Kernel.Verify.Cached.BlockSimC
public import IxCK.Kernel.Verify.BlockRel.Inst
import IxCK.Kernel.Verify.Cached.WalkersC
public import IxCK.Kernel.Verify.Cached.BridgeCS4
import IxCK.Kernel.Verify.Cached.BlockWFC
import IxCK.Kernel.Verify.Cached.BlockMirror
import IxCK.Kernel.Verify.BridgeWfImp
import IxCK.Kernel.Verify.Inductives.StructWF

public section

/-!
# The cached uniform installer is a pure fueled `checkBlock` run (`BlockRunC`)

`checkBlockS_run`: a successful run of the cached driver's uniform installer
(`checkBlockS`, `IxCK/Kernel/Cached/CheckerC.lean`) from a state carrying the
residue, at the index of a well-formed environment, returns the index of the
environment a pure fueled `checkBlock` run returns, which is well formed, and
leaves the residue.

The walk is a relational Hoare logic over the cached monad (`SimG`): a
precondition on the cached state, a postcondition on the returned value and the
final state, and a successful fueled family returning the same value.  Each
stage is closed by its kit lemma (`IxCK/Kernel/Verify/BlockRel`) at the cached
relation `simX` of the environment the stage checks in; the flushes re-establish
the cached invariant at the next environment, and the installer's runtime
well-formedness guards (`newConstsWFC`) give the well-formedness each next
environment's operations need.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

variable {mode : CheckMode}

/-! ## The relational Hoare logic -/

/-- From every state satisfying `P`, a successful cached run ends in a state and
value satisfying `Q`, and the fueled family returns the same value at some
fuel. -/
@[expose] def SimG {α : Type} (P : CState md → Prop) (Q : α → CState md → Prop)
    (c : (CheckCM md) α) (p : FueledM md α) : Prop :=
  ∀ s, P s → ∀ v s', c s = .ok (v, s') → Q v s' ∧ ∃ F, p.val F = .ok v

namespace SimG

variable {α β : Type} {P : CState md → Prop}

theorem pure {Q : α → CState md → Prop} {a : α} (h : ∀ s, P s → Q a s) :
    SimG P Q (Pure.pure a) (Pure.pure a) := by
  intro s hs v s' hr
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨h s hs, 0, rfl⟩

theorem throw {Q : α → CState md → Prop} {e : CheckError md} {p : FueledM md α} :
    SimG P Q (MonadExcept.throw e) p := by
  intro s hs v s' hr
  exact nomatch hr

theorem bindR {Q : α → CState md → Prop} {R : β → CState md → Prop}
    {c : (CheckCM md) α} {k : α → (CheckCM md) β} {p : FueledM md α} {q : α → FueledM md β}
    (hx : SimG P Q c p) (hf : ∀ a, (∃ F, p.val F = .ok a) → SimG (Q a) R (k a) (q a)) :
    SimG P R (c >>= k) (p >>= q) := by
  intro s hs v s' hr
  obtain ⟨a, s₁, hc, hk⟩ := bindC_ok hr
  obtain ⟨hQ, F₁, hp⟩ := hx s hs a s₁ hc
  obtain ⟨hR, F₂, hq⟩ := hf a ⟨F₁, hp⟩ s₁ hQ v s' hk
  refine ⟨hR, max F₁ F₂, ?_⟩
  rw [FueledM.atF_bind]
  simp only [Bind.bind]
  rw [p.property (Nat.le_max_left F₁ F₂) hp]
  exact (q a).property (Nat.le_max_right F₁ F₂) hq

theorem bind {Q : α → CState md → Prop} {R : β → CState md → Prop}
    {c : (CheckCM md) α} {k : α → (CheckCM md) β} {p : FueledM md α} {q : α → FueledM md β}
    (hx : SimG P Q c p) (hf : ∀ a, SimG (Q a) R (k a) (q a)) :
    SimG P R (c >>= k) (p >>= q) :=
  bindR hx (fun a _ => hf a)

/-- A cached-only step (a guard, a flush): the fueled side is unchanged. -/
theorem bindL {Q : α → CState md → Prop} {R : β → CState md → Prop}
    {c : (CheckCM md) α} {k : α → (CheckCM md) β} {p : FueledM md β}
    (hx : ∀ s, P s → ∀ v s', c s = .ok (v, s') → Q v s')
    (hf : ∀ a, SimG (Q a) R (k a) p) : SimG P R (c >>= k) p := by
  intro s hs v s' hr
  obtain ⟨a, s₁, hc, hk⟩ := bindC_ok hr
  exact hf a s₁ (hx s hs a s₁ hc) v s' hk

theorem mono {P' : CState md → Prop} {Q Q' : α → CState md → Prop}
    {c : (CheckCM md) α} {p : FueledM md α}
    (h : SimG P Q c p) (hP : ∀ s, P' s → P s) (hQ : ∀ v s, Q v s → Q' v s) :
    SimG P' Q' c p := by
  intro s hs v s' hr
  obtain ⟨hq, F, hF⟩ := h s (hP s hs) v s' hr
  exact ⟨hQ v s' hq, F, hF⟩

/-- A stage closed by the cached relation at one environment. -/
theorem ofSimX {env : Env md} {c : (CheckCM md) α} {p : FueledM md α}
    (h : (simX mode env).R c p) (hP : ∀ s, P s → CSOK mode env s) :
    SimG P (fun _ s => CSOK mode env s) c p := by
  intro s hs v s' hr
  exact simX_run h (hP s hs) hr

/-- A thrown error followed by anything never succeeds. -/
theorem throwBind {Q : β → CState md → Prop} {e : CheckError md} {k : α → (CheckCM md) β}
    {p : FueledM md β} : SimG P Q ((MonadExcept.throw e : (CheckCM md) α) >>= k) p := by
  intro s hs v s' hr
  exact absurd hr throwC_bind_ok

/-- The installer's cached-only guard, as the `do` elaboration of `unless … do throw …`
leaves it (the continuation in both branches). -/
theorem guardL {Q : α → CState md → Prop} {b : Bool} {e : CheckError md}
    {x : (CheckCM md) α} {k : PUnit → (CheckCM md) α} {p : FueledM md α}
    (h : b = true → SimG P Q x p) :
    SimG P Q (if b = true then x else (MonadExcept.throw e : (CheckCM md) PUnit) >>= k) p := by
  by_cases hb : b = true
  · rw [if_pos hb]; exact h hb
  · rw [if_neg hb]; exact throwBind

/-- A first step that never succeeds. -/
theorem bindFail {Q : β → CState md → Prop} {c : (CheckCM md) α} {k : α → (CheckCM md) β}
    {p : FueledM md β} (hc : ∀ s v s', c s ≠ .ok (v, s')) : SimG P Q (c >>= k) p := by
  intro s hs v s' hr
  obtain ⟨a, s₁, hc', -⟩ := bindC_ok hr
  exact absurd hc' (hc s a s₁)

/-- A state-independent fact in the precondition. -/
theorem withFact {Q : α → CState md → Prop} {φ : Prop} {P' : CState md → Prop}
    {c : (CheckCM md) α} {p : FueledM md α}
    (hP : ∀ s, P s → φ ∧ P' s) (h : φ → SimG P' Q c p) : SimG P Q c p := by
  intro s hs v s' hr
  obtain ⟨hφ, hs'⟩ := hP s hs
  exact h hφ s hs' v s' hr

/-- A cached continuation returning the first step's value: the fueled side is
the first step alone. -/
theorem bindPureR {Q : α → CState md → Prop} {R : α → CState md → Prop}
    {c : (CheckCM md) α} {k : α → (CheckCM md) α} {p : FueledM md α}
    (hx : SimG P Q c p) (hf : ∀ a, (∃ F, p.val F = .ok a) → SimG (Q a) R (k a) (Pure.pure a)) :
    SimG P R (c >>= k) p := by
  intro s hs v s' hr
  obtain ⟨a, s₁, hc, hk⟩ := bindC_ok hr
  obtain ⟨hQ, F₁, hp⟩ := hx s hs a s₁ hc
  obtain ⟨hR, F₂, hq⟩ := hf a ⟨F₁, hp⟩ s₁ hQ v s' hk
  obtain rfl : a = v := by
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hq
    exact hq
  exact ⟨hR, F₁, hp⟩

/-- A cached-only case split. -/
theorem iteL {Q : α → CState md → Prop} {c : Prop} [Decidable c]
    {x y : (CheckCM md) α} {p : FueledM md α}
    (h₁ : c → SimG P Q x p) (h₂ : ¬ c → SimG P Q y p) : SimG P Q (if c then x else y) p := by
  by_cases hc : c
  · rw [if_pos hc]; exact h₁ hc
  · rw [if_neg hc]; exact h₂ hc

/-- A guard on both sides. -/
theorem iteB {Q : α → CState md → Prop} {c : Prop} [Decidable c]
    {x₁ y₁ : (CheckCM md) α} {x₂ y₂ : FueledM md α}
    (h₁ : c → SimG P Q x₁ x₂) (h₂ : ¬ c → SimG P Q y₁ y₂) :
    SimG P Q (if c then x₁ else y₁) (if c then x₂ else y₂) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact h₁ hc
  · rw [if_neg hc, if_neg hc]; exact h₂ hc

/-- A flush: from the residue, the invariant at every environment. -/
theorem flushL {Q : α → CState md → Prop} {k : Unit → (CheckCM md) α} {p : FueledM md α}
    (hP : ∀ s, P s → CSOKF s)
    (h : SimG (fun s => ∀ e : Env md, CSOK mode e s) Q (k ()) p) :
    SimG P Q (flushC >>= k) p := by
  refine bindL (Q := fun _ s => ∀ e : Env md, CSOK mode e s) ?_ (fun _ => h)
  intro s hs v s' hr
  rw [flushC_run] at hr
  injection hr with hr
  obtain rfl : s.flushed = s' := congrArg Prod.snd hr
  intro e
  exact flushC_csok (hP s hs)

/-- A flush against the fueled side's `pure ()` (the `ShadowOps.ofOps` flush). -/
theorem flushB {Q : α → CState md → Prop} {k : Unit → (CheckCM md) α} {q : Unit → FueledM md α}
    (hP : ∀ s, P s → CSOKF s)
    (h : SimG (fun s => ∀ e : Env md, CSOK mode e s) Q (k ()) (q ())) :
    SimG P Q (flushC >>= k) (Pure.pure () >>= q) := by
  refine bind (Q := fun _ s => ∀ e : Env md, CSOK mode e s) ?_ (fun _ => h)
  intro s hs v s' hr
  rw [flushC_run] at hr
  injection hr with hr
  obtain rfl : s.flushed = s' := congrArg Prod.snd hr
  exact ⟨fun e => flushC_csok (hP s hs), 0, rfl⟩

end SimG

/-! ## The fueled family at a fuel, as a kit relation -/

/-- The fueled family at a fuel is the plain run at that fuel. -/
def datFX (F : Nat) : MonadRelX (md := md) (FueledM md) (CheckM md) where
  R x y := x.val F = y
  pure_rel := by intro α a; rfl
  bind_rel := by
    intro α β x₁ x₂ f₁ f₂ hx hf
    show (x₁.val F >>= fun a => (f₁ a).val F) = x₂ >>= f₂
    rw [hx]
    exact congrArg (x₂ >>= ·) (funext hf)
  throw_rel := by intro α e; rfl
  map_rel := by
    intro α β f x₁ x₂ hx
    show (x₁.val F >>= fun a => Pure.pure (f a)) = f <$> x₂
    rw [hx]
    cases x₂ <;> rfl
  seqRight_rel := by
    intro α β x₁ x₂ y₁ y₂ hx hy
    show (x₁.val F >>= fun _ => y₁.val F) = x₂ *> y₂
    rw [hx, hy]
    cases x₂ <;> rfl
  throw_bind_rel := by intro α β e f₁ f₂; rfl

theorem fueledOps_datF_rel (F : Nat) (env : Env md) :
    OpsRelAt (datFX F) env (fueledOpsM mode) (fueledOps mode F) where
  annotate _ _ := rfl
  inferType _ _ := rfl
  isDefEq _ _ _ := rfl
  ensureSort _ _ := rfl
  whnf _ _ := rfl
  leqLevel _ _ := rfl

/-! ## Index extensions by pushes -/

theorem FEnv.pushAll_append :
    ∀ (L₁ L₂ : List (ConstantInfo md)) (fe : FEnv md),
      FEnv.pushAll (L₁ ++ L₂) fe = FEnv.pushAll L₂ (FEnv.pushAll L₁ fe)
  | [], _, _ => rfl
  | c :: L₁, L₂, fe => FEnv.pushAll_append L₁ L₂ (fe.push c)

/-- `fe'` is `fe` extended by pushes. -/
@[expose] def Pushes (fe fe' : FEnv md) : Prop := ∃ L, fe' = FEnv.pushAll L fe

theorem Pushes.refl (fe : FEnv md) : Pushes fe fe := ⟨[], rfl⟩

theorem Pushes.trans {fe₁ fe₂ fe₃ : FEnv md} (h₁ : Pushes fe₁ fe₂) (h₂ : Pushes fe₂ fe₃) :
    Pushes fe₁ fe₃ := by
  obtain ⟨L₁, rfl⟩ := h₁
  obtain ⟨L₂, rfl⟩ := h₂
  exact ⟨L₁ ++ L₂, (FEnv.pushAll_append L₁ L₂ fe₁).symm⟩

theorem Pushes.push {fe fe' : FEnv md} (h : Pushes fe fe') (c : ConstantInfo md) :
    Pushes fe (fe'.push c) :=
  h.trans ⟨[c], rfl⟩

theorem consBlockIndsF_pushes (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (fe : FEnv md),
      Pushes fe (consBlockIndsF p₁ isRec cvTas i fe)
  | [], _, fe => Pushes.refl fe
  | _ :: rest, i, fe =>
    (Pushes.refl fe |>.push _).trans (consBlockIndsF_pushes p₁ isRec rest (i + 1) _)

theorem consSumCtorsF_pushes (nP : Nat) :
    ∀ (ctorsA : List (ConstantVal md × Nat)) (fe : FEnv md), Pushes fe (consSumCtorsF nP ctorsA fe)
  | [], fe => Pushes.refl fe
  | _ :: cs, fe => (Pushes.refl fe |>.push _).trans (consSumCtorsF_pushes nP cs _)

theorem consBlockCtorsF_pushes (nP : Nat) :
    ∀ (ctorsAs : List (List (ConstantVal md × Nat))) (fe : FEnv md),
      Pushes fe (consBlockCtorsF nP ctorsAs fe)
  | [], fe => Pushes.refl fe
  | cs :: rest, fe => (consSumCtorsF_pushes nP cs fe).trans (consBlockCtorsF_pushes nP rest _)

theorem pushAll_pushes (L : List (ConstantInfo md)) (fe : FEnv md) :
    Pushes fe (FEnv.pushAll L fe) := ⟨L, rfl⟩

/-! ## Plain-run decompositions -/

theorem exceptBind_ok {α β : Type} {x : CheckM md α} {f : α → CheckM md β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

theorem checkBlockIndsF_pushes {ops : (CheckerOps md) (CheckM md)} {fe : FEnv md}
    {p : BlockParts md} {isRec : Bool} {r : FEnv md × List (ConstantVal md) × BlockShape md}
    (h : checkBlockIndsF ops fe p isRec = .ok r) : Pushes fe r.1 := by
  unfold checkBlockIndsF at h
  split at h
  · exact nomatch h
  · obtain ⟨_, -, h⟩ := exceptBind_ok h
    obtain ⟨_, -, h⟩ := exceptBind_ok h
    obtain ⟨_, -, h⟩ := exceptBind_ok h
    cases h
    exact consBlockIndsF_pushes _ _ _ _ _

/-! ## The pass -/

theorem wf_of_guard {fe fe' : FEnv md} (henv : EnvWF fe.env) (hfe : fe = mkFEnv fe.env)
    (hp : Pushes fe fe') (h : newConstsWFC fe fe' = true) :
    EnvWF fe'.env ∧ fe' = mkFEnv fe'.env := by
  obtain ⟨L, hL⟩ := hp
  exact newConstsWFC_envWF henv hfe hL h

theorem checkBlockPassS_sim (hμ : mode.verifiedChecks = true) {env : Env md} (henv : EnvWF env)
    (p₀ : BlockParts md) (isRec : Bool) :
    SimG (CSOK mode env)
      (fun q s => q.env₁ = mkFEnv q.env₁.env ∧ EnvWF q.env₁.env ∧ Pushes (mkFEnv env) q.env₁ ∧
        CSOK mode q.env₁.env s)
      (checkBlockPassS mode (mkFEnv env) p₀ isRec)
      (checkBlockPassF (fueledOpsM mode) StructWalkers.plain (mkFEnv env) p₀ isRec) := by
  unfold checkBlockPassS checkBlockPassF
  rw [structWalkersC_eq_plain]
  refine SimG.bindR (SimG.ofSimX
    (checkBlockIndsF_rel (fe := mkFEnv env) (blockOpsC_rel hμ henv) p₀ isRec)
    (fun _ hs => hs)) ?_
  rintro ⟨fe₁, cvTas, p₁⟩ ⟨F₁, hF₁⟩
  have hpush : Pushes (mkFEnv env) fe₁ := by
    rw [checkBlockIndsF_rel (fueledOps_datF_rel (mode := mode) F₁ _) p₀ isRec] at hF₁
    exact checkBlockIndsF_pushes hF₁
  dsimp only
  refine SimG.guardL (fun hg => ?_)
  obtain ⟨henv₁, hcan₁⟩ := wf_of_guard henv rfl hpush hg
  have hops₁ := blockOpsC_rel' (mode := mode) hμ hcan₁ henv₁
  refine SimG.flushL (mode := mode) (fun _ hs => hs.residue) ?_
  refine SimG.bind (SimG.ofSimX (checkBlockCtorsF_rel hops₁ _ _ _ _) (fun _ hs => hs _)) ?_
  rintro ⟨ctorsAs, sortsss, sub⟩
  dsimp only
  refine SimG.bind (SimG.ofSimX (blockNestCtx_rel _ _ _) (fun _ hs => hs)) ?_
  rintro ⟨ctx, holes⟩
  dsimp only
  refine SimG.bind (SimG.ofSimX (checkBlockClasses_rel hops₁ hops₁ _ _ _) (fun _ hs => hs)) ?_
  rintro ⟨rd, Ms, auxList⟩
  dsimp only
  refine SimG.bind (SimG.ofSimX (checkBlockPositivity_rel hops₁ _ _ _ _) (fun _ hs => hs)) ?_
  rintro ⟨kinds, nfs, pos⟩
  dsimp only
  refine SimG.bind (SimG.ofSimX (nestSeeds_rel hops₁ _ _ _) (fun _ hs => hs)) ?_
  intro st
  exact SimG.pure (fun _ hs => ⟨hcan₁, henv₁, hpush, hs⟩)

/-! ## The generated recursors -/

/-- A pushed index of a canonical index is canonical. -/
private theorem mkFEnv_push_canon {fe : FEnv md} (h : fe = mkFEnv fe.env) (c : ConstantInfo md) :
    fe.push c = mkFEnv (fe.push c).env := by
  calc fe.push c = (mkFEnv fe.env).push c := by rw [← h]
    _ = mkFEnv (fe.push c).env := push_mkFEnv fe.env c

/-- The four type facts of a stored constant at an environment. -/
@[expose] def TypeWF (env : Env md) (cv : ConstantVal md) : Prop :=
  cv.type.hasFvar = false ∧ cv.type.allLevelParamsDefined cv.levelParams = true ∧
  cv.type.constsResolve env = true ∧ cv.type.looseBVarsBounded 0 = true

theorem TypeWF.cons {env : Env md} {cv : ConstantVal md} (h : TypeWF env cv)
    (c : ConstantInfo md) : TypeWF ⟨c :: env.consts⟩ cv :=
  ⟨h.1, h.2.1, Expr.constsResolve_mono h.2.2.1, h.2.2.2⟩

/-- The bare (rule-less) recursors' conses keep a canonical well-formed index. -/
theorem consBlockRecsBareF_wf (p : BlockShape md) :
    ∀ (m : Nat) (cs : List (ConstantVal md × Nat)) (fe : FEnv md), fe = mkFEnv fe.env →
      EnvWF fe.env → (∀ c ∈ cs, TypeWF fe.env c.1) →
      consBlockRecsBareF p m cs fe = mkFEnv (consBlockRecsBareF p m cs fe).env ∧
        EnvWF (consBlockRecsBareF p m cs fe).env ∧ Pushes fe (consBlockRecsBareF p m cs fe)
  | _, [], fe, hc, hw, _ => ⟨hc, hw, Pushes.refl fe⟩
  | m, (cv, nIdx) :: rest, fe, hc, hw, hall => by
    simp only [consBlockRecsBareF]
    obtain ⟨h1, h2, h3, h4⟩ := hall (cv, nIdx) List.mem_cons_self
    have hw' : EnvWF (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) [])).env :=
      EnvWF.cons hw (structConstWF h1 h2 (Expr.constsResolve_mono h3) h4
        (fun _ _ _ heq => nomatch heq)
        (fun _ _ _ _ heq r hr => by cases heq; exact absurd hr List.not_mem_nil))
    obtain ⟨g1, g2, g3⟩ := consBlockRecsBareF_wf p (m + 1) rest _ (mkFEnv_push_canon hc _) hw'
      (fun c hc' => (hall c (List.mem_cons_of_mem _ hc')).cons _)
    exact ⟨g1, g2, (Pushes.refl fe |>.push _).trans g3⟩

theorem classRecTyOk_cv {ops : (CheckerOps md) (CheckM md)} {fe : FEnv md} {g : ClassGen md}
    {k : Nat} {rc : RecShape md} {cvRi : ConstantVal md} {c : Nat} {cvG : ConstantVal md}
    (h : classRecTyOk ops fe g k rc cvRi c = .ok cvG) :
    ∃ cv, checkConstantValF ops fe cv = .ok cvG := by
  unfold classRecTyOk at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := exceptBind_ok h
      obtain ⟨cvG', hG, h⟩ := exceptBind_ok h
      split at h
      · obtain ⟨_, -, h⟩ := exceptBind_ok h
        split at h
        · cases h; exact ⟨_, hG⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem classRecTysOk_cvs {ops : (CheckerOps md) (CheckM md)} {fe : FEnv md} {g : ClassGen md}
    {k : Nat} :
    ∀ {rcs : List (RecShape md)} {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md)}, classRecTysOk ops fe g k rcs cvs cs = .ok out →
      ∀ cvG ∈ out, ∃ cv, checkConstantValF ops fe cv = .ok cvG
  | rc :: rcs, cvRi :: cvs, c :: cs, out, h => by
    unfold classRecTysOk at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    cases h
    intro cvG hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact classRecTyOk_cv hx
    · exact classRecTysOk_cvs hxs cvG hmem
  | [], [], [], out, h => by
    unfold classRecTysOk at h
    cases h
    intro _ hmem; exact absurd hmem List.not_mem_nil
  | [], [], _ :: _, _, h => by unfold classRecTysOk at h; exact nomatch h
  | [], _ :: _, _, _, h => by unfold classRecTysOk at h; exact nomatch h
  | _ :: _, [], _, _, h => by unfold classRecTysOk at h; exact nomatch h
  | _ :: _, _ :: _, [], _, h => by unfold classRecTysOk at h; exact nomatch h

theorem genRecCheck_sim (hμ : mode.verifiedChecks = true) {fe₂ : FEnv md}
    (hcan : fe₂ = mkFEnv fe₂.env) (henv : EnvWF fe₂.env) (p : BlockShape md)
    (nestedBit sub : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    SimG (fun s => CSOK mode fe₂.env s)
      (fun r s => (∀ e : Env md, CSOK mode e s) ∧ r.2.1 = mkFEnv r.2.1.env ∧
        EnvWF r.2.1.env ∧ Pushes fe₂ r.2.1)
      (genRecCheck (blockShadowC mode) fe₂ p nestedBit sub params tbl rd Ms auxList cvTas block)
      (genRecCheck (ShadowOps.ofOps (fueledOpsM mode)) fe₂ p nestedBit sub params tbl rd Ms
        auxList cvTas block) := by
  have hops := blockOpsC_rel' (mode := mode) hμ hcan henv
  unfold genRecCheck
  simp only [blockShadowC, ShadowOps.ofOps, structWalkersC_eq_plain]
  refine SimG.bind (SimG.ofSimX (targetRecPins_rel (X := simX mode fe₂.env) p block)
    (fun _ hs => hs)) (fun _ => ?_)
  refine SimG.bind (SimG.ofSimX (classStreamRecs_rel hops p.recs) (fun _ hs => hs))
    (fun cvRis => ?_)
  refine SimG.iteB (fun _ => ?_) (fun _ => SimG.throwBind)
  refine SimG.iteB (fun _ => ?_) (fun _ => SimG.iteL (fun _ => SimG.throwBind) (fun _ => SimG.throwBind))
  refine SimG.bind (SimG.ofSimX (classesNfs_rel hops _ _ _ _) (fun _ hs => hs)) (fun Ms' => ?_)
  refine SimG.bind (SimG.ofSimX (classesCtors_rel hops _ _ _ _ _ _ _ _) (fun _ hs => hs))
    (fun ctors => ?_)
  refine SimG.iteB (fun _ => ?_) (fun _ => SimG.throwBind)
  refine SimG.bind (SimG.ofSimX
    (MonadRelX.mapM' _ (fun a => classFormerTy_rel (X := simX mode fe₂.env) _ _ a) _)
    (fun _ hs => hs)) (fun formerTysC => ?_)
  refine SimG.bind (SimG.ofSimX (MonadRelX.unwrapOr' _ _ _) (fun _ hs => hs)) (fun pre => ?_)
  refine SimG.bindR (SimG.ofSimX (classRecTysOk_rel hops _ _ _ _ _) (fun _ hs => hs))
    (fun cvGs ⟨F, hF⟩ => ?_)
  -- the bare recursor index is canonical and well formed
  rw [classRecTysOk_rel (fueledOps_datF_rel (mode := mode) F _) _ _ _ _ _] at hF
  have hty : ∀ cvG ∈ cvGs, TypeWF fe₂.env cvG := by
    intro cvG hmem
    obtain ⟨cv, hcv⟩ := classRecTysOk_cvs hF cvG hmem
    rw [hcan, checkConstantValF_eq] at hcv
    exact checkConstantVal_typeWF hcv
  have hR : classFeR p Ms' cvGs rd.recCls fe₂ = mkFEnv (classFeR p Ms' cvGs rd.recCls fe₂).env ∧
      EnvWF (classFeR p Ms' cvGs rd.recCls fe₂).env ∧
      Pushes fe₂ (classFeR p Ms' cvGs rd.recCls fe₂) := by
    unfold classFeR
    refine consBlockRecsBareF_wf p 0 _ fe₂ hcan henv ?_
    intro c hc
    obtain ⟨⟨cv, cl⟩, hmem, rfl⟩ := List.mem_map.mp hc
    exact hty cv (List.of_mem_zip hmem).1
  obtain ⟨hcanR, henvR, hpushR⟩ := hR
  have hopsR := blockOpsC_rel' (mode := mode) hμ hcanR henvR
  refine SimG.flushB (mode := mode) (fun _ hs => hs.residue) ?_
  refine SimG.bind (SimG.ofSimX (classRecsRulesOk_rel hopsR _ _ _ _ _ _ _) (fun _ hs => hs _))
    (fun out => ?_)
  refine SimG.flushB (mode := mode) (fun _ hs => hs.residue) ?_
  exact SimG.pure (fun _ hs => ⟨hs, hcanR, henvR, hpushR⟩)

/-! ## The tail -/

theorem checkStructProjTableF_pushes {w : StructWalkers md} {T C : Key md}
    {lps : List LevelParam} {nP nF : Nat} {rs : Level} {guards : List Level} {off : Nat}
    {cvCa : ConstantVal md} {fe fe' : FEnv md}
    (h : checkStructProjTableF (m := CheckM md) w T C lps nP nF rs guards off cvCa fe = .ok fe') :
    Pushes fe fe' := by
  unfold checkStructProjTableF at h
  obtain ⟨_, -, h⟩ := exceptBind_ok h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h; exact (Pushes.refl fe).push _
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem checkBlockTablesF_pushes {w : StructWalkers md} {p : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
      {fe fe' : FEnv md}, checkBlockTablesF (m := CheckM md) w p l fe = .ok fe' → Pushes fe fe'
  | [], fe, fe', h => by
    unfold checkBlockTablesF at h
    cases h
    exact Pushes.refl fe
  | (ms, ctorsA, sortss) :: rest, fe, fe', h => by
    unfold checkBlockTablesF at h
    obtain ⟨fe₁, h₁, h⟩ := exceptBind_ok h
    refine Pushes.trans ?_ (checkBlockTablesF_pushes h)
    split at h₁
    · split at h₁
      · exact checkStructProjTableF_pushes h₁
      · cases h₁; exact Pushes.refl fe
    · cases h₁; exact Pushes.refl fe

theorem checkBlockTailC_sim (hμ : mode.verifiedChecks = true) (fe : FEnv md)
    (block : List (ConstantInfo md)) (q : BlockPass md (FEnv md))
    (hcan₁ : q.env₁ = mkFEnv q.env₁.env) (henv₁ : EnvWF q.env₁.env) :
    SimG (fun s => CSOK mode q.env₁.env s)
      (fun fe' s => CSOKF s ∧ fe' = mkFEnv fe'.env ∧ EnvWF fe'.env)
      (checkBlockTailC mode block fe q)
      (checkBlockTailS (ShadowOps.ofOps (fueledOpsM mode)) block q) := by
  have hops₁ := blockOpsC_rel' (mode := mode) hμ hcan₁ henv₁
  unfold checkBlockTailC checkBlockTailS
  simp only [ShadowOps.ofOps, structWalkersC_eq_plain]
  refine SimG.bind (SimG.ofSimX (checkBlockIdxSortsF_rel hops₁ _ _) (fun _ hs => hs))
    (fun _ => ?_)
  refine SimG.guardL (fun hg₂ => ?_)
  obtain ⟨henv₂, hcan₂⟩ := wf_of_guard henv₁ hcan₁ (consBlockCtorsF_pushes _ _ _) hg₂
  refine SimG.flushB (mode := mode) (fun _ hs => hs.residue) ?_
  refine SimG.bind (SimG.mono (genRecCheck_sim hμ hcan₂ henv₂ _ _ _ _ _ _ _ _ _ _)
    (fun _ hs => hs _) (fun _ _ h => h)) ?_
  rintro ⟨out, feR, cvRis⟩
  dsimp only
  refine SimG.withFact (φ := feR = mkFEnv feR.env ∧ EnvWF feR.env)
    (P' := fun s => ∀ e : Env md, CSOK mode e s)
    (fun _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.1⟩) (fun ⟨hcanR, henvR⟩ => ?_)
  have hopsR := blockOpsC_rel' (mode := mode) hμ hcanR henvR
  refine SimG.bind (SimG.ofSimX (streamRecsCheck_rel hopsR _ _ _ _) (fun _ hs => hs _))
    (fun _ => ?_)
  refine SimG.flushB (mode := mode) (fun _ hs => hs.residue) ?_
  refine SimG.guardL (fun _ => ?_)
  refine SimG.bindPureR (SimG.ofSimX
    (checkBlockTablesF_rel (X := simX mode feR.env) _ _ _ _) (fun _ hs => hs _))
    (fun fe' ⟨F, hF⟩ => ?_)
  rw [checkBlockTablesF_rel (X := datFX F) _ _ _ _] at hF
  have hpush' := checkBlockTablesF_pushes hF
  refine SimG.guardL (fun hg' => ?_)
  obtain ⟨henv', hcan'⟩ := wf_of_guard henv₂ hcan₂ ((pushAll_pushes _ _).trans hpush') hg'
  exact SimG.pure (fun _ hs => ⟨hs.residue, hcan', henv'⟩)

/-! ## The installer -/

theorem checkBlockS_sim (hμ : mode.verifiedChecks = true) {env : Env md} (henv : EnvWF env)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    SimG CSOKF (fun fe' s => CSOKF s ∧ fe' = mkFEnv fe'.env ∧ EnvWF fe'.env)
      (checkBlockS mode (mkFEnv env) block p₀)
      (checkBlockF (fueledOpsM mode) (mkFEnv env) block p₀) := by
  unfold checkBlockS checkBlockF
  refine SimG.iteB (fun _ => ?_) (fun _ => SimG.throwBind)
  refine SimG.iteB (fun _ => ?_) (fun _ => SimG.throwBind)
  refine SimG.flushL (mode := mode) (fun _ hs => hs) ?_
  refine SimG.bind (SimG.mono (checkBlockPassS_sim hμ henv p₀ _) (fun _ hs => hs env)
    (fun _ _ h => h)) (fun q => ?_)
  refine SimG.withFact (φ := q.env₁ = mkFEnv q.env₁.env ∧ EnvWF q.env₁.env)
    (P' := fun s => CSOK mode q.env₁.env s)
    (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩) (fun ⟨hcan₁, henv₁⟩ => ?_)
  exact checkBlockTailC_sim hμ _ block q hcan₁ henv₁

/-- **The cached uniform installer is a pure fueled `checkBlock` run.**  From
the residue, at the index of a well-formed environment, a successful run leaves
the residue and returns the index of a well-formed environment that the pure
fueled installer returns. -/
theorem checkBlockS_run (hμ : mode.verifiedChecks = true) {env : Env md} (henv : EnvWF env)
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} {s₀ : CState md} (hwf : CSOKF s₀)
    {fe' : FEnv md} {s' : CState md}
    (h : checkBlockS mode (mkFEnv env) block p₀ s₀ = .ok (fe', s')) :
    CSOKF s' ∧ fe' = mkFEnv fe'.env ∧ EnvWF fe'.env ∧
      ∃ F, checkBlock (fueledOps mode F) env block p₀ = .ok fe'.env := by
  obtain ⟨⟨hs', hcan, henv'⟩, F, hF⟩ := checkBlockS_sim hμ henv block p₀ s₀ hwf fe' s' h
  rw [checkBlockF_rel (X := datFX F) (fun e => fueledOps_datF_rel (mode := mode) F e) _ _ _,
    checkBlockF_mkFEnv] at hF
  obtain ⟨e, he, hpe⟩ := exceptBind_ok hF
  cases hpe
  exact ⟨hs', hcan, henv', F, he⟩

/-- The cached shapeless decline never succeeds. -/
theorem checkShapelessS_ne {fe : FEnv md} {block : List (ConstantInfo md)} {s : CState md}
    {v : FEnv md} {s' : CState md} : checkShapelessS mode fe block s ≠ .ok (v, s') := by
  intro h
  unfold checkShapelessS at h
  obtain ⟨_, _, -, h⟩ := bindC_ok h
  obtain ⟨_, _, -, h⟩ := bindC_ok h
  exact nomatch h

end Ix.Kernel.Cached
