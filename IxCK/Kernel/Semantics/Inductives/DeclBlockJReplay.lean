module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
public import IxCK.Kernel.Semantics.DeclWeaken

@[expose] public section

/-!
# Replaying the uniform installer's stages at another environment

The executed stages of `DeclBlockRunJ` read their environment in two ways: through the
operation record (every call names the environment it runs at) and through lookups. A
replay moves a successful run from `E` to `E'` with the same outputs. The interface is:

* `OpsEq ops ops' E E'`: the operations at `E'` answer as `ops` at `E`;
* `FindSim f f'`: every lookup that answers at `f` answers the same at `f'`, except that a
  theorem or a projection table may change its body (`ConstantInfo.presenceOnly`); stages
  read those only for presence;
* freshness: a stage that tests a name for absence at `E` needs it absent at `E'`, stated by
  each stage for the names it tests.

`transOps R ops env X` is the operation record that runs `ops` at `⟨added ++ env.consts⟩`
when asked at `⟨added ++ X.consts⟩`, provided the two are related by `R` (`EnvExt` for
weakening, `EnvCohEquiv` for the coherence congruence). It is judged whenever the package's
relations move along `R` (`opsJudged_transOps`), and it agrees with `ops` at every related
pair (`opsEq_transOps`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key Level ConstantVal ConstantInfo CheckerOps CheckM CheckError
  IndCaps EnvExt)

variable {md : Mode}

/-! ## Lookups -/

/-- Theorems and projection tables: the entries whose body a stage never reads. -/
def _root_.Ix.Kernel.ConstantInfo.presenceOnly : ConstantInfo md → Bool
  | .thmInfo _ _ => true
  | .projInfo _ => true
  | _ => false

/-- **Lookup simulation**: every entry `f` answers is answered by `f'`, unchanged unless it
is a theorem or a projection table, which stays one. -/
structure FindSim (f f' : Key md → Option (ConstantInfo md)) : Prop where
  exact : ∀ {k : Key md} {c : ConstantInfo md}, f k = some c → c.presenceOnly = false →
    f' k = some c
  presence : ∀ {k : Key md} {c : ConstantInfo md}, f k = some c → c.presenceOnly = true →
    ∃ c', f' k = some c' ∧ c'.presenceOnly = true

namespace FindSim

variable {f f' f'' : Key md → Option (ConstantInfo md)}

theorem refl (f : Key md → Option (ConstantInfo md)) : FindSim f f :=
  ⟨fun h _ => h, fun {_} {c} h hp => ⟨c, h, hp⟩⟩

theorem trans (h₁ : FindSim f f') (h₂ : FindSim f' f'') : FindSim f f'' where
  exact := fun h hp => h₂.exact (h₁.exact h hp) hp
  presence := fun h hp => by
    obtain ⟨c', h', hp'⟩ := h₁.presence h hp
    exact h₂.presence h' hp'

theorem isSome (h : FindSim f f') {k : Key md} (hs : (f k).isSome = true) :
    (f' k).isSome = true := by
  cases hk : f k with
  | none => rw [hk] at hs; exact nomatch hs
  | some c =>
    cases hp : c.presenceOnly
    · rw [h.exact hk hp]; rfl
    · obtain ⟨c', h', -⟩ := h.presence hk hp
      rw [h']; rfl

theorem none_of (h : FindSim f f') {k : Key md} (hn : f' k = none) : f k = none := by
  cases hk : f k with
  | none => rfl
  | some c =>
    have := h.isSome (k := k) (by rw [hk]; rfl)
    rw [hn] at this
    exact nomatch this

theorem indInfo (h : FindSim f f') {k : Key md} {cv : ConstantVal md} {caps : IndCaps md}
    (hk : f k = some (.indInfo cv caps)) : f' k = some (.indInfo cv caps) :=
  h.exact hk rfl

theorem ctorInfo (h : FindSim f f') {k : Key md} {cv : ConstantVal md} {nP nF : Nat}
    (hk : f k = some (.ctorInfo cv nP nF)) : f' k = some (.ctorInfo cv nP nF) :=
  h.exact hk rfl

theorem recInfo (h : FindSim f f') {k : Key md} {cv : ConstantVal md} {mI rP : Nat}
    {rules : List (Ix.Kernel.RecRule md)}
    (hk : f k = some (.recInfo cv mI rP rules)) : f' k = some (.recInfo cv mI rP rules) :=
  h.exact hk rfl

theorem of_envExt {E E' : Env md} (hx : EnvExt E E') : FindSim E.find? E'.find? :=
  ⟨fun h _ => hx.find h, fun {_} {c} h hp => ⟨c, hx.find h, hp⟩⟩

/-- Consing the same entry onto both sides keeps the simulation. -/
theorem cons {E E' : Env md} (h : FindSim E.find? E'.find?) (c : ConstantInfo md) :
    FindSim (⟨c :: E.consts⟩ : Env md).find? (⟨c :: E'.consts⟩ : Env md).find? where
  exact := fun {k} {c'} hk hp => by
    rw [Ix.Kernel.Env.find?_cons] at hk ⊢
    split
    · rw [if_pos ‹_›] at hk; exact hk
    · rw [if_neg ‹_›] at hk; exact h.exact hk hp
  presence := fun {k} {c'} hk hp => by
    rw [Ix.Kernel.Env.find?_cons] at hk ⊢
    split
    · rw [if_pos ‹_›] at hk; exact ⟨c', hk, hp⟩
    · rw [if_neg ‹_›] at hk; exact h.presence hk hp

/-- Prepending the same entries onto both sides keeps the simulation. -/
theorem append {E E' : Env md} (h : FindSim E.find? E'.find?) :
    ∀ added : List (ConstantInfo md),
      FindSim (⟨added ++ E.consts⟩ : Env md).find? (⟨added ++ E'.consts⟩ : Env md).find?
  | [] => h
  | c :: added => (FindSim.append h added).cons c

end FindSim

/-- A presence test answered at `E` is answered at any simulating `E'`. -/
theorem constsResolve_sim {E E' : Env md} (h : FindSim E.find? E'.find?) {e : Expr md}
    (he : e.constsResolve E = true) : e.constsResolve E' = true :=
  Ix.Kernel.Expr.constsResolve_le (fun _ hn => h.isSome hn) he

/-! ## Operations -/

/-- **Operations agreeing across two environments**: every operation asked at `E'` returns
what `ops` returns at `E`. -/
structure OpsEq (ops ops' : CheckerOps md (CheckM md)) (E E' : Env md) : Prop where
  annotate : ∀ d e, ops'.annotate E' d e = ops.annotate E d e
  inferType : ∀ d e, ops'.inferType E' d e = ops.inferType E d e
  isDefEq : ∀ d a b, ops'.isDefEq E' d a b = ops.isDefEq E d a b
  ensureSort : ∀ d e, ops'.ensureSort E' d e = ops.ensureSort E d e
  whnf : ∀ d e, ops'.whnf E' d e = ops.whnf E d e
  leqLevel : ∀ l r, ops'.leqLevel l r = ops.leqLevel l r

/-- The environment `E` asked at the `X`-side reads at on the `env` side: `E`'s entries in
front of `X`'s, put in front of `env`'s. -/
noncomputable def transEnv (env X E : Env md) : Option (Env md) :=
  open Classical in
  if X.consts <:+ E.consts then
    some ⟨E.consts.take (E.consts.length - X.consts.length) ++ env.consts⟩
  else none

theorem transEnv_append (env X : Env md) (added : List (ConstantInfo md)) :
    transEnv env X ⟨added ++ X.consts⟩ = some ⟨added ++ env.consts⟩ := by
  unfold transEnv
  rw [if_pos (List.suffix_append added X.consts)]
  simp only [List.length_append, Nat.add_sub_cancel, List.take_left']

/-- **The translated operations**: at an environment `added ++ X` related by `R` to
`added ++ env`, the operations of `ops` at `added ++ env`; elsewhere an internal error. -/
noncomputable def transOps (R : Env md → Env md → Prop) (ops : CheckerOps md (CheckM md))
    (env X : Env md) : CheckerOps md (CheckM md) :=
  open Classical in
  let at? : Env md → Option (Env md) := fun E =>
    match transEnv env X E with
    | some E₀ => if R E₀ E then some E₀ else none
    | none => none
  { annotate := fun E d e => match at? E with
      | some E₀ => ops.annotate E₀ d e
      | none => .error (.internal [])
    inferType := fun E d e => match at? E with
      | some E₀ => ops.inferType E₀ d e
      | none => .error (.internal [])
    isDefEq := fun E d a b => match at? E with
      | some E₀ => ops.isDefEq E₀ d a b
      | none => .error (.internal [])
    ensureSort := fun E d e => match at? E with
      | some E₀ => ops.ensureSort E₀ d e
      | none => .error (.internal [])
    whnf := fun E d e => match at? E with
      | some E₀ => ops.whnf E₀ d e
      | none => .error (.internal [])
    leqLevel := ops.leqLevel
    orElse := ops.orElse }

/-- A package's relations moving from `E₀` to `E`. -/
structure JudgementsMove (J : Judgements md) (E₀ E : Env md) : Prop where
  annot : ∀ {d e e'}, J.annot E₀ d e e' → J.annot E d e e'
  infer : ∀ {d e t}, J.infer E₀ d e t → J.infer E d e t
  defeq : ∀ {d a b}, J.defeq E₀ d a b → J.defeq E d a b
  sort : ∀ {d t u}, J.sort E₀ d t u → J.sort E d t u
  whnf : ∀ {d e w}, J.whnf E₀ d e w → J.whnf E d e w

theorem JudgementsWeaken.move {J : Judgements md} (hJ : JudgementsWeaken J) {E₀ E : Env md}
    (hx : EnvExt E₀ E) : JudgementsMove J E₀ E :=
  ⟨hJ.annot hx, hJ.infer hx, hJ.defeq hx, hJ.sort hx, hJ.whnf hx⟩

section Trans

variable {R : Env md → Env md → Prop} {ops : CheckerOps md (CheckM md)} {env X : Env md}

open Classical in
private theorem transOps_at {E : Env md} {α : Type} {f : Env md → CheckM md α} {g : CheckM md α}
    {a : α}
    (h : (match (match transEnv env X E with
      | some E₀ => if R E₀ E then some E₀ else none
      | none => none) with
      | some E₀ => f E₀
      | none => g) = .ok a)
    (hg : ∀ a, g ≠ .ok a) :
    ∃ E₀, transEnv env X E = some E₀ ∧ R E₀ E ∧ f E₀ = .ok a := by
  split at h
  · rename_i E₀ hE
    split at hE
    · rename_i E₁ hT
      by_cases hr : R E₁ E
      · rw [if_pos hr] at hE
        obtain rfl := Option.some.inj hE
        exact ⟨E₁, hT, hr, h⟩
      · rw [if_neg hr] at hE; exact nomatch hE
    · exact nomatch hE
  · exact absurd h (hg a)

/-- **The translated operations are judged** whenever the package's relations move along
`R`. -/
theorem opsJudged_transOps {J : Judgements md} (hJ : OpsJudged ops J)
    (hR : ∀ {E₀ E : Env md}, R E₀ E → JudgementsMove J E₀ E) :
    OpsJudged (transOps R ops env X) J where
  annot := fun E d e e' h => by
    obtain ⟨E₀, -, hr, h⟩ := transOps_at (f := fun E₀ => ops.annotate E₀ d e) h
      (fun _ h => nomatch h)
    exact (hR hr).annot (hJ.annot _ _ _ _ h)
  infer := fun E d e t h => by
    obtain ⟨E₀, -, hr, h⟩ := transOps_at (f := fun E₀ => ops.inferType E₀ d e) h
      (fun _ h => nomatch h)
    exact (hR hr).infer (hJ.infer _ _ _ _ h)
  defeq := fun E d a b h => by
    obtain ⟨E₀, -, hr, h⟩ := transOps_at (f := fun E₀ => ops.isDefEq E₀ d a b) h
      (fun _ h => nomatch h)
    exact (hR hr).defeq (hJ.defeq _ _ _ _ h)
  sort := fun E d t u h => by
    obtain ⟨E₀, -, hr, h⟩ := transOps_at (f := fun E₀ => ops.ensureSort E₀ d t) h
      (fun _ h => nomatch h)
    exact (hR hr).sort (hJ.sort _ _ _ _ h)
  whnf := fun E d e w h => by
    obtain ⟨E₀, -, hr, h⟩ := transOps_at (f := fun E₀ => ops.whnf E₀ d e) h
      (fun _ h => nomatch h)
    exact (hR hr).whnf (hJ.whnf _ _ _ _ h)
  leq := hJ.leq

open Classical in
/-- **The translated operations agree with `ops`** at every pair `added ++ env`,
`added ++ X` related by `R`. -/
theorem opsEq_transOps {added : List (ConstantInfo md)}
    (hr : R ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩) :
    OpsEq ops (transOps R ops env X) ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩ := by
  have hat : (match transEnv env X ⟨added ++ X.consts⟩ with
      | some E₀ => if R E₀ ⟨added ++ X.consts⟩ then some E₀ else none
      | none => none) = some ⟨added ++ env.consts⟩ := by
    rw [transEnv_append]
    simp only [hr, ↓reduceIte]
  refine ⟨fun d e => ?_, fun d e => ?_, fun d a b => ?_, fun d e => ?_, fun d e => ?_,
    fun _ _ => rfl⟩ <;>
  · simp only [transOps]
    rw [hat]

end Trans

end Ix.Kernel.Semantics
