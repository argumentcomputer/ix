import IxCK.Kernel.CheckerBase
import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked

/-! # `ConstsAtLevels` and Pi-Peeling Invariance

`ConstsAtLevels names us e` asserts that every syntactic occurrence `.const c vs` in `e` with
`c ∈ names` carries the exact level list `us`. Because `.bvar` and `.fvar` are both trivially
accepted by `ConstsAtLevels`, peeling `n` leading `∀`-binders via `Expr.stripPis`,
`openPisAtFvars`, or any `.fvar`-list substitution (`instantiate1 (.fvar _ _)`) preserves
`ConstsAtLevels` identically on the residual body. -/

namespace IxVM.Refinement.Decl

open Ix.Kernel (Mode Key Level LevelParam BinderMeta Expr openPisAtFvars)

/-- Every occurrence of a constant `c ∈ names` in `e` carries the exact syntactic level list `us`. -/
def ConstsAtLevels {md : Mode} (names : List (Key md)) (us : List Level) : Expr md → Prop
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => True
  | .const c vs => c ∈ names → vs = us
  | .app f a => ConstsAtLevels names us f ∧ ConstsAtLevels names us a
  | .lam t b _ | .forallE t b _ => ConstsAtLevels names us t ∧ ConstsAtLevels names us b
  | .letE t v b _ => ConstsAtLevels names us t ∧ ConstsAtLevels names us v ∧ ConstsAtLevels names us b
  | .proj _ _ e => ConstsAtLevels names us e

/-- Decidable Boolean mirror of `ConstsAtLevels`. -/
def constsAtLevelsB {md : Mode} [BEq (Key md)] (names : List (Key md)) (us : List Level) :
    Expr md → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => true
  | .const c vs => !names.contains c || vs == us
  | .app f a => constsAtLevelsB names us f && constsAtLevelsB names us a
  | .lam t b _ | .forallE t b _ => constsAtLevelsB names us t && constsAtLevelsB names us b
  | .letE t v b _ =>
    constsAtLevelsB names us t && constsAtLevelsB names us v && constsAtLevelsB names us b
  | .proj _ _ e => constsAtLevelsB names us e

theorem constsAtLevels_of_bool {md : Mode} [BEq (Key md)] [LawfulBEq (Key md)]
    {names : List (Key md)} {us : List Level} :
    ∀ {e : Expr md}, constsAtLevelsB names us e = true → ConstsAtLevels names us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c vs, h => by
    intro hc
    simp only [constsAtLevelsB, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with hnc | hvs
    · exact absurd (List.contains_iff_mem.mpr hc) (by rw [hnc]; decide)
    · exact beq_iff_eq.mp hvs
  | .app f a, h => by
    simp only [constsAtLevelsB, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_bool (e := f) h.1, constsAtLevels_of_bool (e := a) h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [constsAtLevelsB, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_bool (e := t) h.1, constsAtLevels_of_bool (e := b) h.2⟩
  | .letE t v b _, h => by
    simp only [constsAtLevelsB, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_bool (e := t) h.1.1, constsAtLevels_of_bool (e := v) h.1.2,
      constsAtLevels_of_bool (e := b) h.2⟩
  | .proj _ _ e, h => by
    simp only [constsAtLevelsB] at h
    exact constsAtLevels_of_bool (e := e) h

/-- Substituting a free variable via `Expr.instantiate1` leaves `ConstsAtLevels` invariant. -/
theorem constsAtLevels_instantiate1_fvar {md : Mode} {names : List (Key md)} {us : List Level}
    {i : Nat} {ty : Expr md} :
    ∀ {e : Expr md} {k : Nat},
      ConstsAtLevels names us (e.instantiate1 (.fvar i ty) k) ↔ ConstsAtLevels names us e
  | .bvar j, k => by
    unfold Expr.instantiate1
    split
    · simp [ConstsAtLevels]
    · split <;> simp [ConstsAtLevels]
  | .fvar _ _, _ | .sort _, _ | .lit _, _ => Iff.rfl
  | .const _ _, _ => Iff.rfl
  | .app f a, k => by
    simp only [Expr.instantiate1, ConstsAtLevels]
    exact and_congr (constsAtLevels_instantiate1_fvar (e := f) (k := k))
      (constsAtLevels_instantiate1_fvar (e := a) (k := k))
  | .lam t b _, k => by
    simp only [Expr.instantiate1, ConstsAtLevels]
    exact and_congr (constsAtLevels_instantiate1_fvar (e := t) (k := k))
      (constsAtLevels_instantiate1_fvar (e := b) (k := k + 1))
  | .forallE t b _, k => by
    simp only [Expr.instantiate1, ConstsAtLevels]
    exact and_congr (constsAtLevels_instantiate1_fvar (e := t) (k := k))
      (constsAtLevels_instantiate1_fvar (e := b) (k := k + 1))
  | .letE t v b _, k => by
    simp only [Expr.instantiate1, ConstsAtLevels]
    exact and_congr (constsAtLevels_instantiate1_fvar (e := t) (k := k))
      (and_congr (constsAtLevels_instantiate1_fvar (e := v) (k := k))
        (constsAtLevels_instantiate1_fvar (e := b) (k := k + 1)))
  | .proj _ _ e, k => by
    simp only [Expr.instantiate1, ConstsAtLevels]
    exact constsAtLevels_instantiate1_fvar (e := e) (k := k)

theorem stripPis_of_instantiate1_fvar {md : Mode} {i : Nat} {ty : Expr md} :
    ∀ {n : Nat} {e : Expr md} {k : Nat} {bs : List (Expr md × BinderMeta)} {body' : Expr md},
      (e.instantiate1 (.fvar i ty) k).stripPis n = some (bs, body') →
      ∃ bs₀ body₀, e.stripPis n = some (bs₀, body₀) ∧
        body' = body₀.instantiate1 (.fvar i ty) (k + n)
  | 0, e, k, bs, body', h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], e, rfl, h.2.symm⟩
  | n + 1, e, k, bs, body', h => by
    cases e with
    | bvar j =>
      simp only [Expr.instantiate1] at h
      split at h
      · simp [Expr.stripPis] at h
      · split at h <;> simp [Expr.stripPis] at h
    | forallE d b m =>
      simp only [Expr.instantiate1, Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bs₁, body₁⟩, hst, heq⟩ := h
      injection heq with _ hbody
      subst hbody
      obtain ⟨bs₀, body₀, hst₀, hbody'⟩ :=
        stripPis_of_instantiate1_fvar (n := n) (e := b) (k := k + 1) hst
      refine ⟨(d, m) :: bs₀, body₀, ?_, ?_⟩
      · simp only [Expr.stripPis, hst₀, Option.map_some]
      · rw [hbody', show k + 1 + n = k + (n + 1) by omega]
    | fvar _ _ | sort _ | const _ _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
      simp [Expr.instantiate1, Expr.stripPis] at h

/-- `openPisAtFvars n e d = some (fvs, crest)` yields the same `stripPis n` body up to `.fvar`
instantiations, hence identical `ConstsAtLevels`. -/
theorem stripPis_of_openPisAtFvars {md : Mode} :
    ∀ {n : Nat} {e : Expr md} {d : Nat} {fvs : List (Expr md)} {crest : Expr md},
      openPisAtFvars n e d = some (fvs, crest) →
      ∃ pbs body, e.stripPis n = some (pbs, body) ∧
        ∀ (names : List (Key md)) (us : List Level),
          ConstsAtLevels names us crest ↔ ConstsAtLevels names us body
  | 0, e, _, fvs, crest, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], e, rfl, fun _ _ => by rw [h.2]⟩
  | n + 1, .forallE dom body m, d, fvs, crest, h => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq
      injection heq with _ hcr
      subst hcr
      obtain ⟨pbs₁, body₁, hst₁, hiff₁⟩ := stripPis_of_openPisAtFvars hop
      obtain ⟨pbs₀, body₀, hst₀, hbody₁⟩ :=
        stripPis_of_instantiate1_fvar (n := n) (e := body) (k := 0) hst₁
      refine ⟨(dom, m) :: pbs₀, body₀, by simp [Expr.stripPis, hst₀], fun names us => ?_⟩
      rw [hiff₁ names us, hbody₁]
      exact constsAtLevels_instantiate1_fvar (k := 0 + n)
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .letE _ _ _ _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

/-- If `openPisAtFvars n e d = some (fvs, crest)` and both every opened domain `x.fvarTypeD` and
`crest` satisfy `ConstsAtLevels`, then so does `e`. -/
theorem constsAtLevels_of_openPisAtFvars {md : Mode} {names : List (Key md)} {us : List Level} :
    ∀ {n : Nat} {e : Expr md} {d : Nat} {fvs : List (Expr md)} {crest : Expr md},
      openPisAtFvars n e d = some (fvs, crest) →
      (∀ x ∈ fvs, ConstsAtLevels names us x.fvarTypeD) →
      ConstsAtLevels names us crest →
      ConstsAtLevels names us e
  | 0, e, _, fvs, crest, h, _, hcr => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hcr
  | n + 1, .forallE dom body _, d, fvs, crest, h, hfvs, hcr => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq
      injection heq with hfvs_eq hcr_eq
      subst hfvs_eq hcr_eq
      have hdom : ConstsAtLevels names us dom := hfvs (.fvar d dom) (List.mem_cons_self ..)
      have hbody' : ConstsAtLevels names us (body.instantiate1 (.fvar d dom)) :=
        constsAtLevels_of_openPisAtFvars hop
          (fun x hx => hfvs x (List.mem_cons_of_mem _ hx)) hcr
      exact ⟨hdom, (constsAtLevels_instantiate1_fvar (k := 0)).mp hbody'⟩
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .lit _, _, _, _, h, _, _ | _ + 1, .app _ _, _, _, _, h, _, _
  | _ + 1, .lam _ _ _, _, _, _, h, _, _ | _ + 1, .letE _ _ _ _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by
    simp [openPisAtFvars] at h

/-- `ConstsAtLevels` on an expression from its `getAppFn` and `getAppArgs`. -/
theorem constsAtLevels_of_getApp {md : Mode} {names : List (Key md)} {us : List Level} :
    ∀ {e : Expr md},
      ConstsAtLevels names us e.getAppFn →
      (∀ a ∈ e.getAppArgs, ConstsAtLevels names us a) →
      ConstsAtLevels names us e
  | .app f a, hfn, hargs =>
    ⟨constsAtLevels_of_getApp (e := f) hfn (fun x hx => hargs x (List.mem_append_left _ hx)),
     hargs a (List.mem_append_right _ (List.mem_cons_self ..))⟩
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, hfn, _ => hfn
  | .lam _ _ _, hfn, _ | .forallE _ _ _, hfn, _ | .letE _ _ _ _, hfn, _ | .proj _ _ _, hfn, _ => hfn

/-- `stripPis` commutes with `instantiateLevelParams`. -/
theorem stripPis_instantiateLevelParams {md : Mode} {lps : List LevelParam} {us : List Level} :
    ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      e.stripPis n = some (bs, body) →
      ∃ bs', (e.instantiateLevelParams lps us).stripPis n =
        some (bs', body.instantiateLevelParams lps us)
  | 0, e, bs, body, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by simp [Expr.stripPis, h.2]⟩
  | n + 1, .forallE d b m, bs, body, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, body₁⟩, hst, heq⟩ := h
    injection heq with _ hbody
    subst hbody
    obtain ⟨bs', hst'⟩ := stripPis_instantiateLevelParams (lps := lps) (us := us) hst
    exact ⟨(d.instantiateLevelParams lps us,
        { pw := Level.substPW lps us m.pw, display := m.display }) :: bs',
      by simp [Expr.instantiateLevelParams, Expr.stripPis, hst']⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .app _ _, _, _, h
  | _ + 1, .lam _ _ _, _, _, h | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

/-- `rulesJW` refined so every `whnf` derivation carries the scoping invariant
(`looseBVarsBounded 0 = true ∧ fvarsBelow d`) proved from `Tm` at every
`KernelModeled::check_modeled_pos_aug` reduction site. -/
def rulesJWFramed {md : Mode} : Ix.Kernel.Model.Uniform.JudgementsW md :=
  { Ix.Kernel.Model.Uniform.rulesJW with
    whnf := fun env d e w =>
      Ix.Kernel.Model.Uniform.rulesJW.whnf env d e w ∧
      w.looseBVarsBounded 0 = true ∧ w.fvarsBelow d }

/-- Forgetful homomorphism from `rulesJWFramed` to `rulesJW`. -/
theorem rulesJWFramed_to_rulesJW {md : Mode} :
    Ix.Kernel.Model.Uniform.JudgementsWHom (@rulesJWFramed md) Ix.Kernel.Model.Uniform.rulesJW where
  infer h := h
  sort h := h
  defeq h := h
  annot h := h
  isZero h := h
  whnf h := h.1

/-- Environment weakening for `rulesJWFramed`. -/
theorem judgementsWWeaken_rulesJWFramed {md : Mode} :
    Ix.Kernel.Model.Uniform.JudgementsWWeaken (@rulesJWFramed md) where
  infer hext h := Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.infer hext h
  sort hext h := Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.sort hext h
  defeq hext h := Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.defeq hext h
  annot hext h := Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.annot hext h
  whnf hext h := ⟨Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.whnf hext h.1, h.2⟩

end IxVM.Refinement.Decl
