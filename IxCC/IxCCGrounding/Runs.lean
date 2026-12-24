import IxCCGrounding.Eqn
import IxCCGrounding.Hyps
import IxCCGrounding.Ok

/-!
# The run terms run (`IxCCGrounding.Runs`)

**The typing hypothesis here is `SitesOk`**: at every instance `Ok` admits of every constant of
`S` that SrcEval unfolds (by δ, or by its `eqn` entry), every application site SrcEval may
evaluate in the run term (`evalSites`) is in the graph regime with its argument in the domain.
The root theorems assume less: typing only at the sites the direct route refuses (`SitesOkRes`),
from which `sitesOk_of_res` (`IxCCGrounding.Direct.Sites`) derives `SitesOk`.

Everything else the fundamental lemma asks of a run term (`Runs`) is derived here
(`runs_of_sites`):

* the correspondence with the stored kernel term (its ζ-reduct: a `let`'s variable stands for its
  value's copy, `TermCorrS` at `σ = []`) is checked (`GroundFacts.values`, `GroundFacts.eqns`);
  a live `let`'s copy occurs with no binder between, so it denotes wherever the stored term does
  (`denotesIn_of_subAt0`);
* `Ok` at every constant node SrcEval may unfold is `Ok`'s closure, checked
  (`GroundFacts.okClosed`);
* every position SrcEval skips (an irrelevant argument, a type, a λ, a constant) denotes: the
  whole stored value denotes by δ (`Laws.defn_value`), an equation body by the `eqn` lemma, and
  a subterm of a term that denotes in every environment satisfying its context denotes in every
  environment satisfying its own (`denotesIn_*`).

So the fundamental lemma's hypotheses follow from the laws, the checked facts, `SitesOk` and
F5's meaning at each `case` constant (`fundHyps_of`).
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **The typing hypothesis**: at every `Ok` instance of every constant of `S` SrcEval unfolds,
every application site it may evaluate in the run term is `SiteOk`. -/
def SitesOk (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) : Prop :=
  ∀ c ls t e, S c → Ok p ann c ls → RunPair p env κ c t e →
    ∀ φ, LvAt φ (lpsOf c) ls → ∀ s ∈ evalSites ls [] t e, SiteOk M φ s.1 s.2.1 s.2.2

variable {M : Model V env}

/-! ## Subterms of a term that denotes -/

theorem denotesIn_app_left {φ : LevelParam → Nat} {Γ : List KExpr} {f a : KExpr}
    (h : DenotesIn M φ Γ (.app f a)) : DenotesIn M φ Γ f := fun ρ hρ => by
  obtain ⟨X, hX⟩ := h ρ hρ
  obtain ⟨F, _, hF, _, _⟩ := den_app.mp hX
  exact ⟨F, hF⟩

theorem denotesIn_app_right {φ : LevelParam → Nat} {Γ : List KExpr} {f a : KExpr}
    (h : DenotesIn M φ Γ (.app f a)) : DenotesIn M φ Γ a := fun ρ hρ => by
  obtain ⟨X, hX⟩ := h ρ hρ
  obtain ⟨_, A, _, hA, _⟩ := den_app.mp hX
  exact ⟨A, hA⟩

theorem denotesIn_proj {φ : LevelParam → Nat} {Γ : List KExpr} {s : KKey} {i : Nat} {e : KExpr}
    (h : DenotesIn M φ Γ (.proj s i e)) : DenotesIn M φ Γ e := fun ρ hρ => by
  obtain ⟨X, hX⟩ := h ρ hρ
  cases hX with
  | proj_table _ he => exact ⟨_, he⟩
  | proj_fst _ he => exact ⟨_, he⟩
  | proj_snd _ he => exact ⟨_, he⟩

omit [Ix.Kernel.SetTheory V] in
theorem push_head_tail (ρ : BVarIdx → V) : push (ρ 0) (fun i => ρ (i + 1)) = ρ := by
  funext i; cases i <;> rfl

theorem denotesIn_lam_body {φ : LevelParam → Nat} {Γ : List KExpr} {d b : KExpr} {m : BinderMeta}
    (h : DenotesIn M φ Γ (.lam d b m)) : DenotesIn M φ (d :: Γ) b := fun ρ hρ => by
  cases hρ with
  | cons hΓ hA hx =>
    obtain ⟨L, hL⟩ := h _ hΓ
    obtain ⟨Ad, F, hAd, hF, _, _⟩ := den_lam.mp hL
    obtain rfl := Denotes_functional hA hAd
    have hb := hF _ hx
    rw [push_head_tail] at hb
    exact ⟨_, hb⟩

/-- **A copy with no binder between denotes** wherever the term holding it does. -/
theorem denotesIn_of_subAt0 {φ : LevelParam → Nat} {Γ : List KExpr} {v : KExpr} :
    ∀ {e : KExpr}, SubAt0 v e → DenotesIn M φ Γ e → DenotesIn M φ Γ v := by
  intro e h hd
  induction h with
  | refl => exact hd
  | appL _ ih => exact ih (denotesIn_app_left hd)
  | appR _ ih => exact ih (denotesIn_app_right hd)
  | proj _ ih => exact ih (denotesIn_proj hd)

/-- **A copy on a witness path denotes in the λs' context** wherever the term holding it denotes in
the `let`'s (the witness shape: through applications, projections and λ bodies). -/
theorem denotesIn_under {φ : LevelParam → Nat} {cp : KExpr} :
    ∀ {Δ : List KExpr} {e : KExpr}, UnderLams cp Δ e → ∀ {Γ : List KExpr}, DenotesIn M φ Γ e →
      DenotesIn M φ (Δ.reverse ++ Γ) cp := by
  intro Δ e h
  induction h with
  | here hs => intro Γ hd; simpa using denotesIn_of_subAt0 hs hd
  | appL _ ih => intro Γ hd; exact ih (denotesIn_app_left hd)
  | appR _ ih => intro Γ hd; exact ih (denotesIn_app_right hd)
  | proj _ ih => intro Γ hd; exact ih (denotesIn_proj hd)
  | lam _ ih =>
    intro Γ hd
    have h' := ih (denotesIn_lam_body hd)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h'

/-- **Inhabited domains extend every environment** (the witness shape): where every domain of `Δ`
is the stored type of a stored constant (a member of its denotation: `Model.mem`), every
environment satisfying `Γ` extends to one satisfying `Δ`'s binders over `Γ` that agrees with it
past them. -/
theorem ctxExt_of_wits {φ : LevelParam → Nat} :
    ∀ {Δ : List KExpr}, (∀ A ∈ Δ, ∃ ci ∈ env.consts, ci.toConstantVal.type = A) →
      ∀ {Γ : List KExpr} (ρ : BVarIdx → V), CtxSat M φ Γ ρ →
        ∃ ρ', CtxSat M φ (Δ.reverse ++ Γ) ρ' ∧ ∀ i, ρ' (i + Δ.length) = ρ i
  | [], _, _, ρ, hρ => ⟨ρ, by simpa using hρ, fun _ => rfl⟩
  | A :: Δ, hw, Γ, ρ, hρ => by
    obtain ⟨ci, hci, hty⟩ := hw A (by simp)
    obtain ⟨T, hT, hmem⟩ := M.mem ci hci φ ρ
    rw [hty] at hT
    have h1 : CtxSat M φ (A :: Γ) (push (M.cval ci.name φ) ρ) :=
      .cons (by rw [push_tail]; exact hρ) (by rw [push_tail]; exact hT) hmem
    obtain ⟨ρ', h2, h3⟩ := ctxExt_of_wits (Δ := Δ) (fun A' h => hw A' (by simp [h])) _ h1
    refine ⟨ρ', by simpa only [List.reverse_cons, List.append_assoc, List.singleton_append]
      using h2, fun i => ?_⟩
    have h4 := h3 (i + 1)
    have hl : i + 1 + Δ.length = i + (A :: Δ).length := by
      rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    rw [hl] at h4
    exact h4

/-! ## The construction of `Runs` -/

/-- What strict mode asks of a run term's `let`s (`IxCC.Ground.StrictLets`); nothing when lax. -/
def StrictLetsOk (env : KEnv) (strict : Bool) (t : Term) (e : KExpr) : Prop :=
  strict = true → (∀ v ∈ strictDeads t e, deadInertB v = true) ∧
    ∀ A ∈ strictCloDoms t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A

theorem StrictLetsOk.sub {strict : Bool} {t t' : Term} {e e' : KExpr}
    (h : StrictLetsOk env strict t e) (hd : ∀ v ∈ strictDeads t' e', v ∈ strictDeads t e)
    (hc : ∀ A ∈ strictCloDoms t' e', A ∈ strictCloDoms t e) : StrictLetsOk env strict t' e' :=
  fun hs => ⟨fun v hv => (h hs).1 v (hd v hv), fun A hA => (h hs).2 A (hc A hA)⟩

theorem strictLetsOk_lax {t : Term} {e : KExpr} : StrictLetsOk env false t e := fun h => nomatch h

theorem alwaysIrr_false {r : IxCC.Src.Rel} {ls : Levels} (hr : r.irrAt ls = false) :
    r.alwaysIrr = false := by
  cases h : r.alwaysIrr with
  | false => rfl
  | true => rw [irrAt_of_alwaysIrr h] at hr; cases hr

/-- **A corresponding term that denotes runs**, at every site `SiteOk`, every constant node `Ok'`,
every domain on a witness path inhabited by a stored constant: no closedness premise (the
substitution gives every variable its kernel term); at a live `let` the copy denotes because it
occurs with no binder between (`denotesIn_of_subAt0`); at a witness-shape `let` every environment
extends past the path's λs (`ctxExt_of_wits`), where the lifted copy denotes (`denotesIn_under`);
the value's sites and constants are among the walks' (`evalSites`, `evalConsts`). Strict where the
`let`s meet `StrictLetsOk`: a relevant dead `let`'s value is inert, and a relevant closure-capture
`let`'s λ domain is the stored type of a stored constant (a member of its denotation: `Model.mem`). -/
theorem runs_of_corrS {strict : Bool} {κ : CId → KKey} {lps : List Nat} {ls : Levels}
    {φ : LevelParam → Nat} {Ok' : CId → Levels → Prop} {σ : Sig} {t : Term} {e : KExpr}
    (hc : TermCorrS κ lps σ t e) :
    ∀ {Γ : List KExpr}, DenotesIn M φ Γ e →
      (∀ s ∈ evalSites ls Γ t e, SiteOk M φ s.1 s.2.1 s.2.2) →
      (∀ d us, (d, us) ∈ evalConsts ls t → Ok' d (us.map (IxCC.Src.evalUniv ls))) →
      (∀ A ∈ witDoms t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A) →
      StrictLetsOk env strict t e →
      RunsS strict M κ Ok' lps ls φ σ Γ t e := by
  induction hc with
  | var h => intro Γ _ _ _ _ _; exact .var h
  | sort hu => intro Γ _ _ _ _ _; exact .sort hu
  | const hlen hu =>
    intro Γ hd _ hok _ _
    exact .const (.const hlen hu) (hok _ _ (by simp [evalConsts])) hd
  | @app σ f a m r f' a' hf ha ihf iha =>
    intro Γ hd hs hok hw hst
    refine .app (ihf (denotesIn_app_left hd) (fun s h => hs s ?_) (fun d us h => hok d us ?_)
        (fun A h => hw A ?_) (hst.sub (fun v h => by simp [strictDeads, h])
          (fun A h => by simp [strictCloDoms, h])))
      (fun hr => iha (denotesIn_app_right hd) (fun s h => hs s ?_) (fun d us h => hok d us ?_)
        (fun A h => hw A ?_) (hst.sub (fun v h => by simp [strictDeads, h])
          (fun A h => by simp [strictCloDoms, h])))
      (fun _ => ⟨ha, denotesIn_app_right hd⟩) (hs (Γ, f', a') ?_)
    · simp [evalSites, h]
    · simp [evalConsts, h]
    · simp [witDoms, h]
    · simp [evalSites, hr, h]
    · simp [evalConsts, hr, h]
    · simp [witDoms, h]
    · simp [evalSites]
  | @lam σ b d body d' body' mb hd' _ _ ihb =>
    intro Γ hd hs hok hw hst
    exact .lam hd' (ihb (denotesIn_lam_body hd)
      (fun s h => hs s (by simpa [evalSites] using h))
      (fun d us h => hok d us (by simpa [evalConsts] using h))
      (fun A h => hw A (by simpa [witDoms] using h))
      (hst.sub (fun v h => by simpa [strictDeads] using h)
        (fun A h => by simpa [strictCloDoms] using h))) hd
  | pi hd' hc' => intro Γ hd _ _ _ _; exact .pi (.pi hd' hc') hd
  | @proj σ s i e e' _ ih =>
    intro Γ hd hs hok hw hst
    exact .proj (ih (denotesIn_proj hd)
      (fun s h => hs s (by simpa [evalSites] using h))
      (fun d us h => hok d us (by simpa [evalConsts] using h))
      (fun A h => hw A (by simpa [witDoms] using h))
      (hst.sub (fun v h => by simpa [strictDeads] using h)
        (fun A h => by simpa [strictCloDoms] using h))) hd
  | natLit => intro Γ hd _ _ _ _; exact .natLit hd
  | strLit => intro Γ hd _ _ _ _; exact .strLit hd
  | @letLive σ nonDep m r ty v b e v' hz hsub hv _ ihv ihb =>
    intro Γ hd hs hok hw hst
    have hdv : DenotesIn M φ Γ v' := denotesIn_of_subAt0 (subAt0_of_check hsub) hd
    have hrb := ihb hd (fun s h => hs s (by simp [evalSites, h]))
      (fun d us h => hok d us (by simp [evalConsts, h])) (fun A h => hw A (by simp [witDoms, h]))
      (hst.sub (fun v h => by simp [strictDeads, h]) (fun A h => by simp [strictCloDoms, h]))
    cases hr : r.irrAt ls with
    | false =>
      refine .letRel hr hz (ihv hdv (fun s h => hs s ?_) (fun d us h => hok d us ?_)
        (fun A h => hw A ?_) (hst.sub (fun v h => by simp [strictDeads, hz, hsub, h])
          (fun A h => by simp [strictCloDoms, hz, hsub, h]))) hrb
      · simp [evalSites, hz, hr, hsub, h]
      · simp [evalConsts, hr, h]
      · simp [witDoms, hz, hsub, h]
    | true => exact .letIrr hr hz hv hdv hrb
  | @letDead σ nonDep m r ty v b e hz _ ihb =>
    intro Γ hd hs hok hw hst
    exact .letDead hz (ihb hd (fun s h => hs s (by simp [evalSites, hz, h]))
      (fun d us h => hok d us (by simp [evalConsts, h])) (fun A h => hw A (by simp [witDoms, h]))
      (hst.sub (fun v h => by simp [strictDeads, h]) (fun A h => by simp [strictCloDoms, h])))
      (fun hS hr => (hst hS).1 v (by simp [strictDeads, hz, alwaysIrr_false hr]))
  | @letClo σ nonDep m r ty v bz d body A b' v' mb hz hsub0 hcl hv _ ihv ihlam =>
    -- step C, the closure-capture shape: the lifted copy denotes in the λ's context (it occurs in
    -- the λ's body with no binder between), and the value's sites there are `evalSites`'
    intro Γ hd hs hok hw hst
    have hsite : cloSite? (.lam bz d body) (.lam A b' mb) = some (A, v'.liftLooseBVars 1 0) := by
      simp [cloSite?, hz, hsub0, cloShapeB, hcl]
    have hsub := subAt0_of_check hcl
    have hdv : DenotesIn M φ (A :: Γ) (v'.liftLooseBVars 1 0) :=
      denotesIn_of_subAt0 hsub (denotesIn_lam_body hd)
    have hlam := ihlam hd
      (fun s h => hs s (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ h))))
      (fun d us h => hok d us (List.mem_append_right _ h))
      (fun A h => hw A (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ h))))
      (hst.sub (fun v h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
        (fun A h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))))
    refine .letClo hsub (fun hr => ihv hdv (fun s h => hs s ?_) (fun d us h => hok d us ?_)
      (fun A h => hw A ?_) (hst.sub (fun v h => by simp [strictDeads, hsite, h])
        (fun A h => by simp [strictCloDoms, hsite, h]))) (fun _ => hv) hlam
      (fun hS hr => fun ρ _ => ?_)
    · simp [evalSites, hsite, hr, h]
    · simp [evalConsts, hr, h]
    · simp [witDoms, hsite, h]
    · obtain ⟨ci, hci, hty⟩ :=
        (hst hS).2 A (by simp [strictCloDoms, hsite, alwaysIrr_false hr])
      obtain ⟨T, hT, hmem⟩ := M.mem ci hci φ ρ
      rw [hty] at hT
      exact ⟨T, _, hT, hmem⟩
  | @letWit σ nonDep m r ty v b e v' Δ hz hws hv _ ihv ihb =>
    -- the witness shape: every environment extends past the path's λs (their domains inhabited),
    -- where the lifted copy denotes and the value's sites are `evalSites`'
    intro Γ hd hs hok hw hst
    obtain ⟨_, _, _, _, _, hu, _⟩ := witSite?_spec hws
    have hdv : DenotesIn M φ (Δ.reverse ++ Γ) (v'.liftLooseBVars Δ.length 0) := denotesIn_under hu hd
    have hext := ctxExt_of_wits (M := M) (φ := φ) (Δ := Δ) (Γ := Γ)
      (fun A h => hw A (by simp [witDoms, hws, h]))
    have hrb := ihb hd
      (fun s h => hs s (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ h))))
      (fun d us h => hok d us (List.mem_append_right _ h))
      (fun A h => hw A (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ h))))
      (hst.sub (fun v h => by simp [strictDeads, h]) (fun A h => by simp [strictCloDoms, h]))
    refine .letWit hz hext (fun hr => ihv hdv (fun s h => hs s ?_) (fun d us h => hok d us ?_)
      (fun A h => hw A ?_) (hst.sub (fun v h => by simp [strictDeads, hws, h])
        (fun A h => by simp [strictCloDoms, hws, h]))) (fun _ => ⟨hv, hdv⟩) hrb
    · simp [evalSites, hws, hr, h]
    · simp [evalConsts, hr, h]
    · simp [witDoms, hws, h]

/-- `runs_of_corrS` lax: nothing asked of the `let`s. -/
theorem runs_of_corr {κ : CId → KKey} {lps : List Nat} {ls : Levels} {φ : LevelParam → Nat}
    {Ok' : CId → Levels → Prop} {σ : Sig} {t : Term} {e : KExpr} (hc : TermCorrS κ lps σ t e) :
    ∀ {Γ : List KExpr}, DenotesIn M φ Γ e →
      (∀ s ∈ evalSites ls Γ t e, SiteOk M φ s.1 s.2.1 s.2.2) →
      (∀ d us, (d, us) ∈ evalConsts ls t → Ok' d (us.map (IxCC.Src.evalUniv ls))) →
      (∀ A ∈ witDoms t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A) →
      Runs M κ Ok' lps ls φ σ Γ t e :=
  fun hd hs hok hw => runs_of_corrS hc hd hs hok hw strictLetsOk_lax

/-- **The run terms run**: every constant of `S` SrcEval unfolds, at every `Ok` instance, runs
its value (or its equation body), from the laws, the checked facts and `SitesOk`. -/
theorem runs_of_sites (hL : LawsCore M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop} (hG : GroundFacts p env κ lpsOf ann S)
    (hT : SitesOk M p κ lpsOf ann S) {c : CId} {ls : Levels} {t : Term} {e : KExpr} (hS : S c)
    (hOk : Ok p ann c ls) (hrp : RunPair p env κ c t e) {φ : LevelParam → Nat}
    (hlv : LvAt φ (lpsOf c) ls) : Runs M κ (Ok p ann) (lpsOf c) ls φ [] [] t e := by
  have hcorr : TermCorrS κ (lpsOf c) [] t e := by
    cases hrp with
    | value hr hd hf => exact hG.values c _ _ _ _ _ _ hS hr hd hf
    | eqn hr hsh => exact (hG.eqns c _ _ hS hr).2 _ hsh
  have hden : DenotesIn M φ [] e := by
    intro ρ _
    cases hrp with
    | value _ _ hf => exact ⟨_, hL.defn_value _ _ _ (find_mem hf) φ ρ⟩
    | eqn _ hsh => exact ⟨_, eqn_den M hsh φ ρ⟩
  have hterm : t ∈ runTerms p c := by
    cases hrp with
    | value hr hd _ => simp [runTerms, hr, hd]
    | eqn hr _ => simp [runTerms, hr]
  exact runs_of_corr hcorr hden (hT c ls t e hS hOk hrp φ hlv)
    (fun d us h => hG.okClosed c ls hS hOk t hterm d us h) (hG.wits c t e hS hrp)

/-- **The fundamental lemma's hypotheses, from the laws other than canonicity**, the recursors'
canonicity (the law, or no constructor with level parameters), the checked facts, `SitesOk` and F5's
meaning at each `case` constant. -/
theorem fundHyps_of_core (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop}
    (hcanon : CtorCanon M ∨ ∀ r, S r →
      (recClassB p env κ r = some .flat ∨ recClassB p env κ r = some .noParams ∨
        recClassB p env κ r = some .ordinary) → RecNoLevels env (κ r))
    (hG : GroundFacts p env κ lpsOf ann S) (hT : SitesOk M p κ lpsOf ann S)
    (hcases : ∀ c r, S c → p.table.resolveOf c = some (.case r) →
      p.table.recKindOf r = some .ordinary → CaseFires M p κ lpsOf S (Ok p ann) c)
    (hStr : ∀ s, ClosureLit p S s → StrFact M p κ lpsOf S (Ok p ann) s) :
    FundHyps M p κ lpsOf S (Ok p ann) where
  laws := hL
  canon := hcanon.imp_right fun h r hr hk => h r hr (hk.elim .inl fun h => .inr (.inl h))
  ordinary := fun r hr hk => ⟨fun _ hOk => hOk.1.trans (hG.faith.lvls r hr),
    hcanon.elim .inl fun h => .inr (.inl (h r hr (.inr (.inr hk))))⟩
  noParamsRec := fun r hr _ _ hOk => hOk.1.trans (hG.faith.lvls r hr)
  natBasis := hG.natBasis
  faith := hG.faith.monoW fun _ => trivial
  words := wordFires_of_noWord hG.faith.words
  arrays := arrayFires_of_noArray hG.faith.words.2.1
  limbs := limbFires_of_noLimb hG.faith.words.2.2
  strs := hStr
  cases := hcases
  eqn := fun c thm body hS hr => by
    obtain ⟨⟨d, hsh⟩, _⟩ := hG.eqns c thm body hS hr
    exact ⟨d.body, fun φ ρ X hX => Denotes_functional (eqn_den M hsh φ ρ) hX,
      fun ls φ hOk hlv => runs_of_sites hL hG hT hS hOk (.eqn hr hsh) hlv⟩
  value := fun c ls _ _ _ _ _ _ hS hOk hr hd hf φ hlv =>
    runs_of_sites hL hG hT hS hOk (.value hr hd hf) hlv

/-- **The fundamental lemma's hypotheses**, from the laws, the checked facts, `SitesOk` and F5's
meaning at each `case` constant (canonicity from the laws). -/
theorem fundHyps_of (hL : Laws M) {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop} (hG : GroundFacts p env κ lpsOf ann S)
    (hT : SitesOk M p κ lpsOf ann S)
    (hcases : ∀ c r, S c → p.table.resolveOf c = some (.case r) →
      p.table.recKindOf r = some .ordinary → CaseFires M p κ lpsOf S (Ok p ann) c)
    (hStr : ∀ s, ClosureLit p S s → StrFact M p κ lpsOf S (Ok p ann) s) :
    FundHyps M p κ lpsOf S (Ok p ann) :=
  fundHyps_of_core (lawsCore_of_laws hL) (.inl hL.ctor_canon) hG hT hcases hStr

end Sem

end IxCC.Grounding
