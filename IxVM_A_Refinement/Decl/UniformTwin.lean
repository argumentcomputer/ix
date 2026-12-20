import IxVM_A_Refinement.Decl.UniformFold
import IxCK.Kernel.Model.Inductives.DeclRecTwin
import IxCK.Kernel.Model.StoreFold
import IxCK.Kernel.Model.StoreCompanions
import IxCK.Kernel.Model.StoreRecShape
import IxCK.Kernel.Verify.Inductives.TwinRun
import IxCK.Kernel.Audit.Axioms

/-! # Model-free twin recursor installation for the uniform invariant

Under `Clean env`, no constant in `env` has a channel-7 `.model` companion, so any
`DeclRecTwinRunJ` step installs only fresh recursor entries (`twinModels ws = []`).
This module proves that `DeclRecTwinRunJ rulesJ` preserves `Uniform.Inv` — including
`EnvModelUT` (with `LfpCover`), all store invariants, and `Clean` — without introducing
any `HasModel` companion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace IxVM.Refinement.Decl.Uniform

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics
open IxVM.Consistency (isModelAux claimedEnv)

universe u

variable {V : Type u} [SetTheory V] {env env₂ : Env .anon}
  {block : List (ConstantInfo .anon)}

private theorem clean_of_nonAux {ci : ConstantInfo .anon} (hn : NonAuxKey ci.name) :
    isModelAux ci = false := by
  unfold isModelAux
  cases eq : ci.name with
  | aux base slot => exact absurd eq (hn base slot)
  | _ => rfl

/-- Under `Clean env`, a twin recursor step adds no `.model` companions and preserves `Clean`. -/
theorem Clean.installTwin {J : Judgements .anon} (h : Clean env)
    (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (step : DeclRecTwinRunJ J env block env₂) : Clean env₂ := by
  obtain ⟨ws, f, -, hblk, rfl, -, -, -, hall⟩ := step
  have hnoMod : ∀ w ∈ ws, w.model? = none := by
    intro w hw
    cases hm : w.model? with
    | none => rfl
    | some triple =>
      obtain ⟨cvm, mval, hint⟩ := triple
      have hmod := (hall w hw).2.2.2.2.1
      rw [hm] at hmod
      exact absurd ⟨cvm, mval, hint, hmod⟩ (h.noModel w.kC)
  have htmNil : twinModels ws = [] := by
    unfold twinModels
    rw [List.filterMap_eq_nil_iff]
    intro w hw
    simp [TwinRecPart.modelInfo?, hnoMod w hw]
  rw [htmNil, List.nil_append]
  intro ci hci
  rcases List.mem_append.mp hci with hrec | hold
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hrec
    have hmem : ConstantInfo.recInfo w.cvW w.mI w.rP w.rulesW ∈ block := by
      rw [hblk]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have hkey : NonAuxKey w.cvW'.name := by
      rw [(hall w hw).1.name_eq]
      exact names _ hmem
    exact clean_of_nonAux hkey
  · exact h ci hold

private theorem modelExt_isSome {env₁ env₂ : Env .anon}
    {mp₁ : EnvModelM V .verified env₁} {mp₂ : EnvModelM V .verified env₂}
    (hext : ModelExt mp₁ mp₂) :
    ∀ n, (env₁.find? n).isSome = true → (env₂.find? n).isSome = true := by
  induction hext with
  | refl => exact fun _ h => h
  | step _ hfresh _ _ _ ih =>
    intro n hn
    have hn' := ih n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn'
    rw [Ix.Kernel.Env.find?_cons_of_fresh hfresh hci]
    rfl
  | swap _ hsome _ _ _ ih =>
    intro n hn
    exact hsome n (ih n hn)

private theorem modelExt_acval_eq {env₁ env₂ : Env .anon}
    {mp₁ : EnvModelM V .verified env₁} {mp₂ : EnvModelM V .verified env₂}
    (hext : ModelExt mp₁ mp₂) :
    ∀ n, (env₁.find? n).isSome = true → mp₂.base2.acval n = mp₁.base2.acval n := by
  induction hext with
  | refl => exact fun _ _ => rfl
  | step prev hfresh _ _ hac ih =>
    intro n hn
    have hn' := modelExt_isSome prev n hn
    have hne : n ≠ _ := fun heq => by rw [heq, hfresh] at hn'; exact nomatch hn'
    rw [hac, acvalWith_ne hne, ih n hn]
  | swap _ _ _ _ hac ih =>
    intro n hn
    rw [hac, ih n hn]

private theorem litGuardsMono_append {env : Env .anon} :
    ∀ (added : List (ConstantInfo .anon)),
      (added.map (·.name)).Nodup →
      (∀ ci ∈ added, env.find? ci.name = none) →
      LitGuardsMono env ⟨added ++ env.consts⟩
  | [], _, _ => ⟨id, id⟩
  | c :: cs, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrest := litGuardsMono_append cs hnd.2 (fun x hx => hfr x (List.mem_cons_of_mem c hx))
    have hfresh : (⟨cs ++ env.consts⟩ : Env .anon).find? c.name = none :=
      find?_append_none_of_not_mem hnd.1 (hfr c List.mem_cons_self)
    have hstep := litGuardsMono_cons hfresh
    exact ⟨fun h => hstep.1 (hrest.1 h), fun h => hstep.2 (hrest.2 h)⟩

private theorem denoteMeta_declRecTwinRunJ_mono {J : Judgements .anon}
    {acval₁ acval₂ : Key .anon → (LevelParam → Nat) → AnnotTerm}
    (step : DeclRecTwinRunJ J env block env₂)
    (hag : ∀ n, (env.find? n).isSome = true → acval₂ n = acval₁ n)
    (ψ : LevelParam → Nat) (d : Nat) (e : Expr .anon) (hcb : ConstsBound env e)
    {ea : AnnotTerm} (h : denoteMeta acval₁ env ψ d e = some ea) :
    denoteMeta acval₂ env₂ ψ d e = some ea := by
  have hcongr : denoteMeta acval₂ env ψ d e = some ea := by
    rw [denoteMeta_acval_congr hag d e]
    exact h
  have hF : FindPreserved env env₂ := fun hf => (declRecTwinRunJ_envExt step).find hf
  have hG : LitGuardsMono env env₂ := by
    obtain ⟨ws, f, -, -, rfl, hnd, hfr, -⟩ := step
    rw [← List.append_assoc]
    exact litGuardsMono_append (twinRecs ws ++ twinModels ws) hnd hfr
  have hnoProj : NewSat env env₂ (fun x => ∀ tbl, x ≠ .projInfo tbl) :=
    twin_newSat (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) step
  have hproj : ∀ (sn : Key .anon) (i : Nat),
      env.findProj? sn i = none → env₂.findProj? sn i = none := by
    intro sn i hnone
    cases h2 : env₂.findProj? sn i with
    | none => rfl
    | some entry =>
      obtain ⟨tbl, hf₂, hi, -⟩ := Ix.Kernel.Env.findProj?_some h2
      rcases hnoProj _ _ hf₂ with hf₁ | hne
      · have h1 := Ix.Kernel.Env.findProj?_of_table hf₁ hi
        rw [hnone] at h1
        exact nomatch h1
      · exact absurd rfl (hne tbl)
  exact denoteMeta_envExtend_mono hF hG hproj d e hcb hcongr

theorem envModelUTReg_declRecTwinRunJ {Reg : NativeFam .anon → Prop}
    (h : EnvModelUTReg V env Reg) (step : DeclRecTwinRunJ rulesJ env block env₂) :
    EnvModelUTReg V env₂ Reg := by
  obtain ⟨⟨mp, hT, hcov, hReg⟩, hE⟩ := h
  obtain ⟨hE₂, mp₂, hext⟩ := twinStep_rulesJ mp hE step
  have hfind : ∀ n ci, env.find? n = some ci → env₂.find? n = some ci :=
    fun _ _ hf => (declRecTwinRunJ_envExt step).find hf
  have hag : ∀ n, (env.find? n).isSome = true → mp₂.base2.acval n = mp.base2.acval n :=
    modelExt_acval_eq hext
  have hbound := envWF_constsBound mp.base2.wf
  let mk : EnvModelM V .verified env₂ := mp.transport mp₂
    (fun n ci hf _ => hfind n ci hf)
    (fun n ci hf _ => hag n (by rw [hf]; rfl))
    (fun n cv caps hf ψ ta hta =>
      denoteMeta_declRecTwinRunJ_mono step hag ψ 0 cv.type
        (hbound _ (Semantics.Env.find?_mem hf)).1 hta)
    (fun n cv nPc nF hf ψ ta hta =>
      denoteMeta_declRecTwinRunJ_mono step hag ψ 0 cv.type
        (hbound _ (Semantics.Env.find?_mem hf)).1 hta)
    (fun n ci hf _ A hA ψ d ta hta =>
      denoteMeta_declRecTwinRunJ_mono step hag ψ d A
        (canonOf_constsBound (hbound _ (Semantics.Env.find?_mem hf)).1 hA) hta)
  have hextMk : ModelExt mp mk :=
    ModelExt.swap hext (fun _ hs => hs) (fun _ _ hm => hm) (fun _ _ _ => rfl) rfl
  have hT₂ : ThmValOk mk := hT.of_ext hextMk
  have hnoInd : NewSat env env₂ (fun x => ∀ cv caps, x ≠ .indInfo cv caps) :=
    twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step
  have hnoCtor : NewSat env env₂ (fun x => ∀ cv nPc nF, x ≠ .ctorInfo cv nPc nF) :=
    twin_newSat (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h) step
  have hcov₂ : LfpCover mk [] := LfpCover.ext hcov rfl hfind
    (fun n cv caps hf _ _ _ => by
      rcases hnoInd n _ hf with hold | hne
      · exact ⟨hold, List.not_mem_nil⟩
      · exact absurd rfl (hne cv caps))
    (fun _ hm => absurd hm List.not_mem_nil)
    (fun C hC _ _ => by
      obtain ⟨ciC, hciC⟩ := Option.isSome_iff_exists.mp hC
      refine nestContainer_congr (by rw [hfind C ciC hciC, hciC]) fun n => ?_
      unfold ctorLook
      cases hf₁ : env.find? n with
      | some ci => rw [hfind n ci hf₁]
      | none =>
        cases hf₂ : env₂.find? n with
        | none => rfl
        | some ci =>
          rcases hnoCtor n ci hf₂ with hold | hne
          · rw [hf₁] at hold; exact nomatch hold
          · cases ci with
            | ctorInfo cv nPc nF => exact absurd rfl (hne cv nPc nF)
            | _ => rfl)
  exact ⟨⟨mk, hT₂, hcov₂, fun f hf => (hReg f hf).ext hextMk⟩, hE₂⟩

private theorem envModelUT_declRecTwinRunJ (h : EnvModelUT V .verified env)
    (step : DeclRecTwinRunJ rulesJ env block env₂) : EnvModelUT V .verified env₂ :=
  (envModelUTReg_declRecTwinRunJ (EnvModelUTReg.ofUT_empty h) step).toUT

private theorem recKU_declRecTwinRunJ {J : Judgements .anon} (hK : RecKU env)
    (step : DeclRecTwinRunJ J env block env₂) : RecKU env₂ := by
  have hfind : ∀ {k : Key .anon} {x : ConstantInfo .anon}, env.find? k = some x → env₂.find? k = some x :=
    (declRecTwinRunJ_envExt step).find
  refine recKU_step hK hfind ?_
  intro n cv mI rP rules hf hn0
  obtain ⟨ws, f, w, -, rfl, rfl, rfl, rfl, rfl, -, hfkC, -, hmodSome, hmodNone, hlenW, hrules⟩ :=
    declRecTwinRunJ_newRec step hf hn0
  refine ⟨fun r hr hk => ?_, fun hm r hr hk => ?_⟩
  · obtain ⟨rW, rC, hrC, hrule⟩ := forall₂_zip_mem_snd hlenW hrules r hr
    obtain ⟨-, -, -, -, -, -, -, -, hctor, -, -, -, hkEq, -⟩ := hrule
    have h1 := hK.kImp w.kC w.cvC w.mI w.rP w.rulesC hfkC rC hrC (hkEq.symm.trans hk)
    rw [hkEq.symm.trans hk] at h1
    rw [hk, hctor]
    exact (recRuleKOf_true_mono hfind h1.symm).symm
  · cases hmw : w.model? with
    | some triple =>
      obtain ⟨cvm, mval, hint⟩ := triple
      exact absurd ⟨_, mval, hint, hmodSome cvm mval hint hmw⟩ hm
    | none =>
      have hmC : ¬ HasModel env w.kC := by
        rintro ⟨cvm, mval, hint, hfm⟩
        exact (hmodNone hmw).1 cvm mval hint hfm
      obtain ⟨rW, rC, hrC, hrule⟩ := forall₂_zip_mem_snd hlenW hrules r hr
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hkEq, -⟩ := hrule
      have hwC : w.rulesC = [rC] :=
        hK.kSingle w.kC w.cvC w.mI w.rP w.rulesC hfkC hmC rC hrC (hkEq.symm.trans hk)
      have hlenEq : (w.rulesW.zip w.rulesW').length = w.rulesC.length := forall₂_length hrules
      have hlen1 : w.rulesW'.length = 1 := by
        rw [List.length_zip, hlenW, Nat.min_self, hwC, List.length_singleton] at hlenEq
        exact hlenEq
      exact eq_singleton_of_length_le_one (Nat.le_of_eq hlen1) hr

/-- **Model-free twin recursor installation step** for `UniformStoreInv`. -/
theorem UniformStoreInv.installTwin (h : UniformStoreInv env)
    (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (step : DeclRecTwinRunJ rulesJ env block env₂) : UniformStoreInv env₂ := by
  have hext := declRecTwinRunJ_envExt step
  exact ⟨
    storeInv_declRecTwinRunJ judgeFrames_rulesJ h.store step,
    thmTyped_step_noThm hext h.thmTyped
      (twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step),
    recKU_declRecTwinRunJ h.recK step,
    kCapCtors_step h.kCap
      (twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step),
    etaTowers_step_noEta hext h.etaTowers
      (twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step),
    tableBodies_step_noProj hext.find h.tables
      (twin_newSat (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) step),
    recShape_step h.store h.recShape hext.find (twin_recShape_new h.store h.recShape step),
    h.clean.installTwin names step⟩

/-- **Model-free twin recursor installation step** for `Uniform.InvReg`: preserves
`EnvModelUTReg` (with the same registry `Reg`), `UniformStoreInv`, and `Clean`. -/
theorem InvReg.installTwin {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env)
    (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (step : DeclRecTwinRunJ rulesJ env block env₂) : InvReg V Reg env₂ :=
  ⟨envModelUTReg_declRecTwinRunJ h.model step, h.storeInv.installTwin names step⟩

/-- **Model-free twin recursor installation step** for `Uniform.Inv`:
installing a valid twin recursor block whose canonical recursors already live in `env`
preserves `Uniform.Inv` — including `EnvModelUT` (with `LfpCover`), all store invariants,
and `Clean` (zero `.model` companions). -/
theorem Inv.installTwin (h : Inv V env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (step : DeclRecTwinRunJ rulesJ env block env₂) : Inv V env₂ := by
  have hext := declRecTwinRunJ_envExt step
  exact ⟨
    envModelUT_declRecTwinRunJ h.model step,
    storeInv_declRecTwinRunJ judgeFrames_rulesJ h.store step,
    thmTyped_step_noThm hext h.thmTyped
      (twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step),
    recKU_declRecTwinRunJ h.recK step,
    kCapCtors_step h.kCap
      (twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step),
    etaTowers_step_noEta hext h.etaTowers
      (twin_newSat (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) step),
    tableBodies_step_noProj hext.find h.tables
      (twin_newSat (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) step),
    recShape_step h.store h.recShape hext.find (twin_recShape_new h.store h.recShape step),
    h.clean.installTwin names step⟩

/-- Installing a twin recursor block preserves `Uniform.Inv`, keeps `claimedEnv env₂ = env₂`,
leaves every key free of `.model` companions, and yields a model of the claimed store. -/
theorem Inv.installTwin_preserves (h : Inv V env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (step : DeclRecTwinRunJ rulesJ env block env₂) :
    Inv V env₂ ∧ claimedEnv env₂ = env₂ ∧
      (∀ k, ¬ HasModel env₂ k) ∧ Nonempty (Ix.Kernel.Model V (claimedEnv env₂)) := by
  have inv := h.installTwin names step
  refine ⟨inv, inv.clean.claimed, inv.clean.noModel, ?_⟩
  rw [inv.clean.claimed]
  exact IxVM.Consistency.model_of_envModelOk inv.strong.1

private theorem declRecTwinRunJ_of_runJ {fuel : Nat}
    (h : DeclRecTwinRunJ (runJ .verified fuel) env block env₂) :
    DeclRecTwinRunJ rulesJ env block env₂ := by
  have hR := judgeInRules_runJ (md := .anon) (μ := .verified) rfl fuel
  obtain ⟨ws, f, hne, hblk, henv₂, hnd, hfr, hf, hws⟩ := h
  refine ⟨ws, f, hne, hblk, henv₂, hnd, hfr, hf, fun w hw => ?_⟩
  obtain ⟨⟨type', ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, stype, u, c10, c11⟩, c12⟩,
    hlf, hfind, hlps, hmod, ⟨tyG, hw1, hw2, htybr⟩, hlen, hrules⟩ := hws w hw
  refine ⟨⟨type', ⟨c1, c2, c3, c4, c5, c6, hR.annot c7, c8, c9, stype, u,
    hR.infer c10, hR.sort c11⟩, c12⟩, hlf, hfind, hlps, hmod, ⟨tyG, hw1, hw2, ?_⟩, hlen, ?_⟩
  · rcases htybr with hA | ⟨a1, a2, a3, a4, sty, hsty⟩ | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, sty, hR.infer hsty⟩)
    · exact Or.inr (Or.inr hC)
  · refine Forall₂.imp (fun p rC hr => ?_) hrules
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17,
      rhsG, r18, r19, rbr⟩ := hr
    refine ⟨r1, r2, r3, r4, hR.annot r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17,
      rhsG, r18, r19, ?_⟩
    rcases rbr with hA | ⟨a1, a2, a3, a4, rty, hrty⟩ | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, rty, hR.infer hrty⟩)
    · exact Or.inr (Or.inr hC)

/-- An executable twin-recursor check (`NativeTwin.check`) at verified mode lifts to
`DeclRecTwinRunJ rulesJ` and preserves `Uniform.Inv` with `Clean`. -/
theorem checkTwin_preserves (h : Inv V env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    {fuel : Nat}
    (run : Ix.Kernel.NativeTwin.check (fueledOps .verified fuel) env block = .ok env₂) :
    DeclRecTwinRunJ rulesJ env block env₂ ∧ Inv V env₂ ∧ claimedEnv env₂ = env₂ ∧
      (∀ k, ¬ HasModel env₂ k) ∧ Nonempty (Ix.Kernel.Model V (claimedEnv env₂)) := by
  have step : DeclRecTwinRunJ rulesJ env block env₂ :=
    declRecTwinRunJ_of_runJ (Ix.Kernel.NativeTwin.check_semantic run)
  exact ⟨step, h.installTwin_preserves names step⟩

end IxVM.Refinement.Decl.Uniform

#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.envModelUTReg_declRecTwinRunJ [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.InvReg.installTwin [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.Clean.installTwin [propext, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.Inv.installTwin [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.Inv.installTwin_preserves [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.checkTwin_preserves [propext, Classical.choice, Quot.sound]
