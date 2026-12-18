module

public import IxCK.Kernel.Model.PartitionCoherenceBase
public import IxCK.Kernel.Model.FoldUJND
public import IxCK.Kernel.Semantics.DeclWeakenU
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJCongr
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJStored

@[expose] public section

/-!
# Partition coherence over the uniform inductive route

The partition-coherence steps over `BlockRouteJ`, the uniform installer's route:

1. **Covariant lift (`rulesJND → rulesJ`)**: `DeclRunJ.nd_to_rulesJ_indRoutesU` and
   `DeclsRunJ.nd_to_rulesJ_indRoutesU`, by `DeclRunJ.mapJ_blockRoute`.
2. **Theorem-value-blind congruence**: `DeclRunJ.congr_cohEquiv_indRoutesU` (and its
   `EnvThmEquiv` corollary), from `BlockRouteJ.congr_cohEquiv_rulesJND`.
3. **Coherent weakening**: `DeclRunJ.weaken_coherent_indRoutesU` and
   `DeclRunJ.weaken_thmBlind_indRoutesU`, by congruence to the canonical environments and
   `DeclRunJ.weaken_indRoutesU` between them.
4. **`NatOpGuardInv`**: `declRunJ_preserves_natOpGuardInvU`; the uniform route stores only
   inductives, constructors, recursors and projections (`blockRoute_newSat`), never a
   definition.
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics Ix.Kernel.Rules

variable {md : Mode}

/-! ## Covariant lift -/

theorem DeclRunJ.nd_to_rulesJ_indRoutesU {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ rulesJND (BlockRouteJ rulesJND env) env d env₂) :
    DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂ :=
  h.mapJ_blockRoute rulesJND_to_rulesJ

theorem DeclsRunJ.nd_to_rulesJ_indRoutesU {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJND (fun e b nP e₂ => BlockRouteJ rulesJND e b nP e₂) env ds env') :
    DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env' :=
  h.mapJ_blockRoute rulesJND_to_rulesJ

/-! ## Theorem-value-blind congruence -/

private theorem list_all_congr_pcU {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_congr_pcU (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- **Theorem-value-blind congruence of a declaration step**, parametric in the inductive
route: if the route's step replays from `env₂` installing the same constants, so does every
`rulesJND` declaration step. -/
theorem DeclRunJ.congr_cohEquiv_routesU
    {Ind₁ Ind₂ : List (ConstantInfo md) → Nat → Env md → Prop} {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {d : Declaration md}
    (hind : ∀ {block : List (ConstantInfo md)} {nP : Nat},
      d = .indDecl block nP → basisPinHit block = none → Ind₁ block nP env₁' →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧ Ind₂ block nP ⟨added ++ env₂.consts⟩)
    (h : DeclRunJ rulesJND Ind₁ env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND Ind₂ env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND Ind₂ env₂ d ⟨added ++ env₂.consts⟩ := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, hdm⟩ := h
    let ci : ConstantInfo md := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint
    have heq' : EnvCohEquiv ⟨ci :: env₁.consts⟩ ⟨ci :: env₂.consts⟩ := heq.cons_same ci
    refine Or.inr ⟨[ci], rfl, type', value', hcv.congr_cohEquiv_rulesJND heq,
      hvf.congr_cohEquiv_rulesJND heq, rfl, ?_, ?_⟩
    · intro hn
      obtain ⟨g1, g2, g3⟩ := hnat hn
      exact ⟨by simp only [List.cons_append, List.nil_append]; rw [← heq'.natOpGuard_eq]; exact g1,
        by simp only [List.cons_append, List.nil_append]
           rw [← list_all_congr_pcU (fun n _ => heq'.natOpStoredOk_eq n)]; exact g2,
        fun eq hmem => rulesJND_defeq_of_cohEquiv heq (g3 eq hmem)⟩
    · intro hd
      obtain ⟨hg, proofs, hpg, hcs⟩ := hdm hd
      exact ⟨by simp only [List.cons_append, List.nil_append]; rw [← heq'.divModEnvGuard_eq]; exact hg,
        proofs, by rw [← heq.divModCertsGuard_eq]; exact hpg,
        hcs.congr_cohEquiv_rulesJND heq⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, ⟨stype, u, hi, hs, hz⟩, hvf, rfl⟩ := h
    refine Or.inr ⟨[.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'], rfl,
      type', value', hcv.congr_cohEquiv_rulesJND heq,
      ⟨stype, u, rulesJND_infer_of_cohEquiv heq hi, rulesJND_sort_of_cohEquiv heq hs, hz⟩,
      hvf.congr_cohEquiv_rulesJND heq, rfl⟩
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, hvf, rfl⟩ := h
    exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      type', value', hcv.congr_cohEquiv_rulesJND heq, hvf.congr_cohEquiv_rulesJND heq, rfl⟩
  | axiomDecl cv =>
    rcases h with ⟨hqs, rfl⟩ | ⟨type', hcv, harm⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨hqs, rfl⟩⟩
    · rcases harm with ⟨hok, rfl⟩ | ⟨hok, hne1, hne2, hsr, rfl⟩
      · exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
          Or.inr ⟨type', hcv.congr_cohEquiv_rulesJND heq,
            Or.inl ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, rfl⟩⟩⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨type', hcv.congr_cohEquiv_rulesJND heq,
          Or.inr ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, hne1, hne2, hsr, rfl⟩⟩⟩
  | basisDecl kind =>
    obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
    exact Or.inr ⟨added, rfl, hb₂⟩
  | quotDecl k cv =>
    cases k with
    | type =>
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | ctor | lift | ind | sound =>
      obtain rfl : env₁' = env₁ := h
      exact Or.inl ⟨rfl, rfl⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | none =>
      rw [hpin] at h
      exact Or.inr (hind rfl hpin h)

/-- **Symmetric theorem-value-blind congruence over the uniform route**: if `env₁` and
`env₂` agree up to stored theorem values, any `rulesJND` step from `env₁` replays from `env₂`
installing the exact same `added` constants. -/
theorem DeclRunJ.congr_cohEquiv_indRoutesU {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {d : Declaration md}
    (h : DeclRunJ rulesJND (BlockRouteJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (BlockRouteJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (BlockRouteJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ :=
  DeclRunJ.congr_cohEquiv_routesU heq
    (fun _ _ hR => BlockRouteJ.congr_cohEquiv_rulesJND heq hR) h

/-- `EnvThmEquiv` corollary of `DeclRunJ.congr_cohEquiv_indRoutesU`. -/
theorem DeclRunJ.congr_thmEquiv_indRoutesU {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {d : Declaration md}
    (h : DeclRunJ rulesJND (BlockRouteJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (BlockRouteJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (BlockRouteJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ :=
  DeclRunJ.congr_cohEquiv_indRoutesU (EnvCohEquiv.of_thmEquiv heq) h

/-! ## Coherent weakening -/

theorem BlockProjFnsFresh.canonCoherent {X : Env md} {block : List (ConstantInfo md)}
    {nP : Nat} (h : BlockProjFnsFresh X block nP) : BlockProjFnsFresh X.canonCoherent block nP :=
  fun p₀ hp ms hms hn c hc j hj =>
    (Env.find?_canonCoherent_eq_none_iff X (projFnName ms.cvT.name j)).mpr
      (h p₀ hp ms hms hn c hc j hj)

theorem BlockProjFnsFresh.eraseThmVals {X : Env md} {block : List (ConstantInfo md)}
    {nP : Nat} (h : BlockProjFnsFresh X block nP) : BlockProjFnsFresh X.eraseThmVals block nP :=
  fun p₀ hp ms hms hn c hc j hj =>
    (Env.find?_eraseThmVals_eq_none_iff X (projFnName ms.cvT.name j)).mpr
      (h p₀ hp ms hms hn c hc j hj)

/-- **Coherent declaration weakening over the uniform route**: weakens any `rulesJND`
declaration run from a leaf environment `env` to any glued environment `X` with
`EnvExtCoherent env X`, adding the exact same `added` constants. -/
theorem DeclRunJ.weaken_coherent_indRoutesU {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtCoherent env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      BlockProjFnsFresh X block nP)
    (h : DeclRunJ rulesJND (BlockRouteJ rulesJND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (BlockRouteJ rulesJND X) X d ⟨added ++ X.consts⟩ := by
  have heqL := EnvCohEquiv.of_canonCoherent_right env
  have heqR := EnvCohEquiv.of_canonCoherent_left X
  rcases DeclRunJ.congr_cohEquiv_indRoutesU heqL h with ⟨rfl, -⟩ | ⟨added, rfl, hE⟩
  · exact Or.inl rfl
  · rcases DeclRunJ.weaken_indRoutesU judgementsWeaken_rulesJND hx.toEnvExt_canonCoherent
      hfresh.canonCoherent
      (fun b nP hd hpin => (hfreshInd b nP hd hpin).canonCoherent)
      (fun b nP hd hpin => BlockProjFnsFresh.canonCoherent (hprojFns b nP hd hpin))
      hE with hnoop | ⟨added', hlen, hXE⟩
    · have hnil : added = [] := by
        have hl := congrArg (fun e : Env md => e.consts.length) hnoop
        simp only [List.length_append] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact Or.inl rfl
    · have hsame : added' = added := by
        have hconsts : added ++ env.canonCoherent.consts = added' ++ env.canonCoherent.consts :=
          congrArg Env.consts hlen
        exact (List.append_cancel_right hconsts).symm
      rw [hsame] at hXE
      rcases DeclRunJ.congr_cohEquiv_indRoutesU heqR hXE with
        ⟨hnoop', -⟩ | ⟨added'', hEq', hX⟩
      · have hnil : added = [] := by
          have hl := congrArg (fun e : Env md => e.consts.length) hnoop'
          simp only [List.length_append] at hl
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        exact Or.inl rfl
      · have hsame' : added'' = added := by
          have hconsts : added ++ X.canonCoherent.consts = added'' ++ X.canonCoherent.consts :=
            congrArg Env.consts hEq'
          exact (List.append_cancel_right hconsts).symm
        rw [hsame'] at hX
        exact Or.inr ⟨added, rfl, hX⟩

/-- **Theorem-value-blind declaration weakening over the uniform route**: corollary of
`DeclRunJ.weaken_coherent_indRoutesU`. -/
theorem DeclRunJ.weaken_thmBlind_indRoutesU {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtThmBlind env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hprojFns : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      BlockProjFnsFresh X block nP)
    (h : DeclRunJ rulesJND (BlockRouteJ rulesJND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (BlockRouteJ rulesJND X) X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken_coherent_indRoutesU (EnvExtCoherent.of_envExtThmBlind hx) hfresh
    hfreshInd hprojFns h

/-! ## `NatOpGuardInv` -/

private theorem natOp_not_reservedU {c : Key md} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    reservedBasisNames.contains c = false := by
  have hall1 : (natOpNames (md := md)).all (fun k => !reservedBasisNames.contains k) = true := by
    cases md <;> decide
  have hall2 : (natDivModNames (md := md)).all (fun k => !reservedBasisNames.contains k) = true := by
    cases md <;> decide
  rcases hc with h | h
  · have h1 := List.all_eq_true.mp hall1 c h
    cases hb : reservedBasisNames.contains c with
    | false => rfl
    | true => rw [hb] at h1; exact nomatch h1
  · have h2 := List.all_eq_true.mp hall2 c h
    cases hb : reservedBasisNames.contains c with
    | false => rfl
    | true => rw [hb] at h2; exact nomatch h2

private theorem natOpGuardInv_of_noNewNatOpDefnU {env env₂ : Env md}
    (hnop : NatOpGuardInv env) (hext : EnvExt env env₂)
    (hno : ∀ c, (c ∈ natOpNames ∨ c ∈ natDivModNames) →
      ∀ cv v hint, env₂.find? c = some (.defnInfo cv v hint) →
        env.find? c = some (.defnInfo cv v hint)) :
    NatOpGuardInv env₂ := by
  intro c hc hst
  unfold natOpStored at hst
  cases hf : env₂.find? c with
  | none => rw [hf] at hst; exact nomatch hst
  | some ci =>
    rw [hf] at hst
    cases ci with
    | defnInfo cv v hint =>
      have hold := hno c hc cv v hint hf
      exact natOpGuard_ext hext (hnop c hc (by unfold natOpStored; rw [hold]))
    | _ => exact nomatch hst

private theorem natOpGuardInv_of_basisU {env env₂ : Env md} {kind : BasisKind}
    (hnop : NatOpGuardInv env) (hrun : DeclBasisRun env kind env₂) :
    NatOpGuardInv env₂ := by
  refine natOpGuardInv_of_noNewNatOpDefnU hnop (basisRun_envExt hrun) ?_
  intro c hc cv v hint hf
  have hns : NewSat env env₂ (fun ci =>
      (match ci with | .projInfo _ => true | _ => reservedBasisNames.contains ci.name) = true) :=
    basis_newSat (basis_declsA_reserved kind) hrun
  rcases hns c (.defnInfo cv v hint) hf with hold | hres
  · exact hold
  · have hnm : cv.name = c := Ix.Kernel.Semantics.Env.find?_name hf
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hres
    rw [hnm, natOp_not_reservedU hc] at hres
    exact nomatch hres

/-- Every `rulesJND` declaration step over the uniform route preserves `NatOpGuardInv`. -/
theorem declRunJ_preserves_natOpGuardInvU {env env₂ : Env md} {d : Declaration md}
    (hnop : NatOpGuardInv env)
    (hrun : DeclRunJ rulesJND (BlockRouteJ rulesJND env) env d env₂) :
    NatOpGuardInv env₂ := by
  have hext : EnvExt env env₂ :=
    declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => blockRouteJ_envExt hI) hrun
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', _, _, rfl, hnat, hdm⟩ := hrun
    intro c hc hst
    by_cases hceq : cv.name = c
    · subst hceq
      rcases hc with hn | hd
      · exact (hnat (List.contains_iff_mem.mpr hn)).1
      · have hdiv := (hdm (List.contains_iff_mem.mpr hd)).1
        unfold divModEnvGuard at hdiv
        simp only [Bool.and_eq_true] at hdiv
        exact hdiv.1.1.1.1
    · have hst0 : natOpStored env c = true := by
        unfold natOpStored at hst ⊢
        have hfEq : Env.find? ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint :: env.consts⟩ c =
            env.find? c := by
          rw [Env.find?_cons]
          split
          · next heq => exact absurd heq hceq
          · rfl
        rw [hfEq] at hst
        exact hst
      exact natOpGuard_ext hext (hnop c hc hst0)
  | thmDecl _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hrun
    refine natOpGuardInv_of_noNewNatOpDefnU hnop hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | opaqueDecl _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := hrun
    refine natOpGuardInv_of_noNewNatOpDefnU hnop hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | axiomDecl _ =>
    rcases hrun with ⟨_, rfl⟩ | ⟨_, _, hbr⟩
    · exact hnop
    · rcases hbr with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · refine natOpGuardInv_of_noNewNatOpDefnU hnop hext fun _ _ _ _ _ hf => ?_
        rw [Env.find?_cons] at hf
        split at hf
        · exact nomatch hf
        · exact hf
      · exact hnop
  | basisDecl _ => exact natOpGuardInv_of_basisU hnop hrun
  | quotDecl k _ =>
    cases k with
    | type => exact natOpGuardInv_of_basisU hnop hrun
    | ctor | lift | ind | sound => subst hrun; exact hnop
  | indDecl block _ =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some _ => rw [hpin] at hrun; exact natOpGuardInv_of_basisU hnop hrun
    | none =>
      rw [hpin] at hrun
      refine natOpGuardInv_of_noNewNatOpDefnU hnop hext fun c hc cv v hint hf => ?_
      have hns := blockRoute_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
        (fun _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
        (fun _ _ _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ hh => nomatch hh) hrun
      rcases hns c (.defnInfo cv v hint) hf with hold | hno
      · exact hold
      · exact absurd rfl (hno cv v hint)

end Ix.Kernel.Model
