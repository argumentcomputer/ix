import IxCC.Own.Plain.Proof.Owned.Array
import IxCC.Own.Plain.Proof.RhsShape

/-! # Certified `ensureUnique` ownership step

Proves `ensureUnique_step`: from `Γ.ensureUnique dst src = .ok Γ'` and `OwnedState` (with
`strictCtor0 = false`, i.e., no static-unique `reset` in the same program), `Fir.evalRhs` on
`.arg (.var src)` and `evalEnsureUnique` succeed together, preserving `OwnedState`, `Balance`,
`ReachablePreserved`, `PrivPreserved`, and certifying `UniqVal` on `dst` (including cloning
shared `rc > 1` and static `.rodata` cells, and pure no-op on `live 1 .dyn` or immediates). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

private theorem evalEnsureUnique_clone_eq {ρ : Own.Env} {H : Heap nc} {src l rc : Nat}
    {m : OMode} {b : Body} (hget : ρ.get? src = some (.loc l))
    (hcl : H.cell? l = some (.live rc m b)) (hnu : ¬(rc = 1 ∧ m = .dyn)) :
    evalEnsureUnique ρ H src =
      match incList H b.fields with
      | some H₁ =>
        let (r, H₂) := H₁.alloc .rc b
        Result.ofOption ((Rc.dropAll H₂ [.loc l]).map (r, ·))
      | none => .stuck := by
  cases rc with
  | zero => simp only [evalEnsureUnique_def, evalEnsureUniqueG, hget, hcl]; cases incList H b.fields <;> rfl
  | succ rc' =>
    cases rc' with
    | zero =>
      cases m with
      | dyn => exact absurd ⟨rfl, rfl⟩ hnu
      | static => simp only [evalEnsureUnique_def, evalEnsureUniqueG, hget, hcl]; cases incList H b.fields <;> rfl
    | succ _ => simp only [evalEnsureUnique_def, evalEnsureUniqueG, hget, hcl]; cases incList H b.fields <;> rfl

/-! ## Ownership simulation step (`ensureUnique_step`) -/

private theorem Ctx.ensureUnique_ok {Γ Γ' : Ctx} {dst src : Var}
    (h : Γ.ensureUnique dst src = .ok Γ') :
    Γ.known dst = false ∧
      ((Γ.isImm src = true ∧ Γ' = if Γ.isUniq src then Γ.setImmUniq dst else Γ.setImm dst) ∨
       (Γ.isImm src = false ∧ ∃ Γ₁, Γ.take src = .ok Γ₁ ∧ Γ' = Γ₁.release.addUniqOwn dst)) := by
  unfold Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h
    cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨rfl, Or.inl ⟨rfl, h.symm⟩⟩
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨rfl, Or.inr ⟨rfl, Γ₁, rfl, h.symm⟩⟩

section
variable {functions : Signatures} {H : Heap nc} {external : Nat → Nat} {live : List Var}
  {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
  {Jf : List Fir.JEntry} {Jo : List JEntry} {borrows : BorrowSigs} {uniqs : UniqSigs}
  {retUniq : Bool} {priv : Nat → Prop} {slots : Src.NatMap RVal} {slotVals : List RVal}
  {jUniqs : JUniq} {strictCtor0 : Bool}

/-- **The `ensureUnique` ownership step**: consumes `src` (if non-immediate), clones shared or
static `.rodata` cells via `incList` + `alloc .rc` + `dropAll`, leaves unique `live 1 .dyn` cells
and immediates untouched, and binds fresh `dst` with certified `UniqVal` (`strictCtor0 = false`). -/
theorem ensureUnique_step {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0)
    {dst src : Var} (hdst : dst ∉ live) {Γ' : Ctx}
    (hc : Γ.ensureUnique dst src = .ok Γ') (hallow : strictCtor0 = false) :
    ∃ w v H' owned',
      Fir.evalRhs F ρf (.arg (.var src)) = .ok w ∧
      evalEnsureUnique ρo H src = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [dst]) Γ' (ρf.insert dst w) (ρo.insert dst v)
        owned' lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  subst hallow
  obtain ⟨_, hbranch⟩ := Ctx.ensureUnique_ok hc
  rcases hbranch with ⟨himm, rfl⟩ | ⟨hni, Γ₁, ht, rfl⟩
  · -- Case 1: `src` is statically immediate (`Γ.isImm src = true`)
    have hav : Γ.avail src = true := by simp [Ctx.avail_eq, himm]
    obtain ⟨v, w, hvo, hwf, hden⟩ := st.den src hav
    obtain ⟨v', hv', himmV⟩ := st.immOk src himm
    have heq : v' = v := Option.some.inj (hv'.symm.trans hvo)
    subst heq
    have hfir : Fir.evalRhs F ρf (.arg (.var src)) = .ok w := by
      simp [Fir.evalRhs, Fir.Arg.eval, hwf, Result.ofOption]
    have hev : evalEnsureUnique ρo H src = .ok (v', H) := by
      cases v' with
      | loc l => exact absurd rfl (himmV l)
      | lit _ | ctor0 _ | erased => simp [evalEnsureUnique_def, evalEnsureUniqueG, hvo]
    refine ⟨w, v', H, owned, hfir, hev, ?_, ReachablePreserved.refl H external,
      PrivPreserved.refl st.privNoEdge⟩
    cases hu : Γ.isUniq src with
    | true =>
      simp only [↓reduceIte]
      have himmU : ImmUniq F.ctors v' false := by
        refine ⟨himmV, ?_⟩
        cases v' with
        | loc l => exact absurd rfl (himmV l)
        | ctor0 _ => exact fun h => by cases h
        | lit _ | erased => trivial
      exact st.pre.bindImmUniq hdst hden himmU st.counts
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact st.pre.bindImm hdst hden himmV st.counts
  · -- Case 2: `src` is owned non-immediate (`Γ.take src = .ok Γ₁`)
    obtain ⟨v, w, owned₁, hvo, hwf, hden, inv₁, hs₁, hwk₁⟩ := take_sem st.takeInv ht
    have hfir : Fir.evalRhs F ρf (.arg (.var src)) = .ok w := by
      simp [Fir.evalRhs, Fir.Arg.eval, hwf, Result.ofOption]
    have hle₁ : ∀ k, refsIn k owned₁ ≤ refsIn k owned := fun k => by
      have := hs₁ k; simp only [refsIn] at this; omega
    have pre₁ := st.pre.weaker hwk₁ inv₁.roots hle₁
    have hbal₀ : Balance H external (v :: (owned₁ ++ slotVals)) := by
      refine SameRefs.balance ?_ st.counts
      intro k; have := hs₁ k; simp only [refsIn_append, refsIn] at this ⊢; omega
    have hav : Γ.avail src = true := by
      rcases Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
      · exact absurd hi (by simp [hni])
      · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
    have hvNoPriv : ∀ l, priv l → v ≠ .loc l := fun l hl hEq => by
      subst hEq; exact st.privNoVar l hl src hav hvo
    have hvNoLocPriv : ∀ l, pre₁.localPriv l → v ≠ .loc l := fun l hl hEq => by
      have h0 := taken_avoids_localPriv (taken := [v]) st hwk₁ inv₁.roots (fun k => by
          have := hs₁ k; simp only [refsIn_append, refsIn] at this ⊢; omega)
        (fun k hk => by simp [refsIn, hvNoPriv k hk]) l hl
      subst hEq; simp [refsIn] at h0
    cases v with
    | lit litv =>
      have hev : evalEnsureUnique ρo H src = .ok (.lit litv, H) := by
        simp [evalEnsureUnique_def, evalEnsureUniqueG, hvo]
      have hbal₁ : Balance H external ((.lit litv :: owned₁) ++ slotVals) := by
        simpa [List.cons_append] using hbal₀
      refine ⟨w, .lit litv, H, .lit litv :: owned₁, hfir, hev,
        pre₁.release.bindUniqOwned hdst hden hbal₁ trivial (fun _ _ h => by cases h),
        ReachablePreserved.refl H external, PrivPreserved.refl st.privNoEdge⟩
    | erased =>
      have hev : evalEnsureUnique ρo H src = .ok (.erased, H) := by
        simp [evalEnsureUnique_def, evalEnsureUniqueG, hvo]
      have hbal₁ : Balance H external ((.erased :: owned₁) ++ slotVals) := by
        simpa [List.cons_append] using hbal₀
      refine ⟨w, .erased, H, .erased :: owned₁, hfir, hev,
        pre₁.release.bindUniqOwned hdst hden hbal₁ trivial (fun _ _ h => by cases h),
        ReachablePreserved.refl H external, PrivPreserved.refl st.privNoEdge⟩
    | ctor0 c =>
      have hev : evalEnsureUnique ρo H src = .ok (.ctor0 c, H) := by
        simp [evalEnsureUnique_def, evalEnsureUniqueG, hvo]
      have hbal₁ : Balance H external ((.ctor0 c :: owned₁) ++ slotVals) := by
        simpa [List.cons_append] using hbal₀
      have hvu : UniqVal F.ctors H external ((.ctor0 c :: owned₁) ++ slotVals) (.ctor0 c) false :=
        fun h => by cases h
      refine ⟨w, .ctor0 c, H, .ctor0 c :: owned₁, hfir, hev,
        pre₁.release.bindUniqOwned hdst hden hbal₁ hvu (fun _ _ h => by cases h),
        ReachablePreserved.refl H external, PrivPreserved.refl st.privNoEdge⟩
    | loc l =>
      obtain ⟨rc, m, b, hcl, hwcase⟩ := Own.Proof.den_locN hden
      by_cases hisU : rc = 1 ∧ m = .dyn
      · -- Subcase 2a: already unique (`live 1 .dyn b`) — pure no-op!
        obtain ⟨rfl, rfl⟩ := hisU
        have hev : evalEnsureUnique ρo H src = .ok (.loc l, H) := by
          simp [evalEnsureUnique_def, evalEnsureUniqueG, hvo, hcl]
        have hbal₁ : Balance H external ((.loc l :: owned₁) ++ slotVals) := by
          simpa [List.cons_append] using hbal₀
        have hd1 := hbal₁ l
        have hdc : dynCount H l = 1 := by simp [dynCount, hcl]
        rw [hdc] at hd1
        have hvu : UniqVal F.ctors H external ((.loc l :: owned₁) ++ slotVals) (.loc l) false := by
          refine ⟨b, hcl, ?_, ?_, ?_⟩
          all_goals (simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte] at hd1 ⊢; omega)
        refine ⟨w, .loc l, H, .loc l :: owned₁, hfir, hev,
          pre₁.release.bindUniqOwned hdst hden hbal₁ hvu (fun k hk => hvNoLocPriv k hk),
          ReachablePreserved.refl H external, PrivPreserved.refl st.privNoEdge⟩
      · -- Subcase 2b: shared (`rc > 1`) or static (`.rodata`) — clone via `incList` + `alloc .rc` + `dropAll`!
        have hlocLt : ∀ k, pre₁.localPriv k → k < H.size := fun k hk => (pre₁.localPriv_facts hk).1
        have hfresh0 := st.counts H.size
        rw [dynCount_fresh] at hfresh0
        have hfreshExt : external H.size = 0 := by omega
        have hfreshEdge : edgeCount H H.size = 0 := by omega
        have hfreshOwned : refsIn H.size (owned ++ slotVals) = 0 := by omega
        have hfreshParts : refsIn H.size [.loc l] = 0 ∧ refsIn H.size owned₁ = 0 ∧
            refsIn H.size slotVals = 0 := by
          have h1 := hs₁ H.size
          rw [refsIn_append, h1] at hfreshOwned
          have hlt : l < H.size := Proof.cell?_some hcl
          have hne : RVal.loc l ≠ RVal.loc H.size := fun hEq => by cases hEq; omega
          have hcons : refsIn H.size (.loc l :: owned₁) = refsIn H.size owned₁ := by
            simp [refsIn, hne]
          rw [hcons] at hfreshOwned
          refine ⟨by simp [refsIn, hne], by omega, by omega⟩
        have hbfHeld : ∀ z, z ∈ b.fields → z ∈ (.loc l :: (owned₁ ++ slotVals)) ∨ BorrowVal H z := by
          intro z hz
          right
          cases z with
          | loc k =>
            change 0 < edgeCount H k
            have h1 := refsIn_fields_le hcl k
            have h2 := refsIn_pos hz
            omega
          | lit _ | ctor0 _ | erased => trivial
        have hbfLoc : ∀ k, pre₁.localPriv k → refsIn k b.fields = 0 := fun k hk =>
          refsIn_zero_of_avoid (fun z hz hEq => by
            subst hEq
            have h1 := refsIn_fields_le hcl k
            have h2 := refsIn_pos hz
            have h3 := (pre₁.localPriv_facts hk).2
            omega)
        have hfreshBf : refsIn H.size b.fields = 0 := by
          have h1 := refsIn_fields_le hcl H.size
          omega
        -- 1. `incList H b.fields`
        obtain ⟨H₁, hinc, hb₁, hrp₁, hedge₁, hpriv₁, hval₁, hsz₁, hbrw₁, hac₁⟩ :=
          incList_held (P := pre₁.localPriv) b.fields hbal₀ hbfHeld
            (fun k hk => (pre₁.localPriv_facts hk).2) hbfLoc
        -- 2. `H₁.alloc .rc b`
        have hb₂ : Balance (H₁.alloc .rc b).2 external
            ((H₁.alloc .rc b).1 :: (.loc l :: (owned₁ ++ slotVals))) :=
          balance_hold.mpr (balance_alloc (b := b) (balance_hold.mp hb₁))
        have hrpH₂ : ReachablePreserved H (H₁.alloc .rc b).2 external :=
          (hrp₁ external).trans (ReachablePreserved.alloc H₁ external b)
        have hprivH₂ : PrivPreserved H (H₁.alloc .rc b).2 pre₁.localPriv :=
          hpriv₁.trans (PrivPreserved.alloc
            (fun k hk => by rw [hsz₁]; exact hlocLt k hk)
            (fun k hk => by rw [hedge₁]; exact (pre₁.localPriv_facts hk).2)
            (fun k hk => hbfLoc k hk))
        have pre₂ := pre₁.transport
          (fun u w' hd => by
            have h₁ : Proof.Den H₁ u w' := by
              unfold Proof.Den at hd ⊢; rw [← hval₁ u]; exact hd
            exact h₁.ext (Proof.Ext.alloc .rc H₁ b))
          (fun u hu => (hbrw₁ u hu).alloc b) hrpH₂
          (fun _ key u fs _ _ hac => asCtor_alloc (hac₁ F.known u key fs hac)) hprivH₂
        have hb₂' : Balance (H₁.alloc .rc b).2 external
            ([.loc l] ++ ((H₁.alloc .rc b).1 :: (owned₁ ++ slotVals))) := by
          refine SameRefs.balance ?_ hb₂
          intro k; simp only [refsIn_append, refsIn]; omega
        -- 3. `Rc.dropAll (H₁.alloc .rc b).2 [.loc l]`
        have hconsLoc : ∀ k, pre₂.localPriv k → refsIn k [.loc l] = 0 := fun k hk => by
          have hne := hvNoLocPriv k hk
          simp [refsIn, hne]
        obtain ⟨H₃, hd₃, pre₃, hb₃, hrp₃, hpriv₃⟩ :=
          release_step pre₂ (rel := true) (fun _ => rfl) hb₂'
            (fun k => by simp only [refsIn]; omega) hconsLoc
        have hm : (H₁.alloc .rc b).1 = .loc H.size := by
          rw [Proof.alloc_fst, hsz₁]
        have hev : evalEnsureUnique ρo H src = .ok ((H₁.alloc .rc b).1, H₃) := by
          rw [evalEnsureUnique_clone_eq hvo hcl hisU]
          simp [hinc, hd₃, Result.ofOption]
        have hcell₂ : (H₁.alloc .rc b).2.cell? H.size = some (.live 1 .dyn b) := by
          rw [← hsz₁]; simpa [AllocPol.mode] using Proof.alloc_cell .rc H₁ b
        have hedge₂ : edgeCount (H₁.alloc .rc b).2 H.size = 0 := by
          rw [edgeCount_alloc, hedge₁, hfreshEdge, hfreshBf]
        obtain ⟨hcell₃, hedge₃⟩ := PrivPreserved.dropAll _ _ (priv := (· = H.size))
          (fun k hk => by subst hk; exact hedge₂)
          (fun k hk => by subst hk; exact hfreshParts.1) hd₃ H.size rfl
        have hden₂ : Proof.Den (H₁.alloc .rc b).2 (H₁.alloc .rc b).1 w := by
          rcases hwcase with ⟨n, hn, rfl⟩ | ⟨hn, ws, rfl, hdbf⟩
          · rw [Proof.alloc_fst]
            exact Proof.den_natCellN (Proof.alloc_cell .rc H₁ b)
              (by rw [natCellAt_mode nc AllocPol.rc.mode m]; exact hn)
          · exact Proof.den_allocN .rc H₁ b.ctor
              (Sem.Forall2.mono (fun u w' hd => by
                unfold Proof.Den at hd ⊢; rw [← hval₁ u]; exact hd)
                (Own.Proof.dens_of_toFirList (Nat.le_succ H.size) hdbf))
              (by rw [natCellAt_mode nc AllocPol.rc.mode m]; exact hn)
        have hden₃ : Proof.Den H₃ (H₁.alloc .rc b).1 w := by
          refine hrp₃.den ?_ hden₂
          rw [hm]
          exact .root (by simp only [holdRoots, refsIn, ↓reduceIte]; omega)
        have hb₃' : Balance H₃ external (((H₁.alloc .rc b).1 :: owned₁) ++ slotVals) := by
          simpa [List.cons_append] using hb₃
        have hvu : UniqVal F.ctors H₃ external (((H₁.alloc .rc b).1 :: owned₁) ++ slotVals)
            (H₁.alloc .rc b).1 false := by
          rw [hm]
          refine ⟨b, hcell₃.trans hcell₂, hfreshExt, hedge₃, ?_⟩
          simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega
        have hpvNew : ∀ k, pre₃.localPriv k → (H₁.alloc .rc b).1 ≠ .loc k := by
          intro k hk hEq
          rw [hm] at hEq; cases hEq
          exact absurd (hlocLt _ (pre₁.localPriv_releaseIf pre₃ hk)) (Nat.lt_irrefl _)
        exact ⟨w, (H₁.alloc .rc b).1, H₃, (H₁.alloc .rc b).1 :: owned₁,
          hfir, hev, pre₃.bindUniqOwned hdst hden₃ hb₃' hvu hpvNew,
          hrpH₂.trans hrp₃.of_holdRoots, (hprivH₂.trans hpriv₃).mono (fun _ h => Or.inl h)⟩

end

end IxCC.Own.Plain
