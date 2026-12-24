module

public import IxCK.Kernel.Semantics.WeakenU.Stages
public import IxCK.Kernel.Semantics.DeclWeaken
public import IxCK.Kernel.Verify.EnvWF
public import IxCK.Kernel.Verify.EnvBound

@[expose] public section

/-!
# Uniform block weakening: the recursor stage (`WeakenU/Recs`)

Transport of the uniform installer's recursor stage `UniformRecsRunJ` (classes,
generated recursors, stream recursors) from a leaf environment `E` to an
extension `XE` along an abstract relation `R` (`EnvRelU`, `JudgeRelU`), and
invariance of the stored recursors (`consBlockRecsT`, i.e. `tgtStoredRules`).

Besides `R`, the transport reads:

* `ThmProjStableU E XE`: an `E`-stored theorem / projection table stays a
  theorem / projection table in `XE` (the data functions only look at
  inductive, constructor and recursor records);
* freshness of the block's recursor names in `XE`;
* resolution in `E` of stored constructor types, of the block's opened raw
  constructor bodies (the nested auxiliary scan) and, for the stored rules, of
  the annotated constructor types.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Mode Env Expr Key Level LevelParam ConstantInfo ConstantVal IndCaps RecRule EnvExt
  BlockShape RecShape TargetMajor ClassRead ClassKey ClassSlot AuxClassEntry ClassCtor ClassGen
  NestCtorNf mkFEnv consBlockCtors consSumCtors consBlockRecsBare consBlockRecsT tgtStoredRules
  classNPcOf classRead classReadSlots classReadMinor targetCtorsOf nestCtorEntry auxNestedOcc?
  auxNestedScan auxNestedScanList auxNestedWalk auxEntryCtorBodies auxAddMembers instPisWith
  sumRules recRuleBits recRuleKOf recRuleEtaOf auxRuleFireR nestedRuleSyn)

/-! ## Kind stability and key-level view agreement -/

/-- Theorem, definition, or projection-table record (the kinds `EnvRelU.find` does not pin). -/
def thmProjU : ConstantInfo md → Bool
  | .thmInfo _ _ => true
  | .defnInfo _ _ _ => true
  | .projInfo _ => true
  | _ => false

/-- An `E`-stored theorem / projection table is stored as a theorem / projection
table in `XE`. -/
def ThmProjStableU (E XE : Env md) : Prop :=
  ∀ {k : Key md} {c c' : ConstantInfo md}, E.find? k = some c → XE.find? k = some c' →
    thmProjU c = true → thmProjU c' = true

theorem thmProjStableU_envExt {E XE : Env md} (h : EnvExt E XE) : ThmProjStableU E XE := by
  intro k c c' hE hX hc
  rw [h.find hE] at hX
  cases hX
  exact hc

/-- Two lookups agree at `k`, up to theorem / projection-table payloads. -/
def AgreeAtU (f g : Key md → Option (ConstantInfo md)) (k : Key md) : Prop :=
  g k = f k ∨ ∃ c c', f k = some c ∧ g k = some c' ∧ thmProjU c = true ∧ thmProjU c' = true

/-- `XE` agrees with `E` (up to theorem / projection-table payloads) at every
`E`-stored key. -/
def ViewU (E XE : Env md) : Prop :=
  ∀ k, (E.find? k).isSome = true → AgreeAtU E.find? XE.find? k

theorem viewU_of {R : Env md → Env md → Prop} (hR : EnvRelU R) {E XE : Env md} (hx : R E XE)
    (hT : ThmProjStableU E XE) : ViewU E XE := by
  intro k hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hk
  cases htp : thmProjU c with
  | true =>
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hR.isSome hx hk)
    exact Or.inr ⟨c, c', hc, hc', htp, hT hc hc' htp⟩
  | false =>
    refine Or.inl ?_
    rw [hc]
    exact hR.find hx hc (fun cv v he => by subst he; simp [thmProjU] at htp)
      (fun t he => by subst he; simp [thmProjU] at htp)
      (fun cv v h he => by subst he; simp [thmProjU] at htp)

theorem ViewU.isSome {E XE : Env md} (hV : ViewU E XE) {k : Key md}
    (hk : (E.find? k).isSome = true) : (XE.find? k).isSome = true := by
  rcases hV k hk with h | ⟨c, c', _, hg, _, _⟩
  · rw [h]; exact hk
  · rw [hg]; rfl

theorem find?_append_eqU (L : List (ConstantInfo md)) (E : Env md) (k : Key md) :
    (⟨L ++ E.consts⟩ : Env md).find? k = (L.find? (·.name == k)).or (E.find? k) := by
  simp only [Ix.Kernel.Env.find?, List.find?_append]

theorem ViewU.append {E XE : Env md} (hV : ViewU E XE) (L : List (ConstantInfo md)) :
    ViewU ⟨L ++ E.consts⟩ ⟨L ++ XE.consts⟩ := by
  intro k hk
  rw [find?_append_eqU] at hk
  cases hL : L.find? (·.name == k) with
  | some c =>
    exact Or.inl (by rw [find?_append_eqU, find?_append_eqU, hL]; rfl)
  | none =>
    rw [hL] at hk
    rcases hV k hk with h | ⟨c, c', hf, hg, hc, hc'⟩
    · exact Or.inl (by rw [find?_append_eqU, find?_append_eqU, hL]; exact h)
    · exact Or.inr ⟨c, c', by rw [find?_append_eqU, hL]; exact hf,
        by rw [find?_append_eqU, hL]; exact hg, hc, hc'⟩

theorem isSome_appendU {L : List (ConstantInfo md)} {E : Env md} {k : Key md}
    (h : (E.find? k).isSome = true) : ((⟨L ++ E.consts⟩ : Env md).find? k).isSome = true := by
  rw [find?_append_eqU]
  cases hL : L.find? (·.name == k) with
  | some _ => rfl
  | none => exact h

theorem find?_append_noneU {L : List (ConstantInfo md)} {E XE : Env md} {k : Key md}
    (hE : (⟨L ++ E.consts⟩ : Env md).find? k = none) (hX : XE.find? k = none) :
    (⟨L ++ XE.consts⟩ : Env md).find? k = none := by
  rw [find?_append_eqU] at hE ⊢
  cases hL : L.find? (·.name == k) with
  | some c => rw [hL] at hE; exact nomatch hE
  | none => exact hX

theorem find?_nameU {E : Env md} {n : Key md} {ci : ConstantInfo md} (h : E.find? n = some ci) :
    ci.name = n := by
  have := List.find?_some h
  simpa using this

theorem mem_of_getElem?U {α : Type _} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    a ∈ l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem hi

/-! ## Resolution through expression operations -/

section Resolve

variable {E : Env md}

theorem crU_app {f a : Expr md} :
    (Expr.app f a).constsResolve E = true ↔ f.constsResolve E = true ∧ a.constsResolve E = true := by
  simp only [Expr.constsResolve, Bool.and_eq_true]

theorem crU_getAppFn {e : Expr md} (h : e.constsResolve E = true) :
    e.getAppFn.constsResolve E = true := by
  induction e with
  | app f a ihf _ => exact ihf (crU_app.mp h).1
  | _ => exact h

theorem crU_getAppArgs {e : Expr md} (h : e.constsResolve E = true) :
    ∀ a ∈ e.getAppArgs, a.constsResolve E = true := by
  induction e with
  | app f a ihf _ =>
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf (crU_app.mp h).1 x hx
    · exact (crU_app.mp h).2
  | _ => intro x hx; simp [Expr.getAppArgs] at hx

theorem crU_piResult {e : Expr md} (h : e.constsResolve E = true) :
    e.piResult.constsResolve E = true := by
  induction e with
  | forallE t b m _ ihb =>
    exact ihb (by simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact h.2)
  | _ => exact h

theorem crU_lowerBVars (k : Nat) (c : Nat) (e : Expr md) :
    (e.lowerBVars k c).constsResolve E = e.constsResolve E := by
  induction e generalizing c with
  | bvar i => simp only [Expr.lowerBVars]; split <;> rfl
  | _ => simp_all [Expr.lowerBVars, Expr.constsResolve]

theorem crU_instantiate1 {v : Expr md} (hv : v.constsResolve E = true) :
    ∀ (e : Expr md) (d : Nat), e.constsResolve E = true →
      (e.instantiate1 v d).constsResolve E = true := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | fvar idx ty _ => intro d h; exact h
  | sort u => intro d h; exact h
  | const n us => intro d h; exact h
  | lit l => intro d h; exact h
  | app f a ihf iha =>
    intro d h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨ihf d h.1, iha d h.2⟩
  | lam t b m iht ihb =>
    intro d h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | forallE t b m iht ihb =>
    intro d h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | letE t v' b m iht ihv ihb =>
    intro d h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht d h.1.1, ihv d h.1.2⟩, ihb (d + 1) h.2⟩
  | proj s i x ih =>
    intro d h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih d h.2⟩

theorem crU_instPisWith : ∀ (as : List (Expr md)) (e b : Expr md),
    (∀ a ∈ as, a.constsResolve E = true) → e.constsResolve E = true →
      instPisWith as e = some b → b.constsResolve E = true
  | [], e, b, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h
    exact he
  | a :: as, e, b, has, he, h => by
    cases e with
    | forallE t body m =>
      simp only [instPisWith] at h
      have hbody : body.constsResolve E = true := by
        simp only [Expr.constsResolve, Bool.and_eq_true] at he
        exact he.2
      exact crU_instPisWith as _ b (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (crU_instantiate1 (has a List.mem_cons_self) body 0 hbody) h
    | _ => simp [instPisWith] at h

theorem getAppFn_mkAppNU : ∀ (f : Expr md) (args : List (Expr md)),
    (Expr.mkAppN f args).getAppFn = f.getAppFn
  | _, [] => rfl
  | f, a :: as => by
    show (Expr.mkAppN (.app f a) as).getAppFn = f.getAppFn
    rw [getAppFn_mkAppNU]
    rfl

/-- The opened raw constructor bodies resolve once the raw constructor types and the
block parameters do. -/
theorem bodyResU_of {cs : List (ConstantVal md × Nat)} {params : List (Expr md)}
    (hty : ∀ c ∈ cs, c.1.type.constsResolve E = true)
    (hps : ∀ x ∈ params, x.constsResolve E = true) :
    ∀ c ∈ cs, ∀ b, instPisWith params c.1.type = some b → b.constsResolve E = true :=
  fun c hc b hb => crU_instPisWith params c.1.type b hps (hty c hc) hb

end Resolve

/-! ## Option / list helpers -/

theorem obind_someU {α β : Type _} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl, h⟩

theorem obind_some_eqU {α β : Type _} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem filterMap_congrU {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congrU (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem ite_congrU {α : Type _} {b c : Prop} [Decidable b] [Decidable c] {x y : α}
    (h : b ↔ c) : ite b x y = ite c x y := by
  by_cases hb : b
  · rw [if_pos hb, if_pos (h.mp hb)]
  · rw [if_neg hb, if_neg (fun hc => hb (h.mpr hc))]

theorem mapM_some_memU {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact absurd hy List.not_mem_nil
  | a :: l, r, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hfa, h⟩ := obind_someU h
    obtain ⟨bs, hl, h⟩ := obind_someU h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hfa⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_some_memU hl y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_some_congrU {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      (∀ x ∈ l, ∀ y, f x = some y → g x = some y) → l.mapM g = some r
  | [], r, h, _ => by
    simp only [List.mapM_nil] at h ⊢
    exact h
  | a :: l, r, h, hfg => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨b, hfa, h⟩ := obind_someU h
    obtain ⟨bs, hl, h⟩ := obind_someU h
    rw [hfg a List.mem_cons_self b hfa, obind_some_eqU,
      mapM_some_congrU hl (fun x hx => hfg x (List.mem_cons_of_mem _ hx)), obind_some_eqU]
    exact h

/-! ## The nested auxiliary scan and walk (`AuxClassesR`) -/

section Aux

variable {E XE : Env md}

theorem auxNestedOcc?_congrU (hV : ViewU E XE) (names : List (Key md)) {e : Expr md}
    (he : e.constsResolve E = true) :
    auxNestedOcc? XE.find? names e = auxNestedOcc? E.find? names e := by
  unfold auxNestedOcc?
  have hfnr := crU_getAppFn he
  cases hfn : e.getAppFn with
  | const I us =>
    have hI : (E.find? I).isSome = true := by
      rw [hfn] at hfnr
      simpa [Expr.constsResolve] using hfnr
    dsimp only
    rcases hV I hI with h | ⟨c, c', hf, hg, hc, hc'⟩
    · rw [h]
    · rw [hf, hg]
      cases c <;> cases c' <;> simp [thmProjU] at hc hc' <;> rfl
  | _ => rfl

theorem auxNestedScan_noneU (f : Key md → Option (ConstantInfo md)) (names : List (Key md))
    (e : Expr md) : auxNestedScan f names e none = none := by
  cases e <;> simp only [auxNestedScan]

theorem auxNestedScanList_noneU (f : Key md → Option (ConstantInfo md)) (names : List (Key md)) :
    ∀ (xs : List (Expr md)), auxNestedScanList f names xs none = none
  | [] => rfl
  | x :: xs => by
    simp only [auxNestedScanList, auxNestedScan_noneU]
    exact auxNestedScanList_noneU f names xs

theorem auxNestedScan_congrU (hV : ViewU E XE) (names : List (Key md)) :
    ∀ (e : Expr md), e.constsResolve E = true → ∀ (o : Option (List (AuxClassEntry md))),
      auxNestedScan XE.find? names e o = auxNestedScan E.find? names e o := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro he o
    cases o with
    | none => simp only [auxNestedScan]
    | some acc =>
      have h2 := crU_app.mp he
      simp only [auxNestedScan, auxNestedOcc?_congrU hV names he, ihg h2.1, iha h2.2]
  | lam t b m iht ihb =>
    intro he o
    cases o with
    | none => simp only [auxNestedScan]
    | some acc =>
      have h2 : t.constsResolve E = true ∧ b.constsResolve E = true := by
        simpa only [Expr.constsResolve, Bool.and_eq_true] using he
      simp only [auxNestedScan, iht h2.1, ihb h2.2]
  | forallE t b m iht ihb =>
    intro he o
    cases o with
    | none => simp only [auxNestedScan]
    | some acc =>
      have h2 : t.constsResolve E = true ∧ b.constsResolve E = true := by
        simpa only [Expr.constsResolve, Bool.and_eq_true] using he
      simp only [auxNestedScan, iht h2.1, ihb h2.2]
  | letE t v b m iht ihv ihb =>
    intro he o
    cases o with
    | none => simp only [auxNestedScan]
    | some acc =>
      have h2 : (t.constsResolve E = true ∧ v.constsResolve E = true) ∧
          b.constsResolve E = true := by
        simpa only [Expr.constsResolve, Bool.and_eq_true] using he
      simp only [auxNestedScan, iht h2.1.1, ihv h2.1.2, ihb h2.2]
  | proj s i x ih =>
    intro he o
    cases o with
    | none => simp only [auxNestedScan]
    | some acc =>
      have h2 : (E.find? s).isSome = true ∧ x.constsResolve E = true := by
        simpa only [Expr.constsResolve, Bool.and_eq_true] using he
      simp only [auxNestedScan, ih h2.2]
  | bvar i => intro _ o; cases o <;> simp only [auxNestedScan]
  | fvar i ty _ => intro _ o; cases o <;> simp only [auxNestedScan]
  | sort u => intro _ o; cases o <;> simp only [auxNestedScan]
  | const n us => intro _ o; cases o <;> simp only [auxNestedScan]
  | lit l => intro _ o; cases o <;> simp only [auxNestedScan]

theorem auxNestedScanList_congrU (hV : ViewU E XE) (names : List (Key md)) :
    ∀ (xs : List (Expr md)), (∀ x ∈ xs, x.constsResolve E = true) →
      ∀ (o : Option (List (AuxClassEntry md))),
        auxNestedScanList XE.find? names xs o = auxNestedScanList E.find? names xs o
  | [], _, _ => rfl
  | x :: xs, h, o => by
    simp only [auxNestedScanList]
    rw [auxNestedScan_congrU hV names x (h x List.mem_cons_self) o]
    exact auxNestedScanList_congrU hV names xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- Every parameter expression of every accumulated auxiliary entry resolves. -/
def EntResU (E : Env md) (acc : List (AuxClassEntry md)) : Prop :=
  ∀ x ∈ acc, ∀ d ∈ x.ds, d.constsResolve E = true

theorem auxAddMembers_entResU {ps : List (Expr md)} {us : List Level}
    (hps : ∀ d ∈ ps, d.constsResolve E = true) :
    ∀ (all : List (Key md)) (acc : List (AuxClassEntry md)), EntResU E acc →
      EntResU E (auxAddMembers ps us all acc)
  | [], _, h => h
  | _ :: rest, acc, h => by
    simp only [auxAddMembers]
    apply auxAddMembers_entResU hps rest
    split
    · exact h
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact hps

theorem auxNestedOcc?_psU {f : Key md → Option (ConstantInfo md)} {names : List (Key md)}
    {e : Expr md} {us : List Level} {ps : List (Expr md)} {all : List (Key md)}
    (h : auxNestedOcc? f names e = some (us, ps, all)) : ps = e.getAppArgs := by
  unfold auxNestedOcc? at h
  revert h
  cases e.getAppFn with
  | const I us' =>
    dsimp only
    intro h
    split at h
    · simp at h
    · revert h
      cases f I with
      | none => intro h; simp at h
      | some c =>
        cases c with
        | indInfo cv caps =>
          dsimp only
          intro h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact h.2.1.symm
          · simp at h
        | _ => intro h; simp at h
  | _ => intro h; simp at h

theorem auxNestedScan_entResU (f : Key md → Option (ConstantInfo md)) (names : List (Key md)) :
    ∀ (e : Expr md), e.constsResolve E = true → ∀ (acc acc' : List (AuxClassEntry md)),
      EntResU E acc → auxNestedScan f names e (some acc) = some acc' → EntResU E acc' := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro he acc acc' hacc h
    have h2 := crU_app.mp he
    simp only [auxNestedScan] at h
    split at h
    · revert h
      cases hocc : auxNestedOcc? f names (Expr.app g a) with
      | some r =>
        obtain ⟨us, ps, all⟩ := r
        intro h
        dsimp only at h
        split at h
        · cases h
          have hps := auxNestedOcc?_psU hocc
          exact auxAddMembers_entResU (fun d hd => crU_getAppArgs he d (hps ▸ hd)) all acc hacc
        · exact nomatch h
      | none =>
        intro h
        dsimp only at h
        revert h
        cases hg : auxNestedScan f names g (some acc) with
        | none => intro h; rw [auxNestedScan_noneU] at h; exact nomatch h
        | some acc1 => exact iha h2.2 acc1 acc' (ihg h2.1 acc acc1 hacc hg)
    · cases h; exact hacc
  | lam t b m iht ihb =>
    intro he acc acc' hacc h
    have h2 : t.constsResolve E = true ∧ b.constsResolve E = true := by
      simpa only [Expr.constsResolve, Bool.and_eq_true] using he
    simp only [auxNestedScan] at h
    split at h
    · revert h
      cases ht : auxNestedScan f names t (some acc) with
      | none => intro h; rw [auxNestedScan_noneU] at h; exact nomatch h
      | some acc1 => exact ihb h2.2 acc1 acc' (iht h2.1 acc acc1 hacc ht)
    · cases h; exact hacc
  | forallE t b m iht ihb =>
    intro he acc acc' hacc h
    have h2 : t.constsResolve E = true ∧ b.constsResolve E = true := by
      simpa only [Expr.constsResolve, Bool.and_eq_true] using he
    simp only [auxNestedScan] at h
    split at h
    · revert h
      cases ht : auxNestedScan f names t (some acc) with
      | none => intro h; rw [auxNestedScan_noneU] at h; exact nomatch h
      | some acc1 => exact ihb h2.2 acc1 acc' (iht h2.1 acc acc1 hacc ht)
    · cases h; exact hacc
  | letE t v b m iht ihv ihb =>
    intro he acc acc' hacc h
    have h2 : (t.constsResolve E = true ∧ v.constsResolve E = true) ∧
        b.constsResolve E = true := by
      simpa only [Expr.constsResolve, Bool.and_eq_true] using he
    simp only [auxNestedScan] at h
    split at h
    · revert h
      cases ht : auxNestedScan f names t (some acc) with
      | none =>
        intro h; rw [auxNestedScan_noneU, auxNestedScan_noneU] at h; exact nomatch h
      | some acc1 =>
        cases hv : auxNestedScan f names v (some acc1) with
        | none => intro h; rw [auxNestedScan_noneU] at h; exact nomatch h
        | some acc2 =>
          exact ihb h2.2 acc2 acc' (ihv h2.1.2 acc1 acc2 (iht h2.1.1 acc acc1 hacc ht) hv)
    · cases h; exact hacc
  | proj s i x ih =>
    intro he acc acc' hacc h
    have h2 : (E.find? s).isSome = true ∧ x.constsResolve E = true := by
      simpa only [Expr.constsResolve, Bool.and_eq_true] using he
    simp only [auxNestedScan] at h
    split at h
    · exact ih h2.2 acc acc' hacc h
    · cases h; exact hacc
  | bvar i => intro _ acc acc' hacc h; simp only [auxNestedScan] at h; cases h; exact hacc
  | fvar i ty _ => intro _ acc acc' hacc h; simp only [auxNestedScan] at h; cases h; exact hacc
  | sort u => intro _ acc acc' hacc h; simp only [auxNestedScan] at h; cases h; exact hacc
  | const n us => intro _ acc acc' hacc h; simp only [auxNestedScan] at h; cases h; exact hacc
  | lit l => intro _ acc acc' hacc h; simp only [auxNestedScan] at h; cases h; exact hacc

theorem auxNestedScanList_entResU (f : Key md → Option (ConstantInfo md))
    (names : List (Key md)) :
    ∀ (xs : List (Expr md)), (∀ x ∈ xs, x.constsResolve E = true) →
      ∀ (acc acc' : List (AuxClassEntry md)), EntResU E acc →
        auxNestedScanList f names xs (some acc) = some acc' → EntResU E acc'
  | [], _, acc, acc', hacc, h => by
    simp only [auxNestedScanList, Option.some.injEq] at h
    subst h
    exact hacc
  | x :: xs, hxs, acc, acc', hacc, h => by
    simp only [auxNestedScanList] at h
    revert h
    cases hx : auxNestedScan f names x (some acc) with
    | none => intro h; rw [auxNestedScanList_noneU] at h; exact nomatch h
    | some acc1 =>
      exact auxNestedScanList_entResU f names xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        acc1 acc' (auxNestedScan_entResU f names x (hxs x List.mem_cons_self) acc acc1 hacc hx)

theorem auxEntryCtorBodies_congrU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    {e : AuxClassEntry md} (he : ∀ d ∈ e.ds, d.constsResolve E = true)
    {bodies : List (Expr md)} (h : auxEntryCtorBodies E.find? e = some bodies) :
    auxEntryCtorBodies XE.find? e = some bodies ∧ ∀ b ∈ bodies, b.constsResolve E = true := by
  unfold auxEntryCtorBodies at h ⊢
  revert h
  cases hI : E.find? e.ind with
  | none => intro h; exact nomatch h
  | some ci =>
    cases ci with
    | indInfo cvI caps =>
      rw [hR.find_indInfo hx hI]
      dsimp only
      intro h
      refine ⟨mapM_some_congrU h ?_, ?_⟩
      · intro cn _ y hy
        try dsimp only at hy ⊢
        revert hy
        cases hc : E.find? cn with
        | none => intro hy; exact nomatch hy
        | some c =>
          cases c with
          | ctorInfo cvC a b => rw [hR.find_ctorInfo hx hc]; exact id
          | _ => intro hy; exact nomatch hy
      · intro b hb
        obtain ⟨cn, _, hcn⟩ := mapM_some_memU h b hb
        try dsimp only at hcn
        revert hcn
        cases hc : E.find? cn with
        | none => intro hy; exact nomatch hy
        | some c =>
          cases c with
          | ctorInfo cvC a b' =>
            intro hy
            exact crU_instPisWith e.ds _ b he
              (by rw [Ix.Kernel.Expr.constsResolve_instantiateLevelParams]; exact hctorRes hc) hy
          | _ => intro hy; exact nomatch hy
    | _ => intro h; exact nomatch h

theorem auxNestedWalk_congrU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    (hV : ViewU E XE)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    (names : List (Key md)) :
    ∀ (fuel i : Nat) (acc out : List (AuxClassEntry md)), EntResU E acc →
      auxNestedWalk E.find? names fuel i acc = some out →
        auxNestedWalk XE.find? names fuel i acc = some out
  | 0, _, _, _, _, h => by simp only [auxNestedWalk] at h; exact nomatch h
  | fuel + 1, i, acc, out, hacc, h => by
    simp only [auxNestedWalk] at h ⊢
    revert h
    cases hi : acc[i]? with
    | none => exact id
    | some e =>
      dsimp only
      cases hb : auxEntryCtorBodies E.find? e with
      | none => intro h; exact nomatch h
      | some bodies =>
        obtain ⟨hbX, hbr⟩ := auxEntryCtorBodies_congrU hR hx hctorRes
          (hacc e (mem_of_getElem?U hi)) hb
        rw [hbX]
        dsimp only
        rw [auxNestedScanList_congrU hV names bodies hbr]
        cases hs : auxNestedScanList E.find? names bodies (some acc) with
        | none => intro h; exact nomatch h
        | some acc' =>
          dsimp only
          exact auxNestedWalk_congrU hR hx hV hctorRes names fuel (i + 1) acc' out
            (auxNestedScanList_entResU _ names bodies hbr acc acc' hacc hs)

theorem AuxClassesR.weakenU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    (hV : ViewU E XE)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    {p : BlockShape md} {params : List (Expr md)} {auxList : List (AuxClassEntry md)}
    (hbody : ∀ c ∈ p.allCtors, ∀ b, instPisWith params c.1.type = some b →
      b.constsResolve E = true)
    (h : AuxClassesR E p params auxList) : AuxClassesR XE p params auxList := by
  obtain ⟨hlen, bodies, seed, hb, hs, hw⟩ := h
  have hbr : ∀ b ∈ bodies, b.constsResolve E = true := fun b hb' =>
    let ⟨c, hc, hcb⟩ := mapM_some_memU hb b hb'
    hbody c hc b hcb
  refine ⟨hlen, bodies, seed, hb, ?_, ?_⟩
  · rw [auxNestedScanList_congrU hV _ bodies hbr]
    exact hs
  · exact auxNestedWalk_congrU hR hx hV hctorRes _ _ 0 seed auxList
      (auxNestedScanList_entResU _ _ bodies hbr [] seed (fun _ hx' => nomatch hx') hs) hw

end Aux

/-! ## Class majors and the class read -/

section Classes

variable {E XE : Env md}

theorem nestCtorEntry_someU {C : Key md} {ci : ConstantInfo md}
    {x : ConstantVal md × Nat × Nat} (h : nestCtorEntry C ci = some x) :
    ∃ a b, ci = .ctorInfo x.1 a b := by
  cases ci with
  | ctorInfo cv nPc nF =>
    refine ⟨nPc, nF, ?_⟩
    have hx1 : x.1 = cv := by
      revert h
      unfold nestCtorEntry
      dsimp only
      cases cv.type.stripPis (nPc + nF) with
      | none => intro h; exact nomatch h
      | some q =>
        obtain ⟨_, body⟩ := q
        dsimp only
        cases body.getAppFn with
        | const n us =>
          dsimp only
          split
          · intro h
            simp only [Option.some.injEq] at h
            rw [← h]
          · intro h; exact nomatch h
        | _ => intro h; exact nomatch h
    rw [hx1]
  | _ => exact nomatch h

theorem targetCtorsOf_weakenU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    {I : Key md} {res : Nat × List (ConstantVal md × Nat)}
    (h : targetCtorsOf (mkFEnv E) I = some res) :
    targetCtorsOf (mkFEnv XE) I = some res := by
  unfold targetCtorsOf at h ⊢
  simp only [Ix.Kernel.mkFEnv_find?] at h ⊢
  cases hI : E.find? I with
  | none => rw [hI] at h; exact nomatch h
  | some c =>
    rw [hI] at h
    cases c with
    | indInfo cv caps =>
      rw [hR.find_indInfo hx hI]
      dsimp only at h ⊢
      cases hmap : caps.ctors.mapM (fun n => (E.find? n).bind (nestCtorEntry I)) with
      | none => rw [hmap] at h; exact nomatch h
      | some cs =>
        rw [hmap] at h
        rw [hR.mapM_ctorEntry hx I hmap]
        exact h
    | _ => exact nomatch h

theorem TargetMajorR.weakenU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs fvs : List (Expr md)} {mty : Expr md}
    {M : TargetMajor md} (h : TargetMajorR E p ctorsAs pfvs fvs mty M) :
    TargetMajorR XE p ctorsAs pfvs fvs mty M := by
  obtain ⟨I, us, hfn, hmem | ⟨hnone, hq, nPc, ctors, nIdx, sI, htc, h1, h2, hout, h3, hM⟩⟩ := h
  · exact ⟨I, us, hfn, Or.inl hmem⟩
  · obtain ⟨cvI, caps, ty, hI, rest⟩ := hout
    exact ⟨I, us, hfn, Or.inr ⟨hnone, hq, nPc, ctors, nIdx, sI,
      targetCtorsOf_weakenU hR hx htc, h1, h2,
      ⟨cvI, caps, ty, hR.find_indInfo hx hI, rest⟩, h3, hM⟩⟩

theorem targetCtorsOf_indU {I : Key md} {x : Nat × List (ConstantVal md × Nat)}
    (h : targetCtorsOf (mkFEnv E) I = some x) :
    ∃ cv caps, E.find? I = some (.indInfo cv caps) := by
  unfold targetCtorsOf at h
  simp only [Ix.Kernel.mkFEnv_find?] at h
  revert h
  cases hI : E.find? I with
  | none => intro h; exact nomatch h
  | some c =>
    cases c with
    | indInfo cv caps => intro _; exact ⟨cv, caps, rfl⟩
    | _ => intro h; exact nomatch h

private theorem mapM_mem_someU {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], _, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases hy
  | x :: xs, _, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases h1 : f x with
    | none => simp [h1] at h
    | some y0 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : xs.mapM f with
      | none => simp [h2] at h
      | some ys0 =>
        rw [h2] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy0
        · exact ⟨x, List.mem_cons_self, h1⟩
        · obtain ⟨x', hx', hfx'⟩ := mapM_mem_someU h2 y hy0
          exact ⟨x', List.mem_cons_of_mem x hx', hfx'⟩

theorem targetCtorsOf_foundU {I : Key md} {nPc : Nat} {ctors : List (ConstantVal md × Nat)}
    (h : targetCtorsOf (mkFEnv E) I = some (nPc, ctors)) :
    ∀ cA ∈ ctors, (E.find? cA.1.name).isSome = true := by
  intro cA hcA
  unfold targetCtorsOf at h
  simp only [Ix.Kernel.mkFEnv_find?] at h
  revert h
  cases hI : E.find? I with
  | none => intro h; exact nomatch h
  | some c =>
    cases c with
    | indInfo cv caps =>
      intro h
      dsimp only at h
      cases hmap : caps.ctors.mapM (fun n => (E.find? n).bind (nestCtorEntry I)) with
      | none => rw [hmap] at h; exact nomatch h
      | some cs =>
        rw [hmap] at h
        cases cs with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          cases hcA
        | cons x0 rest =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcA
          obtain ⟨n, _, hn⟩ := mapM_mem_someU hmap x hx
          revert hn
          cases hEn : E.find? n with
          | none => intro hn; exact nomatch hn
          | some ci =>
            intro hn
            obtain ⟨a, b, rfl⟩ := nestCtorEntry_someU hn
            have hname : x.1.name = n := find?_nameU hEn
            show (E.find? x.1.name).isSome = true
            rw [hname, hEn]
            rfl
    | _ => intro h; exact nomatch h

theorem contains_of_findIdx?U {l : List (Key md)} {I : Key md} {t : Nat}
    (h : l.findIdx? (· == I) = some t) : l.contains I = true := by
  have hs : (l.findIdx? (· == I)).isSome = true := by rw [h]; rfl
  rw [List.findIdx?_isSome] at hs
  obtain ⟨x, hx, hxI⟩ := List.any_eq_true.mp hs
  have hxe : x = I := by simpa using hxI
  subst hxe
  simpa using hx

theorem classNPcOf_congrU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    {p : BlockShape md} {I : Key md}
    (h : p.memberNames.contains I = true ∨ ∃ cv caps, E.find? I = some (.indInfo cv caps)) :
    classNPcOf p (mkFEnv XE) I = classNPcOf p (mkFEnv E) I := by
  unfold classNPcOf
  rcases h with h | ⟨cv, caps, hI⟩
  · simp only [h, if_true]
  · simp only [Ix.Kernel.mkFEnv_find?, hI, hR.find_indInfo hx hI]

theorem obind_pure_eqU {α β : Type _} (a : α) (f : α → Option β) : (pure a >>= f) = f a := rfl

theorem classReadSlots_congrU {nPc nPc' : Key md → Nat} {nP : Nat} :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Expr md) (slots : List (ClassSlot md)),
      classReadSlots nPc nP n motPos d e = some slots →
      (∀ k, ClassSlot.motive k ∈ slots → nPc' k.ind = nPc k.ind) →
      classReadSlots nPc' nP n motPos d e = some slots := by
  intro n
  induction n with
  | zero => intro motPos d e slots h _; simpa [classReadSlots] using h
  | succ n ih =>
    intro motPos d e slots h hk
    cases e with
    | forallE dom body bi =>
      simp only [classReadSlots] at h ⊢
      revert h
      cases hp : dom.piResult with
      | sort u =>
        dsimp only
        intro h
        obtain ⟨q, hq, h⟩ := obind_someU h
        rw [hq, obind_some_eqU]
        obtain ⟨mdom, z⟩ := q
        dsimp only at h ⊢
        revert h
        cases hf : mdom.getAppFn with
        | const I us =>
          dsimp only
          intro h
          rw [obind_pure_eqU] at h
          dsimp only at h
          obtain ⟨rest, hrest, h⟩ := obind_someU h
          cases h
          have hI : nPc' I = nPc I :=
            hk ⟨I, us, mdom.getAppArgs.take (nPc I)⟩ List.mem_cons_self
          rw [hI, obind_pure_eqU]
          dsimp only
          rw [ih _ _ _ rest hrest (fun k hm => hk k (List.mem_cons_of_mem _ hm)), obind_some_eqU]
          rfl
        | _ => intro h; exact nomatch h
      | _ =>
        dsimp only
        intro h
        obtain ⟨slot, hslot, h⟩ := obind_someU h
        rw [hslot, obind_some_eqU]
        obtain ⟨rest, hrest, h⟩ := obind_someU h
        cases h
        rw [ih _ _ _ rest hrest (fun k hm => hk k (List.mem_cons_of_mem _ hm)), obind_some_eqU]
        rfl
    | _ => simp [classReadSlots] at h

theorem classRead_congrU {nP : Nat} {nPc nPc' : Key md → Nat} {recs : List (RecShape md)}
    {rd : ClassRead md} (h : classRead nP nPc recs = some rd)
    (hk : ∀ k ∈ rd.classes, nPc' k.ind = nPc k.ind) : classRead nP nPc' recs = some rd := by
  unfold classRead at h ⊢
  obtain ⟨rc0, hrc0, h⟩ := obind_someU h
  rw [hrc0, obind_some_eqU]
  dsimp only at h ⊢
  split at h
  · exact nomatch h
  · rename_i hlt
    rw [if_neg hlt]
    try dsimp only at h ⊢
    obtain ⟨pr, hpr, h⟩ := obind_someU h
    obtain ⟨fvs, body⟩ := pr
    try dsimp only at h
    obtain ⟨slots, hs, h⟩ := obind_someU h
    try dsimp only at h
    obtain ⟨recCls, hrc, h⟩ := obind_someU h
    cases h
    have hk' : ∀ k, ClassSlot.motive k ∈ slots → nPc' k.ind = nPc k.ind :=
      fun k hm => hk k (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
    rw [hpr, obind_some_eqU]
    try dsimp only
    rw [classReadSlots_congrU _ _ _ _ slots hs hk', obind_some_eqU]
    try dsimp only
    rw [hrc, obind_some_eqU]
    rfl

theorem classes_nPc_eqU {R : Env md → Env md → Prop} (hR : EnvRelU R) (hx : R E XE)
    {J : Judgements md} {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)}
    (h : ClassesRunJ J E p params ctorsAs rd Ms auxList) :
    ∀ k ∈ rd.classes, classNPcOf p (mkFEnv XE) k.ind = classNPcOf p (mkFEnv E) k.ind := by
  intro k hk
  obtain ⟨c, hc, hck⟩ := List.getElem_of_mem hk
  have hcM : c < Ms.length := by rw [h.majors_len]; exact hc
  obtain ⟨key', hkj, htm, _⟩ := h.majors_ok c k Ms[c]
    (by rw [List.getElem?_eq_getElem hc, hck]) (List.getElem?_eq_getElem hcM)
  have hind : key'.ind = k.ind := hkj.2.2.1
  obtain ⟨I, us, hfn, hmem | ⟨_, _, nPc, ctors, _, _, htc, _⟩⟩ := htm
  · obtain ⟨t, _, _, hidx, _⟩ := hmem
    have heq : Expr.const key'.ind key'.lvls = Expr.const I us := by
      rw [← hfn, getAppFn_mkAppNU]
      rfl
    injection heq with hI _
    rw [← hind, hI]
    exact classNPcOf_congrU hR hx (Or.inl (contains_of_findIdx?U hidx))
  · have heq : Expr.const key'.ind key'.lvls = Expr.const I us := by
      rw [← hfn, getAppFn_mkAppNU]
      rfl
    injection heq with hI _
    rw [← hind, hI]
    obtain ⟨cv, caps, hfI⟩ := targetCtorsOf_indU htc
    exact classNPcOf_congrU hR hx (Or.inr ⟨cv, caps, hfI⟩)

end Classes

/-! ## Judgement-level pieces of the recursor stage -/

section Stage

variable {R : Env md → Env md → Prop} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop}

private theorem fa2U {α β : Type} {P Q : α → β → Prop} (hPQ : ∀ a b, P a b → Q a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ P l₁ l₂ → Forall₂ Q l₁ l₂
  | [], [], .nil => .nil
  | _, _, .cons hr hrest => .cons (hPQ _ _ hr) (fa2U hPQ hrest)

theorem ClassMatchJ.weakenU (hJ : JudgeRelU R J W) {env Xenv : Env md} (hx : R env Xenv)
    {p : BlockShape md} {formerTys pfvs : List (Expr md)} {lvls₁ : List Level}
    {ds₁ : List (Expr md)} {lvls₂ : List Level} {ds₂ : List (Expr md)}
    (h : ClassMatchJ J env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂) :
    ClassMatchJ J Xenv p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ :=
  ⟨h.1, fa2U (fun _ _ hd => hJ.defeq hx hd) h.2⟩

theorem ClassKeyJ.weakenU (hJ : JudgeRelU R J W) {env Xenv : Env md} (hx : R env Xenv)
    {nP : Nat} {params : List (Expr md)} {k k' : ClassKey md}
    (h : ClassKeyJ J env nP params k k') : ClassKeyJ J Xenv nP params k k' :=
  ⟨h.1, fa2U (fun _ _ ha => hJ.annot hx ha) h.2.1, h.2.2⟩

theorem TargetPinsJ.weakenU (hJ : JudgeRelU R J W) {env Xenv : Env md} (hx : R env Xenv)
    {rP : Nat} {M : TargetMajor md} (h : TargetPinsJ J env rP M) : TargetPinsJ J Xenv rP M :=
  fun hn =>
    let ⟨h1, t, h2⟩ := h hn
    ⟨fun x hx' => let ⟨t', ht⟩ := h1 x hx'; ⟨t', hJ.infer hx ht⟩, t, hJ.infer hx h2⟩

theorem K53J.weakenU (hJ : JudgeRelU R J W) {env Xenv : Env md} (hx : R env Xenv)
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {Ms : List (TargetMajor md)} {Mc : TargetMajor md} {tele : List (Expr md × Ix.Kernel.BinderMeta)}
    {majDom f : Expr md}
    (h : K53J J env p formerTys tbl Ms Mc tele majDom f) :
    K53J J Xenv p formerTys tbl Ms Mc tele majDom f :=
  let ⟨tw, lw, I', us', I, us, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨tw, lw, I', us', I, us, h1, h2, h3, h4, h5, h6.weakenU hJ hx, h7⟩

theorem FieldsAgreeJ.weakenU (hJ : JudgeRelU R J W) {env Xenv : Env md} (hx : R env Xenv)
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {Ms : List (TargetMajor md)} {fvs : List (Expr md)} {E : List (NestCtorNf md)}
    {kinds : List Ix.Kernel.ClassField}
    (h : FieldsAgreeJ J env p formerTys tbl Ms fvs E kinds) :
    FieldsAgreeJ J Xenv p formerTys tbl Ms fvs E kinds := fun i t tl hk =>
  let ⟨hl, hE⟩ := h i t tl hk
  ⟨hl, fun e he => let ⟨ws, hws, hk53⟩ := hE e he; ⟨ws, hws, hk53.weakenU hJ hx⟩⟩

theorem ClassCtorJ.weakenU (hJ : JudgeRelU R J W) {env Xenv : Env md} (hx : R env Xenv)
    {p : BlockShape md} {params : List (Expr md)} {auxList : List (AuxClassEntry md)}
    {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {c : Nat} {cA : ConstantVal md × Nat} {x : ClassCtor md}
    (h : ClassCtorJ J env p params auxList formerTys tbl rd Ms c cA x) :
    ClassCtorJ J Xenv p params auxList formerTys tbl rd Ms c cA x :=
  let ⟨s, ihs, e0, rest, fvs, body, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ⟨s, ihs, e0, rest, fvs, body, h1, h2, h3, h4, h5, h6, h7.weakenU hJ hx, h8, h9⟩

theorem ClassFormerTyR.weakenU (hR : EnvRelU R) {env Xenv : Env md} (hx : R env Xenv)
    {cvTas : List (ConstantVal md)} {M : TargetMajor md} {fT : Expr md}
    (h : ClassFormerTyR env cvTas M fT) : ClassFormerTyR Xenv cvTas M fT := by
  rcases h with h | ⟨hm, cv, caps, hf, hfT⟩
  · exact Or.inl h
  · exact Or.inr ⟨hm, cv, caps, hR.find_indInfo hx hf, hfT⟩

theorem RecTyJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {env Xenv : Env md}
    (hx : R env Xenv) {g : ClassGen md} {k : Nat} {rc : RecShape md} {cvRi : ConstantVal md}
    {c : Nat} {cvG : ConstantVal md} (hf : Xenv.find? rc.cvR.name = none)
    (h : RecTyJ J env g k rc cvRi c cvG) : RecTyJ J Xenv g k rc cvRi c cvG :=
  let ⟨h1, h2, h3, gty, h4, h5, h6, h7, h8⟩ := h
  ⟨h1, h2, h3, gty, h4, h5.weakenU hR hJ hx hf, h6, h7, hJ.defeq hx h8⟩

theorem GenRuleJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {env Xenv envR XenvR : Env md}
    (hx : R env Xenv) (hxR : R envR XenvR) {g : ClassGen md} {recOf : Nat → Option (Key md)}
    {cvG : ConstantVal md} {c : Nat} {x : ClassCtor md} {rhs : Expr md}
    (h : GenRuleJ J env envR g recOf cvG c x rhs) : GenRuleJ J Xenv XenvR g recOf cvG c x rhs :=
  let ⟨gen, h1, h2, h3, h4, h5, h6, h7, ⟨ty, h8⟩, ⟨rbs, rbody, h9, h10, h11⟩, h12⟩ := h
  ⟨gen, h1, h2, h3, hJ.annot hxR h4, h5, h6, hR.constsResolve hxR h7, ⟨ty, hJ.infer hxR h8⟩,
    ⟨rbs, rbody, h9, (fun b hb => hR.constsResolve hx (h10 b hb)), h11⟩, h12⟩

theorem RuleAgreeJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {envR XenvR : Env md}
    (hxR : R envR XenvR) {lps : List LevelParam} {s gen : Expr md}
    (h : RuleAgreeJ J envR lps s gen) : RuleAgreeJ J XenvR lps s gen := by
  rcases h with h | ⟨h1, h2, h3, sA, st, gt, h4, h5, h6, h7, h8, h9, h10⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, sA, st, gt, hJ.annot hxR h4, h5, hR.constsResolve hxR h6,
      hJ.infer hxR h7, hJ.infer hxR h8, hJ.defeq hxR h9, hJ.defeq hxR h10⟩

theorem EnvRelU.consBlockRecsBareU (hR : EnvRelU R) (p : BlockShape md) :
    ∀ (m : Nat) (L : List (ConstantVal md × Nat)) {E XE : Env md}, R E XE →
      R (consBlockRecsBare p m L E) (consBlockRecsBare p m L XE)
  | _, [], _, _, hx => hx
  | m, (_, _) :: rest, _, _, hx =>
    EnvRelU.consBlockRecsBareU hR p (m + 1) rest (hR.cons hx (fun _ _ h => nomatch h))

theorem ClassesRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) (hV : ViewU E XE)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    {p : BlockShape md} {params : List (Expr md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)}
    (hbody : ∀ c ∈ p.allCtors, ∀ b, instPisWith params c.1.type = some b →
      b.constsResolve E = true)
    (h : ClassesRunJ J E p params ctorsAs rd Ms auxList) :
    ClassesRunJ J XE p params ctorsAs rd Ms auxList where
  read_ok := classRead_congrU h.read_ok (classes_nPc_eqU hR hx h)
  majors_len := h.majors_len
  majors_ok := fun c key M hk hM =>
    let ⟨key', hkj, htm, hpin⟩ := h.majors_ok c key M hk hM
    ⟨key', hkj.weakenU hJ hx, htm.weakenU hR hx, hpin.weakenU hJ hx⟩
  members_ok := h.members_ok
  aux_none := h.aux_none
  aux_ok := h.aux_ok.weakenU hR hx hV hctorRes hbody
  aux_match := h.aux_match
  aux_mates_agree := h.aux_mates_agree
  recs_one := h.recs_one

theorem GenRecRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {C XC : Env md}
    (hx : R C XC) {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {tbl : List (NestCtorNf md)} {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {auxList : List (AuxClassEntry md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)} {g : ClassGen md} {cvGs cvRis : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hxR : R (genRecEnvR p g.cls cvGs rd.recCls C) (genRecEnvR p g.cls cvGs rd.recCls XC))
    (hfr : ∀ rc ∈ p.recs, (C.find? rc.cvR.name).isNone = true → XC.find? rc.cvR.name = none)
    (h : GenRecRunJ J C p nestedBit sub params tbl rd Ms auxList cvTas block g cvGs cvRis out) :
    GenRecRunJ J XC p nestedBit sub params tbl rd Ms auxList cvTas block g cvGs cvRis out where
  lps_ok := h.lps_ok
  names_unreserved := h.names_unreserved
  names_nodup := h.names_nodup
  split_ok := h.split_ok
  cvRis_len := h.cvRis_len
  cvRis_ok := fun i rc cvRi h1 h2 =>
    have hc := h.cvRis_ok i rc cvRi h1 h2
    hc.weakenU hR hJ hx (hfr rc (mem_of_getElem?U h1) (let ⟨_, hr, _⟩ := hc; hr.1))
  k_pos := h.k_pos
  elim_gate := h.elim_gate
  cls_len := h.cls_len
  cls_ok := fun c M M' h1 h2 =>
    let ⟨heq, hall, hseed⟩ := h.cls_ok c M M' h1 h2
    ⟨heq, (fun e he => let ⟨a, b, cm⟩ := hall e he; ⟨a, b, cm.weakenU hJ hx⟩), hseed⟩
  ctors_len := h.ctors_len
  ctors_ok := fun c M xs h1 h2 =>
    let ⟨hl, hall⟩ := h.ctors_ok c M xs h1 h2
    ⟨hl, fun j cA x h3 h4 => (hall j cA x h3 h4).weakenU hJ hx⟩
  minors_count := h.minors_count
  formerTys_len := h.formerTys_len
  formerTys_ok := fun c M fT h1 h2 => (h.formerTys_ok c M fT h1 h2).weakenU hR hx
  g_nP := h.g_nP
  g_params := h.g_params
  g_slots := h.g_slots
  g_elim := h.g_elim
  pre_ok := h.pre_ok
  cvGs_len := h.cvGs_len
  recCls_len := h.recCls_len
  recTys_ok := fun i rc cvRi c cvG h1 h2 h3 h4 =>
    have hr := h.recTys_ok i rc cvRi c cvG h1 h2 h3 h4
    hr.weakenU hR hJ hx (hfr rc (mem_of_getElem?U h1)
      (let ⟨_, _, _, _, _, ⟨_, hrun, _⟩, _, _, _⟩ := hr; hrun.1))
  out_len := h.out_len
  out_ok := fun i cvG c entry h1 h2 h3 =>
    let ⟨e1, e2, e3, hall⟩ := h.out_ok i cvG c entry h1 h2 h3
    ⟨e1, e2, e3, fun j x rhs h4 h5 => (hall j x rhs h4 h5).weakenU hR hJ hx hxR⟩

theorem StreamRecsRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {envR XenvR : Env md}
    (hxR : R envR XenvR) {p : BlockShape md} {auxCount : Nat} {recs : List (RecShape md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : StreamRecsRunJ J envR p auxCount recs out) : StreamRecsRunJ J XenvR p auxCount recs out where
  len_eq := h.len_eq
  recs_ok := fun i rc entry h1 h2 =>
    let ⟨l1, l2, hk, hall⟩ := h.recs_ok i rc entry h1 h2
    ⟨l1, l2, hk, fun j rl cA gen h3 h4 h5 =>
      let ⟨a, b, c⟩ := hall j rl cA gen h3 h4 h5
      ⟨a, b, c.weakenU hR hJ hxR⟩⟩

/-! ## The constructor environment as a list extension -/

theorem cbc_shapeU (nP : Nat) (css : List (List (ConstantVal md × Nat))) (E : Env md) :
    consBlockCtors nP css E = ⟨(consBlockCtors nP css ⟨[]⟩).consts ++ E.consts⟩ := by
  rw [← consBlockCtors_consts]

theorem mem_cbcU (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))) (L : List (ConstantInfo md)) (x : ConstantInfo md),
      x ∈ (consBlockCtors nP css ⟨L⟩).consts ↔
        x ∈ L ∨ ∃ cs ∈ css, ∃ c ∈ cs, x = .ctorInfo c.1 nP c.2
  | [], L, x => by simp [consBlockCtors]
  | cs :: rest, L, x => by
    show x ∈ (consBlockCtors nP rest (consSumCtors nP cs ⟨L⟩)).consts ↔ _
    rw [consSumCtors_eq_append, mem_cbcU nP rest]
    simp only [sumCtorInfos, List.mem_append, List.mem_reverse, List.mem_map, List.mem_cons]
    constructor
    · rintro ((⟨c, hc, rfl⟩ | hL) | ⟨cs', hcs', c, hc, rfl⟩)
      · exact Or.inr ⟨cs, Or.inl rfl, c, hc, rfl⟩
      · exact Or.inl hL
      · exact Or.inr ⟨cs', Or.inr hcs', c, hc, rfl⟩
    · rintro (hL | ⟨cs', (rfl | hcs'), c, hc, rfl⟩)
      · exact Or.inl (Or.inr hL)
      · exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
      · exact Or.inr ⟨cs', hcs', c, hc, rfl⟩

theorem find?_cbc_noneU {nP : Nat} {css : List (List (ConstantVal md × Nat))} {E XE : Env md}
    {k : Key md} (hC : (consBlockCtors nP css E).find? k = none) (hX : XE.find? k = none) :
    (consBlockCtors nP css XE).find? k = none := by
  rw [cbc_shapeU] at hC ⊢
  exact find?_append_noneU hC hX

theorem isSome_cbcU {nP : Nat} {css : List (List (ConstantVal md × Nat))} {E : Env md}
    {k : Key md} (h : (E.find? k).isSome = true) :
    ((consBlockCtors nP css E).find? k).isSome = true := by
  rw [cbc_shapeU]
  exact isSome_appendU h

theorem found_cbcU {nP : Nat} {css : List (List (ConstantVal md × Nat))} {E : Env md}
    {cs : List (ConstantVal md × Nat)} (hcs : cs ∈ css) {c : ConstantVal md × Nat} (hc : c ∈ cs) :
    ((consBlockCtors nP css E).find? c.1.name).isSome = true := by
  rw [cbc_shapeU, find?_append_eqU]
  have hmem : ConstantInfo.ctorInfo c.1 nP c.2 ∈ (consBlockCtors nP css ⟨[]⟩).consts :=
    (mem_cbcU nP css [] _).mpr (Or.inr ⟨cs, hcs, c, hc, rfl⟩)
  have hfind : (List.find? (·.name == c.1.name) (consBlockCtors nP css ⟨[]⟩).consts).isSome =
      true := List.find?_isSome.mpr ⟨_, hmem, beq_self_eq_true _⟩
  cases hL : List.find? (·.name == c.1.name) (consBlockCtors nP css ⟨[]⟩).consts with
  | none => rw [hL] at hfind; exact nomatch hfind
  | some _ => rfl

/-! ## The bundled recursor stage -/

/-- **Recursor-stage weakening**: the uniform installer's recursor stage transports
from `E` to `XE` along `R`. -/
theorem UniformRecsRunJ.weakenU (hR : EnvRelU R) (hJ : JudgeRelU R J W) {E XE : Env md}
    (hx : R E XE) (hT : ThmProjStableU E XE)
    {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {tbl : List (NestCtorNf md)}
    {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)} {g : ClassGen md}
    {cvGs cvRis : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hrecs : ∀ rc ∈ p.recs, XE.find? rc.cvR.name = none)
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    (hbody : ∀ c ∈ p.allCtors, ∀ b, instPisWith params c.1.type = some b →
      b.constsResolve E = true)
    (h : UniformRecsRunJ J E p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
      cvGs cvRis out) :
    UniformRecsRunJ J XE p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
      cvGs cvRis out :=
  have hxC : R (consBlockCtors p.nP ctorsAs E) (consBlockCtors p.nP ctorsAs XE) :=
    hR.consBlockCtors p.nP hx
  have hxR : R (genRecEnvR p g.cls cvGs rd.recCls (consBlockCtors p.nP ctorsAs E))
      (genRecEnvR p g.cls cvGs rd.recCls (consBlockCtors p.nP ctorsAs XE)) :=
    hR.consBlockRecsBareU p 0 _ hxC
  { classes := h.classes.weakenU hR hJ hx (viewU_of hR hx hT) hctorRes hbody
    gen := h.gen.weakenU hR hJ hxC hxR (fun rc hrc hnone =>
      find?_cbc_noneU (Option.isNone_iff_eq_none.mp hnone) (hrecs rc hrc))
    stream := h.stream.weakenU hR hJ hxR }

end Stage

/-! ## Stored recursors (`consBlockRecsT` / `tgtStoredRules`) -/

section Stored

/-- The recursor records `consBlockRecsT` conses, newest first. -/
def recsTU (find? : Key md → Option (ConstantInfo md)) (resolves : Expr md → Bool)
    (p : BlockShape md) :
    Nat → List (ConstantVal md × TargetMajor md × List (Expr md)) → List (ConstantInfo md)
  | _, [] => []
  | m, (cv, M, rhss) :: rest => recsTU find? resolves p (m + 1) rest ++
      [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules find? resolves cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)]

theorem consBlockRecsT_eqU (f : Key md → Option (ConstantInfo md)) (r : Expr md → Bool)
    (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      consBlockRecsT f r p m out env = ⟨recsTU f r p m out ++ env.consts⟩
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, env => by
    show consBlockRecsT f r p (m + 1) rest ⟨_ :: env.consts⟩ = _
    rw [consBlockRecsT_eqU f r p (m + 1) rest]
    simp [recsTU]

theorem recsTU_congrU {f g : Key md → Option (ConstantInfo md)} {r₁ r₂ : Expr md → Bool}
    {p : BlockShape md} :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      (∀ e ∈ out, ∀ mI rP, tgtStoredRules g r₂ e.1 mI rP e.2.1 e.2.2 =
        tgtStoredRules f r₁ e.1 mI rP e.2.1 e.2.2) →
      recsTU g r₂ p m out = recsTU f r₁ p m out
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, h => by
    simp only [recsTU]
    rw [recsTU_congrU (m + 1) rest (fun e he => h e (List.mem_cons_of_mem _ he)),
      h (cv, M, rhss) List.mem_cons_self]

theorem sumRules_congrU {f g : Key md → Option (ConstantInfo md)} {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      (∀ c ∈ cs, recRuleKOf g c.1.name = recRuleKOf f c.1.name ∧
        recRuleEtaOf g recName c.1.name = recRuleEtaOf f recName c.1.name) →
      sumRules g recName nP mI rP recTy cs rhss = sumRules f recName nP mI rP recTy cs rhss
  | [], rhss, _ => by cases rhss <;> rfl
  | _ :: _, [], _ => rfl
  | c :: cs, rhs :: rhss, h => by
    simp only [sumRules, recRuleBits]
    rw [(h c List.mem_cons_self).1, (h c List.mem_cons_self).2,
      sumRules_congrU cs rhss (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]

theorem tgtStoredRules_congrU {f g : Key md → Option (ConstantInfo md)} {r₁ r₂ : Expr md → Bool}
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    (hK : ∀ c ∈ M.ctors, recRuleKOf g c.1.name = recRuleKOf f c.1.name)
    (hEta : ∀ c ∈ M.ctors, recRuleEtaOf g cv.name c.1.name = recRuleEtaOf f cv.name c.1.name)
    (hfire : nestedRuleSyn r₂ cv.levelParams cv.type mI rP M.nPc =
      nestedRuleSyn r₁ cv.levelParams cv.type mI rP M.nPc) :
    tgtStoredRules g r₂ cv mI rP M rhss = tgtStoredRules f r₁ cv mI rP M rhss := by
  have hs : sumRules g cv.name M.nPc mI rP cv.type M.ctors rhss =
      sumRules f cv.name M.nPc mI rP cv.type M.ctors rhss :=
    sumRules_congrU M.ctors rhss (fun c hc => ⟨hK c hc, hEta c hc⟩)
  unfold tgtStoredRules auxRuleFireR
  rw [hs, hfire]

theorem nestedRuleSyn_congrU {C XC : Env md}
    (hmono : ∀ e : Expr md, e.constsResolve C = true → e.constsResolve XC = true)
    {lps : List LevelParam} {tyA : Expr md} {mI rP cnP : Nat}
    (hty : tyA.constsResolve C = true) :
    nestedRuleSyn (·.constsResolve XC) lps tyA mI rP cnP =
      nestedRuleSyn (·.constsResolve C) lps tyA mI rP cnP := by
  unfold nestedRuleSyn
  by_cases hle : rP ≤ mI
  · rw [if_pos hle, if_pos hle]
    cases hs : tyA.stripPis mI with
    | none => rfl
    | some pr =>
      obtain ⟨bs, body⟩ := pr
      have hbody := (Ix.Kernel.Expr.constsResolve_stripPis mI hs hty).2
      cases body with
      | forallE dom b m =>
        have hdom : dom.constsResolve C = true := by
          simp only [Expr.constsResolve, Bool.and_eq_true] at hbody
          exact hbody.1
        dsimp only
        cases hfn : dom.getAppFn with
        | const D lvls =>
          dsimp only
          have hpins : ∀ q ∈ (dom.getAppArgs.take cnP).map (Expr.lowerBVars (mI - rP) 0),
              q.constsResolve C = true := by
            intro q hq
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
            rw [crU_lowerBVars]
            exact crU_getAppArgs hdom a (List.mem_of_mem_take ha)
          refine ite_congrU ?_
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩
            refine ⟨h1, h2, h3, ?_, h5⟩
            rw [List.all_eq_true] at h4 ⊢
            intro q hq
            have hq4 := h4 q hq
            simp only [Bool.and_eq_true] at hq4 ⊢
            exact ⟨⟨hq4.1.1, hpins q hq⟩, hq4.2⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩
            refine ⟨h1, h2, h3, ?_, h5⟩
            rw [List.all_eq_true] at h4 ⊢
            intro q hq
            have hq4 := h4 q hq
            simp only [Bool.and_eq_true] at hq4 ⊢
            exact ⟨⟨hq4.1.1, hmono q (hpins q hq)⟩, hq4.2⟩
        | _ => rfl
      | _ => rfl
  · rw [if_neg hle, if_neg hle]

theorem recRuleKOf_congrU {C XC : Env md} (hV : ViewU C XC)
    (hct : ∀ {k : Key md} {cvj : ConstantVal md} {a b : Nat},
      C.find? k = some (.ctorInfo cvj a b) → cvj.type.constsResolve C = true)
    {k : Key md} (hk : (C.find? k).isSome = true) :
    recRuleKOf XC.find? k = recRuleKOf C.find? k := by
  unfold recRuleKOf
  rcases hV k hk with h | ⟨c, c', hf, hg, hc, hc'⟩
  · rw [h]
    cases hck : C.find? k with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo cvj nPc cnF =>
        have hres := crU_getAppFn (crU_piResult (hct hck))
        dsimp only
        cases hT : cvj.type.piResult.getAppFn with
        | const T us =>
          have hTs : (C.find? T).isSome = true := by
            rw [hT] at hres
            simpa [Expr.constsResolve] using hres
          dsimp only
          rcases hV T hTs with h2 | ⟨d, d', hf2, hg2, hd, hd'⟩
          · rw [h2]
          · rw [hf2, hg2]
            cases d <;> cases d' <;> simp [thmProjU] at hd hd' <;> rfl
        | _ => rfl
      | _ => rfl
  · rw [hf, hg]
    cases c <;> cases c' <;> simp [thmProjU] at hc hc' <;> rfl

theorem recRuleEtaOf_congrU {C XC : Env md} (hV : ViewU C XC)
    (hct : ∀ {k : Key md} {cvj : ConstantVal md} {a b : Nat},
      C.find? k = some (.ctorInfo cvj a b) → cvj.type.constsResolve C = true)
    (recName : Key md) {k : Key md} (hk : (C.find? k).isSome = true) :
    recRuleEtaOf XC.find? recName k = recRuleEtaOf C.find? recName k := by
  unfold recRuleEtaOf
  rcases hV k hk with h | ⟨c, c', hf, hg, hc, hc'⟩
  · rw [h]
    cases hck : C.find? k with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo cvj nPc cnF =>
        have hres := crU_getAppFn (crU_piResult (hct hck))
        dsimp only
        cases hT : cvj.type.piResult.getAppFn with
        | const T us =>
          have hTs : (C.find? T).isSome = true := by
            rw [hT] at hres
            simpa [Expr.constsResolve] using hres
          dsimp only
          rcases hV T hTs with h2 | ⟨d, d', hf2, hg2, hd, hd'⟩
          · rw [h2]
          · rw [hf2, hg2]
            cases d <;> cases d' <;> simp [thmProjU] at hd hd' <;> rfl
        | _ => rfl
      | _ => rfl
  · rw [hf, hg]
    cases c <;> cases c' <;> simp [thmProjU] at hc hc' <;> rfl

/-- Stored-rule invariance from the abstract facts the record supplies. -/
theorem recsTU_congr_ofU {C XC : Env md} (hV : ViewU C XC)
    (hct : ∀ {k : Key md} {cvj : ConstantVal md} {a b : Nat},
      C.find? k = some (.ctorInfo cvj a b) → cvj.type.constsResolve C = true)
    {p : BlockShape md} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hout : ∀ e ∈ out, e.1.type.constsResolve C = true ∧
      ∀ cA ∈ e.2.1.ctors, (C.find? cA.1.name).isSome = true) :
    recsTU XC.find? (·.constsResolve XC) p 0 out = recsTU C.find? (·.constsResolve C) p 0 out :=
  have hmono : ∀ e : Expr md, e.constsResolve C = true → e.constsResolve XC = true :=
    fun _ he => Ix.Kernel.Expr.constsResolve_of_find (fun _ hn => hV.isSome hn) he
  recsTU_congrU 0 out (fun e he _ _ =>
    tgtStoredRules_congrU
      (fun c hc => recRuleKOf_congrU hV hct ((hout e he).2 c hc))
      (fun c hc => recRuleEtaOf_congrU hV hct _ ((hout e he).2 c hc))
      (nestedRuleSyn_congrU hmono (hout e he).1))

theorem TargetMajorR.ctors_foundU {E : Env md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs fvs : List (Expr md)} {mty : Expr md}
    {M : TargetMajor md} (h : TargetMajorR E p ctorsAs pfvs fvs mty M) :
    ∀ cA ∈ M.ctors, ((consBlockCtors p.nP ctorsAs E).find? cA.1.name).isSome = true := by
  intro cA hcA
  obtain ⟨I, us, _, ⟨t, ms, ctorsA, _, _, hctA, _, hM⟩ | ⟨_, _, nPc, ctors, _, _, htc, _, _, _, _, hM⟩⟩ := h
  · subst hM
    exact found_cbcU (mem_of_getElem?U hctA) hcA
  · subst hM
    exact isSome_cbcU (targetCtorsOf_foundU htc cA hcA)

variable {J : Judgements md}

/-- **Stored recursors are invariant**: the recursor records `consBlockRecsT` conses
onto the constructor environment are the same over `E` and over `XE`. -/
theorem UniformRecsRunJ.recsTU_eqU {R : Env md → Env md → Prop} (hR : EnvRelU R) {E XE : Env md}
    (hx : R E XE) (hT : ThmProjStableU E XE)
    {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {tbl : List (NestCtorNf md)}
    {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)} {g : ClassGen md}
    {cvGs cvRis : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    (hctorsAs : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.constsResolve E = true)
    (h : UniformRecsRunJ J E p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
      cvGs cvRis out) :
    recsTU (consBlockCtors p.nP ctorsAs XE).find?
        (·.constsResolve (consBlockCtors p.nP ctorsAs XE)) p 0 out =
      recsTU (consBlockCtors p.nP ctorsAs E).find?
        (·.constsResolve (consBlockCtors p.nP ctorsAs E)) p 0 out := by
  have hVC : ViewU (consBlockCtors p.nP ctorsAs E) (consBlockCtors p.nP ctorsAs XE) := by
    rw [cbc_shapeU p.nP ctorsAs E, cbc_shapeU p.nP ctorsAs XE]
    exact (viewU_of hR hx hT).append _
  have hmonoEC : ∀ e : Expr md, e.constsResolve E = true →
      e.constsResolve (consBlockCtors p.nP ctorsAs E) = true :=
    fun _ he => Ix.Kernel.Expr.constsResolve_of_find (fun _ hn => isSome_cbcU hn) he
  refine recsTU_congr_ofU hVC ?_ ?_
  · intro k cvj a b hk
    rw [cbc_shapeU p.nP ctorsAs E, find?_append_eqU] at hk
    revert hk
    cases hL : List.find? (·.name == k) (consBlockCtors p.nP ctorsAs ⟨[]⟩).consts with
    | some x =>
      intro hk
      cases hk
      have hmem := List.mem_of_find?_eq_some hL
      rcases (mem_cbcU p.nP ctorsAs [] _).mp hmem with hnil | ⟨cs, hcs, c, hc, heq⟩
      · cases hnil
      · injection heq with h1
        subst h1
        exact hmonoEC _ (hctorsAs cs hcs c hc)
    | none =>
      intro hk
      exact hmonoEC _ (hctorRes hk)
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have G := h.gen
    have hir : i < p.recs.length := by rw [← G.out_len]; exact hi
    have hig : i < cvGs.length := by rw [G.cvGs_len]; exact hir
    have hic : i < rd.recCls.length := by rw [G.recCls_len]; exact hir
    have hii : i < cvRis.length := by rw [G.cvRis_len]; exact hir
    obtain ⟨he1, he2, _, _⟩ := G.out_ok i cvGs[i] rd.recCls[i] out[i]
      (List.getElem?_eq_getElem hig) (List.getElem?_eq_getElem hic) (List.getElem?_eq_getElem hi)
    obtain ⟨_, _, _, gty, _, ⟨type', hrun, hcv⟩, _, _, _⟩ := G.recTys_ok i p.recs[i] cvRis[i]
      rd.recCls[i] cvGs[i] (List.getElem?_eq_getElem hir) (List.getElem?_eq_getElem hii)
      (List.getElem?_eq_getElem hic) (List.getElem?_eq_getElem hig)
    refine ⟨?_, ?_⟩
    · rw [he1, hcv]
      exact hrun.2.2.2.2.2.2.2.2.1
    · rw [he2]
      intro cA hcA
      by_cases hc : rd.recCls[i] < g.cls.length
      · have hcM : rd.recCls[i] < Ms.length := by rw [← G.cls_len]; exact hc
        have hgd : g.cls.getD rd.recCls[i] default = g.cls[rd.recCls[i]] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
          rfl
        rw [hgd] at hcA
        obtain ⟨heq, _, _⟩ := G.cls_ok rd.recCls[i] Ms[rd.recCls[i]] g.cls[rd.recCls[i]]
          (List.getElem?_eq_getElem hcM) (List.getElem?_eq_getElem hc)
        have hct : g.cls[rd.recCls[i]].ctors = Ms[rd.recCls[i]].ctors := by
          have hc' := congrArg TargetMajor.ctors heq
          exact hc'
        rw [hct] at hcA
        have hcR : rd.recCls[i] < rd.classes.length := by
          rw [← h.classes.majors_len]; exact hcM
        obtain ⟨_, _, htm, _⟩ := h.classes.majors_ok rd.recCls[i] rd.classes[rd.recCls[i]]
          Ms[rd.recCls[i]] (List.getElem?_eq_getElem hcR) (List.getElem?_eq_getElem hcM)
        exact htm.ctors_foundU cA hcA
      · have hgd : g.cls.getD rd.recCls[i] default = default := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        rw [hgd] at hcA
        exact nomatch hcA

/-- **Stored recursors agree** (the form the assembly consumes): with
`C = consBlockCtors p.nP ctorsAs E` and `XC` the same over `XE`, the two stored
recursor environments extend `C` and `XC` by the same records. -/
theorem UniformRecsRunJ.consBlockRecsT_weakenU {R : Env md → Env md → Prop} (hR : EnvRelU R)
    {E XE : Env md} (hx : R E XE) (hT : ThmProjStableU E XE)
    {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {tbl : List (NestCtorNf md)}
    {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)} {g : ClassGen md}
    {cvGs cvRis : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hctorRes : ∀ {k : Key md} {cv : ConstantVal md} {nP nF : Nat},
      E.find? k = some (.ctorInfo cv nP nF) → cv.type.constsResolve E = true)
    (hctorsAs : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.constsResolve E = true)
    (h : UniformRecsRunJ J E p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
      cvGs cvRis out) :
    ∃ recs : List (ConstantInfo md),
      consBlockRecsT (consBlockCtors p.nP ctorsAs E).find?
          (·.constsResolve (consBlockCtors p.nP ctorsAs E)) p 0 out
          (consBlockCtors p.nP ctorsAs E) = ⟨recs ++ (consBlockCtors p.nP ctorsAs E).consts⟩ ∧
      consBlockRecsT (consBlockCtors p.nP ctorsAs XE).find?
          (·.constsResolve (consBlockCtors p.nP ctorsAs XE)) p 0 out
          (consBlockCtors p.nP ctorsAs XE) = ⟨recs ++ (consBlockCtors p.nP ctorsAs XE).consts⟩ :=
  ⟨_, consBlockRecsT_eqU _ _ p 0 out _, by
    rw [consBlockRecsT_eqU, h.recsTU_eqU hR hx hT hctorRes hctorsAs]⟩

end Stored

end Ix.Kernel.Semantics
