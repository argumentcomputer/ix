import IxVM_A_Refinement.Ordinary.OrdinaryEndToEnd
import IxVM_A_Refinement.Ordinary.OrdinaryBinding
import IxVM_A_Refinement.Ordinary.ElimDeclared
import IxCK.Kernel.Verify.Cached.StoredRecErasure
import IxCK.Kernel.Verify.Cached.StreamConsts

/-! # Discharging `UniformFamilyEndToEndBridge` from an Authenticated Ordinary Gate

Constructs `UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb` (for
`IxVM_A.Ordinary.ordinary_circuitComposed_endToEnd`) from an authenticated ordinary gate
(`OrdinaryGateAt calls t E₀ A rb` + `OrdinaryFamRecRecord E₀ rb crb rs` +
`LoadedReads.RunStore` + `Bounded` + `t.check = .ok ()`), combining:

1. **Pure kernel `StoredAs` discharge (`blockRouteJ_storedAs`)**: proves that every accepted
   `BlockRouteJ rulesJ env (Declared.block (m0 :: dataRest) es) p₀.nP env₂` stores every
   fvar-free declared inductive, constructor, and recursor of the block with `StoredAs ci ci₀`
   (using `Rules.Annot → AnnotOf → Annotates` for formers/constructors and
   `Ix.Kernel.checkStoredRecs_fidelity` for recursors).
2. **`Declared.block` address provenance, `Nodup`, and `Reads` discharges**: proves from
   `OrdinaryGateAt`, `OrdinaryFamRecRecord`, `RunStore`, and `t.wf = true` that:
   - `Declared.ReadsBlock` unpacks to a non-empty member list `m0 :: dataRest`, `delta ≤ 1`,
     `he0`, `hmemLt`, `hctorLt`, `hrecLt`, and `hprojRec`;
   - every constant in `Declared.block (m0 :: dataRest) es` is named at a `ConstAddrOf` address
     of `(A, c)` or `(rb, crb)` (`declaredBlock_names_subset_constAddr`);
   - `((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup` (`declaredBlock_names_nodup`);
   - every `ConstAddrOf A c x` reads to its corresponding entry in `Declared.block`
     (`declaredBlock_reads_ind_ctor`) and every `ConstAddrOf rb crb x` reads to its recursor
     entry (`declaredBlock_reads_rec`).
3. **Stage 0 & `UniformFamilyEndToEndBridge` assembly (`uniformFamilyEndToEndBridge_of_ordinaryGate`)**:
   instantiates `cS := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩` (with `cS.TableKeyed` and
   `∀ cl, cS.allowed cl`), discharges `ht`, `htwf`, `hstore_run`, `hall`, `hread`, `helim`,
   `hdelta`, `he0`, `hresM`, `hresC`, `hresR`, `hmemLt`, `hctorLt`, `hrecLt`, `hprojInd`,
   `hprojCtor`, `hprojRec`, `hblockObs`, and `hctorsAnnotEx`, and packages the remaining
   context-level and stage 1–4 circuit-to-kernel hooks into `OrdinaryFamilyStageHooks`.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (CtorRecord)
open Declared (Member Eliminator FieldRow)

/-! ## Section 1: Pure kernel `AnnotOf → Annotates` and `blockRouteJ_storedAs` -/

private theorem annotates_trans_resetMeta {e₁ e₂ e₃ : Expr .anon}
    (h12 : e₁.resetMeta = e₂.resetMeta) (h23 : Annotates e₂ e₃) : Annotates e₁ e₃ := by
  induction h23 generalizing e₁ with
  | bvar =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    exact .bvar
  | fvar _ ih =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    obtain ⟨rfl, hty⟩ := Expr.fvar.inj h12
    exact .fvar (ih hty)
  | sort =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    exact .sort
  | const =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    exact .const
  | lit =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    exact .lit
  | app _ _ ihf iha =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    obtain ⟨hf, ha⟩ := Expr.app.inj h12
    exact .app (ihf hf) (iha ha)
  | lam _ _ iht ihb =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    obtain ⟨ht, hb, _⟩ := Expr.lam.inj h12
    exact .lam (iht ht) (ihb hb)
  | forallE _ _ iht ihb =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    obtain ⟨ht, hb, _⟩ := Expr.forallE.inj h12
    exact .forallE (iht ht) (ihb hb)
  | proj _ ih =>
    cases e₁ <;> simp only [Expr.resetMeta] at h12 <;> try cases h12
    obtain ⟨rfl, rfl, he⟩ := Expr.proj.inj h12
    exact .proj (ih he)
  | letE _ ih =>
    exact .letE (ih h12)

private theorem annotates_zeta_of_hasFvar_false : ∀ {e : Expr .anon}, e.hasFvar = false →
    Annotates e.zeta e := by
  intro e
  induction e with
  | bvar _ => intro _; exact .bvar
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | sort _ => intro _; exact .sort
  | const _ _ => intro _; exact .const
  | lit _ => intro _; exact .lit
  | app f a ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .app (ihf h.1) (iha h.2)
  | lam ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .lam (iht h.1) (ihb h.2)
  | forallE ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .forallE (iht h.1) (ihb h.2)
  | proj _ _ e ihe =>
    intro h; exact .proj (ihe h)
  | letE ty v b _ _ ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .letE (IxVM.Refinement.Ingress.annotates_instantiate1Lift (ihb h.2) (ihv h.1.2) 0)

/-- Bridge from kernel `AnnotOf declared stored` to `IxVM.Consistency.Annotates stored declared`
on any fvar-free declared expression. -/
theorem annotates_of_annotOf {declared stored : Expr .anon}
    (hf : declared.hasFvar = false) (h : AnnotOf declared stored) :
    Annotates stored declared :=
  annotates_trans_resetMeta h (annotates_zeta_of_hasFvar_false hf)

private theorem looseBVarsBounded_of_resetMeta_eq {e₁ e₂ : Expr .anon} {k : Nat}
    (h : e₁.resetMeta = e₂.resetMeta) :
    e₁.looseBVarsBounded k = e₂.looseBVarsBounded k := by
  induction e₁ generalizing e₂ k with
  | bvar i =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | fvar i ty _ =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | sort u =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | const n us =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | lit l =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | app f a ihf iha =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨hf, ha⟩ := Expr.app.inj h
    simp only [Expr.looseBVarsBounded, ihf hf, iha ha]
  | lam ty b _ iht ihb =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨ht, hb, _⟩ := Expr.lam.inj h
    simp only [Expr.looseBVarsBounded, iht ht, ihb hb]
  | forallE ty b _ iht ihb =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨ht, hb, _⟩ := Expr.forallE.inj h
    simp only [Expr.looseBVarsBounded, iht ht, ihb hb]
  | proj s i e ihe =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨_, _, he⟩ := Expr.proj.inj h
    simp only [Expr.looseBVarsBounded, ihe he]
  | letE ty v b _ iht ihv ihb =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨ht, hv, hb, _⟩ := Expr.letE.inj h
    simp only [Expr.looseBVarsBounded, iht ht, ihv hv, ihb hb]

private theorem fvarsBelow_of_resetMeta_eq {e₁ e₂ : Expr .anon} {d : Nat}
    (h : e₁.resetMeta = e₂.resetMeta) :
    Expr.fvarsBelow d e₁ ↔ Expr.fvarsBelow d e₂ := by
  induction e₁ generalizing e₂ with
  | bvar i =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | fvar i ty _ =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨rfl, _⟩ := Expr.fvar.inj h
    rfl
  | sort u =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | const n us =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | lit l =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    rfl
  | app f a ihf iha =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨hf, ha⟩ := Expr.app.inj h
    simp only [Expr.fvarsBelow, ihf hf, iha ha]
  | lam ty b _ iht ihb =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨ht, hb, _⟩ := Expr.lam.inj h
    simp only [Expr.fvarsBelow, iht ht, ihb hb]
  | forallE ty b _ iht ihb =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨ht, hb, _⟩ := Expr.forallE.inj h
    simp only [Expr.fvarsBelow, iht ht, ihb hb]
  | proj s i e ihe =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨_, _, he⟩ := Expr.proj.inj h
    simp only [Expr.fvarsBelow, ihe he]
  | letE ty v b _ iht ihv ihb =>
    cases e₂ <;> simp only [Expr.resetMeta] at h <;> try cases h
    obtain ⟨ht, hv, hb, _⟩ := Expr.letE.inj h
    simp only [Expr.fvarsBelow, iht ht, ihv hv, ihb hb]

private theorem zeta_eq_self_of_resetMeta_eq_zeta :
    ∀ {e₁ e₂ : Expr .anon}, e₁.resetMeta = e₂.zeta.resetMeta → e₁.zeta = e₁ := by
  have hnoLet : ∀ {a b : Expr .anon}, a.resetMeta = b.resetMeta → letFree b = true → a.zeta = a := by
    intro a
    induction a with
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
    | app f a ihf iha =>
      intro b h hl
      cases b <;> simp only [Expr.resetMeta] at h <;> try cases h
      obtain ⟨hf, ha⟩ := Expr.app.inj h
      simp only [letFree, Bool.and_eq_true] at hl
      simp only [Expr.zeta, ihf hf hl.1, iha ha hl.2]
    | lam ty b _ iht ihb =>
      intro e h hl
      cases e <;> simp only [Expr.resetMeta] at h <;> try cases h
      obtain ⟨ht, hb, _⟩ := Expr.lam.inj h
      simp only [letFree, Bool.and_eq_true] at hl
      simp only [Expr.zeta, iht ht hl.1, ihb hb hl.2]
    | forallE ty b _ iht ihb =>
      intro e h hl
      cases e <;> simp only [Expr.resetMeta] at h <;> try cases h
      obtain ⟨ht, hb, _⟩ := Expr.forallE.inj h
      simp only [letFree, Bool.and_eq_true] at hl
      simp only [Expr.zeta, iht ht hl.1, ihb hb hl.2]
    | proj _ _ e ihe =>
      intro b h hl
      cases b <;> simp only [Expr.resetMeta] at h <;> try cases h
      obtain ⟨_, _, he⟩ := Expr.proj.inj h
      simp only [Expr.zeta, ihe he hl]
    | letE _ _ _ _ =>
      intro b h hl
      cases b <;> simp only [Expr.resetMeta] at h <;> try cases h
      simp [letFree] at hl
  have hletFree_lift : ∀ (e : Expr .anon) (n c : Nat),
      letFree e = true → letFree (e.liftLooseBVars n c) = true := by
    intro e
    induction e with
    | bvar i => intro n c _; simp only [Expr.liftLooseBVars]; split <;> rfl
    | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
    | app f a ihf iha =>
      intro n c h; simp only [letFree, Bool.and_eq_true] at h
      simp only [Expr.liftLooseBVars, letFree, ihf n c h.1, iha n c h.2, Bool.and_self]
    | lam ty b _ iht ihb =>
      intro n c h; simp only [letFree, Bool.and_eq_true] at h
      simp only [Expr.liftLooseBVars, letFree, iht n c h.1, ihb n (c + 1) h.2, Bool.and_self]
    | forallE ty b _ iht ihb =>
      intro n c h; simp only [letFree, Bool.and_eq_true] at h
      simp only [Expr.liftLooseBVars, letFree, iht n c h.1, ihb n (c + 1) h.2, Bool.and_self]
    | proj _ _ e ihe =>
      intro n c h; simp only [Expr.liftLooseBVars, letFree, ihe n c h]
    | letE _ _ _ _ => intro _ _ h; simp [letFree] at h
  have hletFree_inst : ∀ (e v : Expr .anon) (k : Nat),
      letFree e = true → letFree v = true → letFree (e.instantiate1Lift v k) = true := by
    intro e
    induction e with
    | bvar i =>
      intro v k _ hv
      simp only [Expr.instantiate1Lift]
      split
      · exact hletFree_lift v k 0 hv
      · split <;> rfl
    | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
    | app f a ihf iha =>
      intro v k he hv; simp only [letFree, Bool.and_eq_true] at he
      simp only [Expr.instantiate1Lift, letFree, ihf v k he.1 hv, iha v k he.2 hv, Bool.and_self]
    | lam ty b _ iht ihb =>
      intro v k he hv; simp only [letFree, Bool.and_eq_true] at he
      simp only [Expr.instantiate1Lift, letFree, iht v k he.1 hv, ihb v (k + 1) he.2 hv, Bool.and_self]
    | forallE ty b _ iht ihb =>
      intro v k he hv; simp only [letFree, Bool.and_eq_true] at he
      simp only [Expr.instantiate1Lift, letFree, iht v k he.1 hv, ihb v (k + 1) he.2 hv, Bool.and_self]
    | proj _ _ e ihe =>
      intro v k he hv; simp only [Expr.instantiate1Lift, letFree, ihe v k he hv]
    | letE _ _ _ _ => intro _ _ he _; simp [letFree] at he
  have hletFree_zeta : ∀ (e : Expr .anon), letFree e.zeta = true := by
    intro e
    induction e with
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
    | app _ _ ihf iha => simp only [Expr.zeta, letFree, ihf, iha, Bool.and_self]
    | lam _ _ _ iht ihb => simp only [Expr.zeta, letFree, iht, ihb, Bool.and_self]
    | forallE _ _ _ iht ihb => simp only [Expr.zeta, letFree, iht, ihb, Bool.and_self]
    | proj _ _ _ ihe => simp only [Expr.zeta, letFree, ihe]
    | letE _ _ _ _ _ ihv ihb => exact hletFree_inst _ _ 0 ihb ihv
  intro e₁ e₂ h
  exact hnoLet h (hletFree_zeta e₂)

/-- Relational `Rules.Annot d e e'` satisfies `AnnotOf e e'` on any bvar-closed, `d`-scoped term. -/
theorem annot_annotOf {d : Nat} {e e' : Expr .anon} (h : Annot d e e') :
    e.looseBVarsBounded 0 = true → Expr.fvarsBelow d e → AnnotOf e e' := by
  induction h with
  | bvar => intro _ _; rfl
  | fvar _ => intro _ _; rfl
  | sort => intro _ _; rfl
  | const => intro _ _; rfl
  | lit => intro _ _; rfl
  | app _ _ ihf iha =>
    intro hbd hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbd
    simp only [Expr.fvarsBelow] at hfv
    have hf := ihf hbd.1 hfv.1
    have ha := iha hbd.2 hfv.2
    simp only [AnnotOf, Expr.zeta, Expr.resetMeta] at hf ha ⊢
    rw [hf, ha]
  | @forallE d ty body ty' body' mb pw hty hbody iht ihb =>
    intro hbd hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbd
    simp only [Expr.fvarsBelow] at hfv
    have hfv_d : Expr.fvarsBelow (d + 1) (Expr.fvar d ty') := by
      simp only [Expr.fvarsBelow]; omega
    have h1 := iht hbd.1 hfv.1
    have h2 := ihb
      (looseBVarsBounded_instantiate1 body 0 hbd.2)
      (Expr.fvarsBelow_instantiate1_gen hfv_d 0 (Expr.fvarsBelow_mono (Nat.le_succ d) hfv.2))
    simp only [AnnotOf] at h1 h2 ⊢
    have hbody2 : (body'.abstract1 d).resetMeta = body.zeta.resetMeta := by
      rw [resetMeta_abstract1, h2,
        zeta_instantiate1 (s := Expr.fvar d ty') (by simp [Expr.looseBVarsBounded]) body 0]
      simp only [Expr.zeta]
      rw [resetMeta_instantiate1]
      exact instantiate1_abstract1_self _ 0
        (fvarsBelow_resetMeta d _ (fvarsBelow_zeta d body hfv.2))
        (looseBVarsBounded_resetMeta _ 1 (looseBVarsBounded_zeta body 1 hbd.2))
    simp only [Expr.zeta, Expr.resetMeta, h1, hbody2]
  | @lam d ty body ty' body' mb pw hty hbody iht ihb =>
    intro hbd hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbd
    simp only [Expr.fvarsBelow] at hfv
    have hfv_d : Expr.fvarsBelow (d + 1) (Expr.fvar d ty') := by
      simp only [Expr.fvarsBelow]; omega
    have h1 := iht hbd.1 hfv.1
    have h2 := ihb
      (looseBVarsBounded_instantiate1 body 0 hbd.2)
      (Expr.fvarsBelow_instantiate1_gen hfv_d 0 (Expr.fvarsBelow_mono (Nat.le_succ d) hfv.2))
    simp only [AnnotOf] at h1 h2 ⊢
    have hbody2 : (body'.abstract1 d).resetMeta = body.zeta.resetMeta := by
      rw [resetMeta_abstract1, h2,
        zeta_instantiate1 (s := Expr.fvar d ty') (by simp [Expr.looseBVarsBounded]) body 0]
      simp only [Expr.zeta]
      rw [resetMeta_instantiate1]
      exact instantiate1_abstract1_self _ 0
        (fvarsBelow_resetMeta d _ (fvarsBelow_zeta d body hfv.2))
        (looseBVarsBounded_resetMeta _ 1 (looseBVarsBounded_zeta body 1 hbd.2))
    simp only [Expr.zeta, Expr.resetMeta, h1, hbody2]
  | proj _ ih =>
    intro hbd hfv
    have he := ih hbd hfv
    simp only [AnnotOf, Expr.zeta, Expr.resetMeta] at he ⊢
    rw [he]
  | @letE d ty v b e' lm hbody ih =>
    intro hbd hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbd
    simp only [Expr.fvarsBelow] at hfv
    have hbv : v.looseBVarsBounded 0 = true := hbd.1.2
    have h1 := ih
      (Expr.looseBVarsBounded_instantiate1_gen hbv hbd.2)
      (Expr.fvarsBelow_instantiate1_gen hfv.2.1 0 hfv.2.2)
    simp only [AnnotOf, Expr.zeta] at h1 ⊢
    rw [h1, zeta_instantiate1 hbv b 0,
      Expr.instantiate1Lift_eq_instantiate1 (looseBVarsBounded_zeta v 0 hbv)]
  | @letE' d ty v v' b e' lm hv hbody ihv ihb =>
    intro hbd hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbd
    simp only [Expr.fvarsBelow] at hfv
    have hbv : v.looseBVarsBounded 0 = true := hbd.1.2
    have hv' := ihv hbv hfv.2.1
    have hbv' : v'.looseBVarsBounded 0 = true := by
      rw [looseBVarsBounded_of_resetMeta_eq hv']
      exact looseBVarsBounded_zeta v 0 hbv
    have hfv' : Expr.fvarsBelow d v' := by
      rw [fvarsBelow_of_resetMeta_eq hv']
      exact fvarsBelow_zeta d v hfv.2.1
    have h1 := ihb
      (Expr.looseBVarsBounded_instantiate1_gen hbv' hbd.2)
      (Expr.fvarsBelow_instantiate1_gen hfv' 0 hfv.2.2)
    have hzv' : v'.zeta.resetMeta = v.zeta.resetMeta := by
      rw [zeta_eq_self_of_resetMeta_eq_zeta hv', hv']
    simp only [AnnotOf, Expr.zeta] at h1 ⊢
    rw [h1, zeta_instantiate1 hbv' b 0,
      Expr.instantiate1Lift_eq_instantiate1 (looseBVarsBounded_zeta v 0 hbv),
      resetMeta_instantiate1, resetMeta_instantiate1, hzv']

private theorem fvarsBelow_zero_of_hasFvar_false :
    ∀ {e : Expr .anon}, e.hasFvar = false → Expr.fvarsBelow 0 e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app _ _ ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1, ihb h.2⟩
  | proj _ _ _ ihe => intro h; exact ihe h
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩

/-- Bridge from `Rules.Annot 0 e e'` to `IxVM.Consistency.Annotates e' e` on any closed,
fvar-free expression. -/
theorem annotates_of_annot {e e' : Expr .anon} (h : Annot 0 e e')
    (hbd : e.looseBVarsBounded 0 = true) (hfv : e.hasFvar = false) :
    Annotates e' e :=
  annotates_of_annotOf hfv (annot_annotOf h hbd (fvarsBelow_zero_of_hasFvar_false hfv))

private theorem constantValCheckJ_valStored
    {env : Env .anon} {cv cvA : ConstantVal .anon}
    (hchk : ConstantValCheckJ rulesJ env cv cvA) :
    ValStored cvA cv := by
  obtain ⟨-, -, -, -, hbd, hfv, _, -, -, hann, -, -, -, -, rfl⟩ := hchk.inv
  exact ⟨rfl, rfl, annotates_of_annot hann hbd hfv⟩

private theorem annotOf_at_ofd {ds xs : List (Expr .anon)} (h : Ix.Kernel.Semantics.Forall₂ AnnotOf ds xs)
    {k : Nat} {d : Expr .anon} (hd : ds[k]? = some d) :
    ∃ x, xs[k]? = some x ∧ AnnotOf d x := by
  induction h generalizing k with
  | nil => simp at hd
  | cons h₁ _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst d
      exact ⟨_, rfl, h₁⟩
    | succ k => exact ih hd

private theorem find?_of_mem_append_nodup {new old : List (ConstantInfo .anon)}
    (hnd : (new.map (·.name)).Nodup) {ci : ConstantInfo .anon} (hci : ci ∈ new) :
    (⟨new ++ old⟩ : Env .anon).find? ci.name = some ci := by
  unfold Env.find?
  rw [List.find?_append]
  have h1 : new.find? (·.name == ci.name) = some ci := by
    induction new with
    | nil => nomatch hci
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hci with rfl | hmem
      · simp
      · have hne : (a.name == ci.name) = false := by
          cases hb : (a.name == ci.name) with
          | false => rfl
          | true =>
            exact absurd (List.mem_map.mpr ⟨ci, hmem, (beq_iff_eq.mp hb).symm⟩) hnd.1
        rw [hne]
        exact ih hnd.2 hmem
  rw [h1]; rfl

private theorem consBlockInds_mem_of_getElem (p₁ : BlockShape .anon) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal .anon)) (base : Nat) (env : Env .anon)
      {j : Nat} {cv : ConstantVal .anon},
      cvTas[j]? = some cv →
      ∃ caps, ConstantInfo.indInfo cv caps ∈ (consBlockInds p₁ isRec cvTas base env).consts
  | [], _, _, _, _, h => by simp at h
  | cv0 :: rest, base, env, j, cv, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨blockCapsAt p₁ base isRec, ?_⟩
      have hkeep : ∀ (l : List (ConstantVal .anon)) (b : Nat) (e : Env .anon) (ci : ConstantInfo .anon),
          ci ∈ e.consts → ci ∈ (consBlockInds p₁ isRec l b e).consts := by
        intro l
        induction l with
        | nil => intro _ _ _ hm; exact hm
        | cons x xs ih => intro b e ci hm; exact ih (b + 1) _ ci (List.mem_cons_of_mem _ hm)
      exact hkeep rest (base + 1) _ _ List.mem_cons_self
    | succ j' =>
      exact consBlockInds_mem_of_getElem p₁ isRec rest (base + 1) _ h

private theorem consSumCtors_keep (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (env : Env .anon) {ci : ConstantInfo .anon},
      ci ∈ env.consts → ci ∈ (consSumCtors nP cs env).consts
  | [], _, _, h => h
  | _ :: rest, _, _, h => consSumCtors_keep nP rest _ (List.mem_cons_of_mem _ h)

private theorem consSumCtors_mem (nP : Nat) :
    ∀ (cs : List (ConstantVal .anon × Nat)) (env : Env .anon) {x : ConstantVal .anon × Nat},
      x ∈ cs → ConstantInfo.ctorInfo x.1 nP x.2 ∈ (consSumCtors nP cs env).consts
  | [], _, _, h => nomatch h
  | _ :: rest, _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact consSumCtors_keep nP rest _ List.mem_cons_self
    · exact consSumCtors_mem nP rest _ h'

private theorem consBlockCtors_keep (nP : Nat) :
    ∀ (css : List (List (ConstantVal .anon × Nat))) (env : Env .anon) {ci : ConstantInfo .anon},
      ci ∈ env.consts → ci ∈ (consBlockCtors nP css env).consts
  | [], _, _, h => h
  | cs :: rest, env, _, h => consBlockCtors_keep nP rest _ (consSumCtors_keep nP cs env h)

private theorem consBlockCtors_mem (nP : Nat) :
    ∀ (css : List (List (ConstantVal .anon × Nat))) (env : Env .anon)
      {cs : List (ConstantVal .anon × Nat)} {x : ConstantVal .anon × Nat},
      cs ∈ css → x ∈ cs → ConstantInfo.ctorInfo x.1 nP x.2 ∈ (consBlockCtors nP css env).consts
  | [], _, _, _, h, _ => nomatch h
  | cs0 :: rest, env, cs, _, hcs, hx => by
    rcases List.mem_cons.mp hcs with rfl | h'
    · exact consBlockCtors_keep nP rest _ (consSumCtors_mem nP cs env hx)
    · exact consBlockCtors_mem nP rest _ h' hx

private theorem consBlockRecsT_keep' (f : Key .anon → Option (ConstantInfo .anon))
    (res : Expr .anon → Bool) (q : BlockShape .anon) :
    ∀ (i : Nat) (xs : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (env : Env .anon) {ci : ConstantInfo .anon},
      ci ∈ env.consts → ci ∈ (consBlockRecsT f res q i xs env).consts
  | _, [], _, _, h => h
  | i, _ :: rest, _, _, h => consBlockRecsT_keep' f res q (i + 1) rest _ (List.mem_cons_of_mem _ h)

private theorem consBlockRecsT_mem_at (f : Key .anon → Option (ConstantInfo .anon))
    (res : Expr .anon → Bool) (q : BlockShape .anon) :
    ∀ (i : Nat) (xs : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (env : Env .anon) {j : Nat} {x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)},
      xs[j]? = some x →
      ConstantInfo.recInfo x.1 (q.majorIdxAt (i + j)) (q.rulePrefixAt (i + j))
        (tgtStoredRules f res x.1 (q.majorIdxAt (i + j)) (q.rulePrefixAt (i + j)) x.2.1 x.2.2) ∈
        (consBlockRecsT f res q i xs env).consts
  | _, [], _, _, _, h => by simp at h
  | i, t :: rest, env, j, x, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact consBlockRecsT_keep' f res q (i + 1) rest _ List.mem_cons_self
    | succ j' =>
      rw [show i + (j' + 1) = (i + 1) + j' by omega]
      exact consBlockRecsT_mem_at f res q (i + 1) rest _ h

private theorem checkBlockTables_keep' {q : BlockShape .anon} :
    ∀ {l : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level) × Level)}
      {env env' : Env .anon} {ci : ConstantInfo .anon},
      checkBlockTables (m := CheckM .anon) q l env = .ok env' →
      ci ∈ env.consts → ci ∈ env'.consts
  | [], _, _, _, h, hm => by cases h; exact hm
  | _ :: rest, env, env', ci, h, hm => by
    unfold checkBlockTables at h
    obtain ⟨e, he, hrest⟩ := exceptBind_ok h
    apply checkBlockTables_keep' hrest
    split at he
    · split at he
      · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv he
        exact List.mem_cons_of_mem _ hm
      · cases he; exact hm
    · cases he; exact hm

/-- **Pure kernel `StoredAs` discharge for `BlockRouteJWithFidelity`**: every accepted uniform
block route with former `ConstantValCheckJ` and recursor rule-header witnesses stores every declared
inductive, constructor, and recursor of `Declared.block (m0 :: dataRest) es` in `env₂` with
`StoredAs ci ci₀`, provided the declared recursor types and rule right-hand sides are fvar-free. -/
theorem blockRouteJ_storedAs {env env₂ : Env .anon}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator} {p₀ : BlockParts .anon}
    (hparts : blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀)
    (hmembers_eq : p₀.members = (m0 :: dataRest).map Member.shape)
    (hctorParams : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, ct.raw.params = m0.raw.params)
    (hroute : BlockRouteJWithFidelity env (m0 :: dataRest) es p₀.nP env₂)
    (hrecNoFv : ∀ e ∈ es, e.type.hasFvar = false ∧ ∀ r ∈ e.rules, r.rhs.hasFvar = false) :
    ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
      ∃ ci, env₂.find? ci₀.name = some ci ∧ StoredAs ci ci₀ := by
  let data := m0 :: dataRest
  let block := Declared.block data es
  obtain ⟨new, henv₂_eq, hndNew, hfrNew, _⟩ := blockRouteJ_decomp hroute.toBlockRouteJ
  obtain ⟨p₀', hp', _, _, ops, hJ, _, _, _, _, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes,
    rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hcvCheckAll, hpc, hCtors, _, _, _, _, _, _,
    hRec, hSt, hrecHeaders, _, hTbl, _⟩ := hroute
  subst hpc
  have hshape₀ := blockParts?_inv hparts
  have hpNP : p₀.nP = m0.raw.params := (blockShape?_inv hshape₀).1
  have hp₀Eq : p₀' = p₀ := Option.some.inj ((hpNP ▸ hp').symm.trans hparts)
  subst p₀'
  obtain ⟨rfl, ⟨s0, ss, hp₁⟩, hnT, _⟩ := blockIndsRunJ_freshAt hInd
  have hmemP : (p₀.complete p₁).members = p₀.members := by rw [hp₁]; rfl
  have hrecsP : (p₀.complete p₁).toBlockShape.recs = p₀.recs := by rw [hp₁]; rfl
  have hnpP : (p₀.complete p₁).nP = p₀.nP := by rw [hp₁]; rfl
  have hfindNew : ∀ ci ∈ env₂.consts, env.find? ci.name = none → env₂.find? ci.name = some ci := by
    intro ci hci hfr
    rw [henv₂_eq] at hci ⊢
    rcases List.mem_append.mp hci with h1 | h2
    · exact find?_of_mem_append_nodup hndNew h1
    · exfalso
      have hsome : (env.find? ci.name).isSome = true := by
        unfold Env.find?
        exact List.find?_isSome.mpr ⟨ci, h2, by simp⟩
      rw [hfr] at hsome
      exact nomatch hsome
  have hsplit := Declared.split data es
  have hblockSplit_p₀ : blockSplit block = some (data.map Member.cv, Declared.ctors data, es.map Eliminator.split) :=
    hsplit
  have hrecs_p₀ : p₀.recs.length = es.length ∧
      ∀ j (hj : j < es.length) (hjR : j < p₀.recs.length),
        let rcS := p₀.recs[j]'hjR
        let e := es[j]'hj
        rcS.cvR = e.split.1 ∧ rcS.mI = e.split.2.1 ∧ rcS.rP = e.split.2.2.1 := by
    have hok := blockShape?_inv hshape₀
    obtain ⟨ts, cs, rs, nIdxs, hsp, _, _, _, _, _, _, hrecsMap⟩ := hok.2.2.2.2.2.2.2.2
    have hspEq := Option.some.inj (hsp.symm.trans hblockSplit_p₀)
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj hspEq
    have hlen : p₀.recs.length = es.length := by
      have := congrArg List.length hrecsMap
      simpa using this
    refine ⟨hlen, fun j hj hjR => ?_⟩
    have h1 := congrArg (fun l => l[j]?) hrecsMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at h1
    rw [h1]
    exact ⟨rfl, rfl, rfl⟩
  have hvalAll : List.Forall₂ (fun m cvTa => ValStored cvTa m.cvT) p₀.members cvTas :=
    hcvCheckAll.imp (fun _ _ h => constantValCheckJ_valStored h)
  have hkeepInds : ∀ (l : List (ConstantVal .anon)) (b : Nat) (e : Env .anon) (ci : ConstantInfo .anon),
      ci ∈ e.consts → ci ∈ (consBlockInds p₁ isRec l b e).consts := by
    intro l
    induction l with
    | nil => intro _ _ _ hm; exact hm
    | cons _ xs ih => intro b e ci hm; exact ih (b + 1) _ ci (List.mem_cons_of_mem _ hm)
  intro ci₀ hci₀
  unfold Declared.block at hci₀
  rcases List.mem_append.mp hci₀ with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · -- Case 1: inductive former `.indInfo m.cv {}`
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      have hjD : j < data.length := (List.getElem?_eq_some_iff.mp hj).1
      have hlenM : p₀.members.length = data.length := by rw [hmembers_eq, List.length_map]
      have hjM : j < p₀.members.length := hlenM ▸ hjD
      have hms_eq : p₀.members[j]'hjM = m.shape := by
        have h1' := congrArg (fun l => l[j]?) hmembers_eq
        simp only [List.getElem?_eq_getElem hjM, List.getElem?_map, hj, Option.map_some,
          Option.some.injEq] at h1'
        exact h1'
      have hlenCv : cvTas.length = p₀.members.length := hvalAll.length_eq.symm
      have hjCv : j < cvTas.length := hlenCv ▸ hjM
      have hval : ValStored (cvTas[j]'hjCv) m.cv := by
        have h1 := (List.forall₂_iff_get.mp hvalAll).2 j hjM hjCv
        simp only [List.get_eq_getElem] at h1
        rw [hms_eq] at h1
        exact h1
      obtain ⟨caps, hmem₁⟩ := consBlockInds_mem_of_getElem p₁ isRec cvTas 0 env
        (List.getElem?_eq_getElem hjCv)
      have hmem₂ : ConstantInfo.indInfo (cvTas[j]'hjCv) caps ∈ env₂.consts :=
        checkBlockTables_keep' hTbl
          (consBlockRecsT_keep' _ _ _ 0 out' _
            (consBlockCtors_keep _ ctorsAs _ hmem₁))
      have hfr : env.find? (cvTas[j]'hjCv).name = none :=
        ((blockIndsRunJ_freshAt hInd).2.2.2 (cvTas[j]'hjCv) (List.getElem_mem hjCv)).1
      refine ⟨.indInfo (cvTas[j]'hjCv) caps, ?_, hval, trivial⟩
      change env₂.find? m.cv.name = _
      rw [← hval.1]
      exact hfindNew _ hmem₂ hfr
    · -- Case 2: constructor `.ctorInfo c.1 c.2.1 c.2.2`
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
      obtain ⟨fr, hfr_flat, rfl⟩ := List.mem_map.mp hc
      obtain ⟨m, hm, hfr_m⟩ := List.mem_flatMap.mp hfr_flat
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hfr_m
      have hjD : j < data.length := (List.getElem?_eq_some_iff.mp hj).1
      have hlenM : p₀.members.length = data.length := by rw [hmembers_eq, List.length_map]
      have hlenCv : cvTas.length = p₀.members.length := hvalAll.length_eq.symm
      have hjZ : j < ((p₀.complete p₁).members.zip cvTas).length := by
        rw [List.length_zip, hmemP, hlenCv, Nat.min_self]; omega
      obtain ⟨csA, sortss, hcsA, _, hdeclCtors⟩ := hCtors.2.2 j _ (List.getElem?_eq_getElem hjZ)
      have hms_eq : (((p₀.complete p₁).members.zip cvTas)[j]'hjZ).1 = m.shape := by
        simp only [List.getElem_zip]
        have h1' : (p₀.complete p₁).members[j]? = some m.shape := by
          rw [hmemP, hmembers_eq, List.getElem?_map, hj]; rfl
        exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1')
      have hck : (((p₀.complete p₁).members.zip cvTas)[j]'hjZ).1.ctors[k]? =
          some (fr.cv, fr.raw.fields) := by
        rw [hms_eq]
        simp [Member.shape, List.getElem?_map, hk]
      have hkA : k < csA.length := by
        rw [hdeclCtors.1]
        exact (List.getElem?_eq_some_iff.mp hck).1
      let cA := csA[k]'hkA
      obtain ⟨hnF_eq, _, _, hrun⟩ := hdeclCtors.2.2 k (fr.cv, fr.raw.fields) cA hck
        (List.getElem?_eq_getElem hkA)
      have hvalC : ValStored cA.1 fr.cv := constantValCheckJ_valStored hrun.1
      have hmemC : ConstantInfo.ctorInfo cA.1 (p₀.complete p₁).nP cA.2 ∈ env₂.consts :=
        checkBlockTables_keep' hTbl
          (consBlockRecsT_keep' _ _ _ 0 out' _
            (consBlockCtors_mem (p₀.complete p₁).nP ctorsAs _
              (List.mem_of_getElem? hcsA) (List.getElem_mem hkA)))
      have hfrC : env.find? cA.1.name = none := by
        have hfr1 := ((blockCtorsRunJ_freshAt hCtors).2 csA (List.mem_of_getElem? hcsA) cA
          (List.getElem_mem hkA)).1
        by_contra hne
        cases h0 : env.find? cA.1.name with
        | none => exact hne h0
        | some ci =>
          have hmem1 := hkeepInds cvTas 0 env ci (Env.find?_mem h0)
          have hsome : ((consBlockInds p₁ isRec cvTas 0 env).find? cA.1.name).isSome = true := by
            unfold Env.find?
            exact List.find?_isSome.mpr ⟨ci, hmem1, beq_iff_eq.mpr (Env.find?_name h0)⟩
          rw [hfr1] at hsome
          exact nomatch hsome
      have hnP_eq : (p₀.complete p₁).nP = fr.raw.params := by
        rw [hnpP, hpNP, hctorParams m hm fr hfr_m]
      refine ⟨.ctorInfo cA.1 (p₀.complete p₁).nP cA.2, ?_, hvalC, hnP_eq, hnF_eq⟩
      change env₂.find? fr.cv.name = _
      rw [← hvalC.1]
      exact hfindNew _ hmemC hfrC
  · -- Case 3: recursor `.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2`
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h3
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    have hjE : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨ts, cs, rs, hsp, hlenRs, hlenOut', hnamesOut', hatSlot⟩ := hSt.inv
    have hspEq := Option.some.inj (hsp.symm.trans hblockSplit_p₀)
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj hspEq
    have hjOut : j < out.length := by
      rw [List.length_map] at hlenRs; omega
    obtain ⟨s', x, hs', hxj, hacc, hxName, hxLps, hxMaj, _, _⟩ :=
      hatSlot j (out[j]'hjOut) (List.getElem?_eq_getElem hjOut)
    have hsJ : (es.map Eliminator.split)[j]? = some e.split := by
      simp [List.getElem?_map, hj]
    obtain rfl : s' = e.split := Option.some.inj (hs'.symm.trans hsJ)
    obtain ⟨hsName, hsLps, _, sh, l, _, hx1, hleq, _⟩ := hacc
    obtain ⟨hAnnTy, hAnnRhss⟩ := Ix.Kernel.Semantics.leanRecEq_annotOf hleq
    have hnoFvE := hrecNoFv e he
    have hvalR : ValStored x.1 e.split.1 :=
      ⟨hxName.trans hsName.symm, hxLps.trans hsLps.symm, annotates_of_annotOf hnoFvE.1 hAnnTy⟩
    have heEq : es[j]'hjE = e := Option.some.inj ((List.getElem?_eq_getElem hjE).symm.trans hj)
    have hmI_eq : (p₀.complete p₁).toBlockShape.majorIdxAt j = e.split.2.1 := by
      unfold BlockShape.majorIdxAt
      rw [hrecsP, ← heEq]
      have hjR : j < p₀.recs.length := hrecs_p₀.1 ▸ hjE
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, Option.getD_some]
      exact (hrecs_p₀.2 j hjE hjR).2.1
    have hrP_eq : (p₀.complete p₁).toBlockShape.rulePrefixAt j = e.split.2.2.1 := by
      unfold BlockShape.rulePrefixAt
      rw [hrecsP, ← heEq]
      have hjR : j < p₀.recs.length := hrecs_p₀.1 ▸ hjE
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, Option.getD_some]
      exact (hrecs_p₀.2 j hjE hjR).2.2
    let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)
    let rules := tgtStoredRules env_ctors.find? (·.constsResolve env_ctors) x.1
      ((p₀.complete p₁).toBlockShape.majorIdxAt j)
      ((p₀.complete p₁).toBlockShape.rulePrefixAt j) x.2.1 x.2.2
    obtain ⟨hnumCtors, hruleHdr⟩ := hrecHeaders j e x hj hxj
    have hnumBuilt : e.rules.length = x.2.2.length := by
      simpa [Eliminator.split] using Ix.Kernel.Semantics.forall₂_length hAnnRhss
    have hrulesStored : List.Forall₂ RuleStored rules e.split.2.2.2 := by
      rw [List.forall₂_iff_get]
      refine ⟨by
        simp only [rules, tgtStoredRules_eq_zipWith, List.length_zipWith, ← hnumCtors, ← hnumBuilt,
          Nat.min_self]; rfl, fun k hk1 hk2 => ?_⟩
      simp only [List.get_eq_getElem]
      have hrk : e.split.2.2.2[k]? = some (e.split.2.2.2[k]'hk2) := List.getElem?_eq_getElem hk2
      have hkCt : k < x.2.1.ctors.length := hnumCtors ▸ hk2
      have hck : x.2.1.ctors[k]? = some (x.2.1.ctors[k]'hkCt) := List.getElem?_eq_getElem hkCt
      obtain ⟨rhs', hxk, hann⟩ := annotOf_at_ofd hAnnRhss (k := k) (d := (e.split.2.2.2[k]'hk2).rhs)
        (by simp [hrk])
      obtain ⟨hctor, hnf⟩ := hruleHdr k (e.split.2.2.2[k]'hk2) (x.2.1.ctors[k]'hkCt) hrk hck
      have hruleAt : rules[k]? = some (targetRuleAt env_ctors.find? (·.constsResolve env_ctors) x.1
          ((p₀.complete p₁).toBlockShape.majorIdxAt j)
          ((p₀.complete p₁).toBlockShape.rulePrefixAt j) x.2.1 (x.2.1.ctors[k]'hkCt) rhs') := by
        simp only [rules, tgtStoredRules_eq_zipWith]
        exact List.getElem?_zipWith_eq_some.mpr ⟨x.2.1.ctors[k]'hkCt, rhs', hck, hxk, rfl⟩
      have hrl_eq : rules[k]'hk1 = targetRuleAt env_ctors.find? (·.constsResolve env_ctors) x.1
          ((p₀.complete p₁).toBlockShape.majorIdxAt j)
          ((p₀.complete p₁).toBlockShape.rulePrefixAt j) x.2.1 (x.2.1.ctors[k]'hkCt) rhs' :=
        Option.some.inj ((List.getElem?_eq_getElem hk1).symm.trans hruleAt)
      rw [hrl_eq]
      exact ⟨hctor.symm, hnf.symm,
        annotates_of_annotOf (hnoFvE.2 _ (List.getElem_mem hk2)) hann⟩
    have hmemRec : ConstantInfo.recInfo x.1 ((p₀.complete p₁).toBlockShape.majorIdxAt j)
        ((p₀.complete p₁).toBlockShape.rulePrefixAt j) rules ∈ env₂.consts :=
      checkBlockTables_keep' hTbl (by
        simpa only [Nat.zero_add] using
          consBlockRecsT_mem_at env_ctors.find? (·.constsResolve env_ctors)
            (p₀.complete p₁).toBlockShape 0 out' env_ctors hxj)
    have hfrRec : env.find? x.1.name = none := by
      have hxMem : x ∈ out' := List.mem_of_getElem? hxj
      have hnameIn : x.1.name ∈ out.map (·.1.name) := by
        rw [← hnamesOut']
        exact List.mem_map_of_mem hxMem
      obtain ⟨g', hg', hgn⟩ := List.mem_map.mp hnameIn
      have hfrC := (checkBlockRec_freshAt hRec g' hg').1
      rw [hgn] at hfrC
      have hfind_none_env : ∀ {e1 : Env .anon},
          (consBlockCtors (p₀.complete p₁).nP ctorsAs (consBlockInds p₁ isRec cvTas 0 e1)).find? x.1.name = none →
          e1.find? x.1.name = none := by
        intro e1 hf
        by_contra hne
        cases h0 : e1.find? x.1.name with
        | none => exact hne h0
        | some ci =>
          have hmem0 : ci ∈ e1.consts := Env.find?_mem h0
          have hmemC : ci ∈ (consBlockCtors (p₀.complete p₁).nP ctorsAs
              (consBlockInds p₁ isRec cvTas 0 e1)).consts :=
            consBlockCtors_keep _ ctorsAs _ (hkeepInds cvTas 0 e1 ci hmem0)
          have hsome : ((consBlockCtors (p₀.complete p₁).nP ctorsAs
              (consBlockInds p₁ isRec cvTas 0 e1)).find? x.1.name).isSome = true := by
            unfold Env.find?
            exact List.find?_isSome.mpr ⟨ci, hmemC, beq_iff_eq.mpr (Env.find?_name h0)⟩
          rw [hf] at hsome
          exact nomatch hsome
      exact hfind_none_env hfrC
    refine ⟨.recInfo x.1 ((p₀.complete p₁).toBlockShape.majorIdxAt j)
      ((p₀.complete p₁).toBlockShape.rulePrefixAt j) rules, ?_, hvalR, hmI_eq, hrP_eq, hrulesStored⟩
    change env₂.find? e.split.1.name = _
    rw [← hvalR.1]
    exact hfindNew _ hmemRec hfrRec

#guard_kernel_axioms IxVM_A.Ordinary.annotates_of_annotOf [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.annot_annotOf [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.annotates_of_annot [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockRouteJ_storedAs [propext, Classical.choice, Quot.sound]

/-! ## Section 2: `Declared.block` unpacking, `hasFvar = false`, `Nodup`, `ConstAddrOf`, and `Reads` -/

private theorem convExpr_hasFvar_false {ecx : Ix.Kernel.Reader.ECx .anon}
    {tbl : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))}
    (htbl : ∀ r ∈ tbl.toList, ∀ v, r = .ok v → v.hasFvar = false) :
    ∀ {e : Ixon.Expr} {v : Expr .anon},
      Ix.Kernel.Reader.convExpr ecx tbl e = .ok v → v.hasFvar = false := by
  intro e
  induction e with
  | var i =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [Expr.mkBvar_eq]; rfl
  | sort i =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h; rfl
  | ref i us =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h; rfl
  | recur i us =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    split at h
    · obtain ⟨_, _, h⟩ := exceptBind_ok h
      obtain ⟨_, _, h⟩ := exceptBind_ok h
      obtain rfl := Except.ok.inj h; rfl
    · cases h
  | prj i field e ihe =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    obtain ⟨ve, he, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [Expr.hasFvar]
    exact ihe he
  | str i =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    split at h
    · obtain rfl := Except.ok.inj h; rfl
    · cases h
  | nat i =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨_, _, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h; rfl
  | app f a ihf iha =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨vf, hf, h⟩ := exceptBind_ok h
    obtain ⟨va, ha, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [Expr.hasFvar, ihf hf, iha ha, Bool.or_self]
  | lam t b iht ihb =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨vt, ht, h⟩ := exceptBind_ok h
    obtain ⟨vb, hb, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [Expr.hasFvar, iht ht, ihb hb, Bool.or_self]
  | all t b iht ihb =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨vt, ht, h⟩ := exceptBind_ok h
    obtain ⟨vb, hb, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [Expr.hasFvar, iht ht, ihb hb, Bool.or_self]
  | letE nonDep _ t v b iht ihv ihb =>
    intro e' h
    unfold Ix.Kernel.Reader.convExpr at h
    obtain ⟨vt, ht, h⟩ := exceptBind_ok h
    obtain ⟨vv, hv, h⟩ := exceptBind_ok h
    obtain ⟨vb, hb, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    simp only [Expr.hasFvar, iht ht, ihv hv, ihb hb, Bool.or_self]
  | share i =>
    intro v h
    unfold Ix.Kernel.Reader.convExpr at h
    cases hget : tbl[i.toNat]? with
    | none => rw [hget] at h; cases h
    | some r =>
      rw [hget] at h
      exact htbl r (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)) v h

/-- Every expression read by `exprReader` is free of free variables (`hasFvar = false`). -/
theorem exprReader_read_hasFvar_false {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t blob src param self).read e = .ok v) :
    v.hasFvar = false := by
  have hinv : ∀ (ecx : Ix.Kernel.Reader.ECx .anon)
      (entries : List Ixon.Expr)
      (tbl : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
      (∀ r ∈ tbl.toList, ∀ w, r = .ok w → w.hasFvar = false) →
      ∀ r ∈ (entries.foldl (fun acc entry => acc.push (Ix.Kernel.Reader.convExpr ecx acc entry)) tbl).toList,
        ∀ w, r = .ok w → w.hasFvar = false := by
    intro ecx entries
    induction entries with
    | nil => intro tbl ht; exact ht
    | cons entry rest ih =>
      intro tbl ht
      apply ih
      intro r hr w hw
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact ht r hr w hw
      · exact convExpr_hasFvar_false ht hw
  have hfold : ∀ (ecx : Ix.Kernel.Reader.ECx .anon) (arr : Array Ixon.Expr)
      (tbl : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
      (Id.run do
        let mut t := tbl
        for entry in arr do
          t := t.push (Ix.Kernel.Reader.convExpr ecx t entry)
        return t) =
      arr.toList.foldl (fun acc entry => acc.push (Ix.Kernel.Reader.convExpr ecx acc entry)) tbl := by
    intro ecx arr tbl
    change (forIn arr tbl (fun entry __s => pure (ForInStep.yield (__s.push (Ix.Kernel.Reader.convExpr ecx __s entry)))) : Id _).run = _
    rw [← Array.forIn_toList]
    have hlist : ∀ (l : List Ixon.Expr) (t : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
        (forIn l t (fun entry __s => pure (ForInStep.yield (__s.push (Ix.Kernel.Reader.convExpr ecx __s entry)))) : Id _).run =
        l.foldl (fun acc entry => acc.push (Ix.Kernel.Reader.convExpr ecx acc entry)) t := by
      intro l
      induction l with
      | nil => intro t; rfl
      | cons a rest ih =>
        intro t
        simp only [List.forIn_cons, List.foldl_cons, pure, bind, Id.run]
        exact ih _
    exact hlist arr.toList tbl
  unfold exprReader Ix.Kernel.Reader.MemberReader.read Ix.Kernel.Reader.MemberReader.mk' at h
  have htbl := hinv ⟨readCtx t blob, src, src.univs.map (Ix.Kernel.Reader.convUniv param), self⟩
    src.sharing.toList (Array.mkEmpty src.sharing.size) (by simp)
  rw [← hfold] at htbl
  exact convExpr_hasFvar_false htbl h

private theorem declaredMembers_length {t : RoleTable} {env : Ixon.Env} {b : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat}
    {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))} {data : List Member}
    (h : Declared.DeclaredMembers t env b c ms i inds rows data) :
    data.length = inds.length ∧ rows.length = inds.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

private theorem declaredMembers_getElem {t : RoleTable} {env : Ixon.Env} {b : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat}
    {inds : List Ixon.Inductive} {rows : List (List (CtorRecord .anon))} {data : List Member}
    (h : Declared.DeclaredMembers t env b c ms i inds rows data) {j : Nat} {m : Member}
    (hm : data[j]? = some m) :
    ∃ ind ty xs, inds[j]? = some ind ∧
      m = Declared.fromRecord t b (i + j) ind ty xs ∧
      (exprReader t (fun x => env.blobs.get? x) c id (blockSelf t b ms)).read ind.typ = .ok ty ∧
      ind.ctors.toList.mapM (ctorWireAt t (fun x => env.blobs.get? x) b c ms) = some xs := by
  have hjD : j < data.length := (List.getElem?_eq_some_iff.mp hm).1
  have hjI : j < inds.length := (declaredMembers_length h).1 ▸ hjD
  let ind := inds[j]'hjI
  obtain ⟨ty, xs, hm', hty, hxs⟩ := h.atMember (List.getElem?_eq_getElem hjI)
  have hmEq : m = Declared.fromRecord t b (i + j) ind ty xs := Option.some.inj (hm.symm.trans hm')
  exact ⟨ind, ty, xs, List.getElem?_eq_getElem hjI, hmEq, hty, hxs⟩

private theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by simp at h; subst h; rfl
  | x :: xs, _, h => by
    rw [List.mapM_cons] at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        exact congrArg Nat.succ (mapM_option_length hxs)

private theorem mapM_option_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ {k : Nat} {x : α}, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f x = some y
  | [], _, _, _, _, hx => by simp at hx
  | x0 :: xs, _, h, k, x, hx => by
    rw [List.mapM_cons] at h
    cases hf : f x0 with
    | none => rw [hf] at h; cases h
    | some y0 =>
      rw [hf] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          exact ⟨y0, rfl, hf⟩
        | succ k' =>
          exact mapM_option_getElem hxs hx

private theorem atSlots_length {P : Nat → Ixon.Recursor → Eliminator → Prop}
    {xs : List Ixon.MutConst} {es : List Eliminator}
    (honly : ∀ m ∈ xs, ∃ r, m = .recr r) (h : Declared.AtSlots P xs es) :
    es.length = xs.length := by
  have h1 := congrArg List.length h.1
  simp only [List.length_map] at h1
  have hlenR : ∀ (l : List Ixon.MutConst), (∀ m ∈ l, ∃ r, m = .recr r) → (recordRows l).length = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m rest ih =>
      intro ho
      obtain ⟨r, rfl⟩ := ho m List.mem_cons_self
      exact congrArg Nat.succ (ih fun x hx => ho x (List.mem_cons_of_mem _ hx))
  rw [h1, hlenR xs honly]

/-- Unpacks `Declared.ReadsBlock` and `OrdinaryFamRecRecord` into the non-empty member list
`m0 :: dataRest`, `delta ≤ 1`, `he0`, `hprojRec`, and `hasFvar = false` for all recursor types,
rule RHSes, and constructor types. -/
theorem readsBlock_unpack {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {b₀ bRec : ByteAddr} {ptrBlk : SV} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
    (hrecA : recordOf E₀ (ixAddr b₀) = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs) :
    ∃ (m0 : Member) (dataRest : List Member) (delta : Nat),
      data = m0 :: dataRest ∧
      delta ≤ 1 ∧
      (∀ e0, es[0]? = some e0 →
        e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) ∧
      (∀ (j : Nat) (e : Eliminator), es[j]? = some e →
        ∃ r, recordOf E₀ (memberAddr (ixAddr bRec) j (.recr r)) =
          some (memberProjection (ixAddr bRec) j (.recr r))) ∧
      (∀ e ∈ es, e.type.hasFvar = false ∧ ∀ r ∈ e.rules, r.rhs.hasFvar = false) ∧
      (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, ct.raw.type.hasFvar = false) := by
  obtain ⟨source, members, first, inds, c', rs', delta, flat, entries, last, rows,
    hsrc, hmuts, hfirst, horder, hrecB, hmutsB, hgt1, honlyR, hdelta,
    _, _, _, _, _, hdecl, hslots, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA)
  subst source
  have hcEq : c' = crb := Option.some.inj (hrecB.symm.trans hFamRec.record)
  subst c'
  have hrsEq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec.muts)
  subst rs'
  have hinds0 : inds[0]? = some first := by
    rw [← Array.getElem?_toList, horder, List.getElem?_map] at hfirst
    obtain ⟨ind, hind, heq⟩ := Option.map_eq_some_iff.mp hfirst
    cases Ixon.MutConst.indc.inj heq
    exact hind
  obtain ⟨ty0, xs0, hm0_at, _, _⟩ := hdecl.atMember hinds0
  cases hdata : data with
  | nil => rw [hdata] at hm0_at; cases hm0_at
  | cons m0 dataRest =>
    rw [hdata] at hm0_at hdecl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm0_at
    have hm0_lvls : m0.raw.lvls = first.lvls.toNat := by
      rw [hm0_at]; rfl
    have hlenE : es.length = rs.size := by
      rw [atSlots_length honlyR hslots, Array.length_toList]
    refine ⟨m0, dataRest, delta, rfl, hdelta, ?_, ?_, ?_, ?_⟩
    · intro e0 he0
      have h0lt : 0 < rs.toList.length := by rw [Array.length_toList]; omega
      obtain ⟨r0, hr0⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem (by omega : 0 < rs.size)))
      have h0at : rs.toList[0]? = some (.recr r0) := by
        rw [List.getElem?_eq_getElem h0lt, ← hr0]; rfl
      obtain ⟨e0', he0', hrecIn⟩ := hslots.2 0 r0 h0at
      have he0Eq : e0 = e0' := Option.some.inj (he0.symm.trans he0')
      subst he0Eq
      rw [hrecIn.2.2.1, hm0_lvls]; rfl
    · intro j e he
      have hjE : j < es.length := (List.getElem?_eq_some_iff.mp he).1
      have hjR : j < rs.size := hlenE ▸ hjE
      obtain ⟨r, hr⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem hjR))
      have hrat : rs[j]? = some (.recr r) := by
        rw [Array.getElem?_eq_getElem hjR, ← hr]
      exact ⟨r, hFamRec.members j (.recr r) hrat⟩
    · intro e he
      obtain ⟨j, hj⟩ := List.getElem?_of_mem he
      have hjE : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
      have hjR : j < rs.size := hlenE ▸ hjE
      obtain ⟨r, hr⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem hjR))
      have hrat : rs.toList[j]? = some (.recr r) := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjR, ← hr]
      obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hrat
      have heEq : e = e' := Option.some.inj (hj.symm.trans he')
      subst heEq
      obtain ⟨_, _, _, htyR, _, _, _, _, hrulesR⟩ := hrecIn
      refine ⟨exprReader_read_hasFvar_false htyR, fun rl hrl => ?_⟩
      obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hrl
      have hidxL : idx < r.rules.toList.zipIdx.length :=
        hrulesR.length_eq.symm ▸ (List.getElem?_eq_some_iff.mp hidx).1
      have hrel := (List.forall₂_iff_get.mp hrulesR).2 idx hidxL (List.getElem?_eq_some_iff.mp hidx).1
      simp only [List.get_eq_getElem] at hrel
      have hrlEq : e.rules[idx]'(List.getElem?_eq_some_iff.mp hidx).1 = rl :=
        Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hidx)
      rw [hrlEq] at hrel
      obtain ⟨rhs, hrhs, hrlRhs⟩ := hrel
      have hrlRhsEq : rl.rhs = rhs := by
        rw [hrlRhs]
      rw [hrlRhsEq]
      exact exprReader_read_hasFvar_false hrhs
    · intro m hm ct hct
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      obtain ⟨ind, ty, xs, _, hmEq, _, hxs⟩ := declaredMembers_getElem hdecl hj
      rw [hmEq] at hct
      simp only [Declared.fromRecord, Declared.fieldRows, List.mem_map] at hct
      obtain ⟨x, hx, rfl⟩ := hct
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      have hkI : k < ind.ctors.toList.length := (mapM_option_length hxs) ▸ (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨y, hy, hwire⟩ := mapM_option_getElem hxs (List.getElem?_eq_getElem hkI)
      have hxEq : x = y := Option.some.inj (hk.symm.trans hy)
      subst hxEq
      unfold ctorWireAt at hwire
      cases hr : (exprReader t (fun z => E₀.blobs.get? z) c id (blockSelf t (ixAddr b₀) members)).read
          (ind.ctors.toList[k]'hkI).typ with
      | error _ => rw [hr] at hwire; simp [Except.toOption] at hwire
      | ok tyC =>
        rw [hr] at hwire
        simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwire
        rw [← hwire]
        exact exprReader_read_hasFvar_false hr

/-- **Conjunct 6 of `UniformFamilyEndToEndBridge`**: every constant in `Declared.block data es`
is named at a `ConstAddrOf` address of `(ixAddr b₀, c)` or `(ixAddr bRec, crb)`. -/
theorem declaredBlock_names_subset_constAddr
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {b₀ bRec : ByteAddr} {ptrBlk : SV} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
    (hrecA : recordOf E₀ (ixAddr b₀) = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs) :
    ∀ ci₀ ∈ Declared.block data es,
      ∃ x, (ConstAddrOf (ixAddr b₀) c x ∨ ConstAddrOf (ixAddr bRec) crb x) ∧ ci₀.name = keyOf t x := by
  obtain ⟨_, _, _, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨source, members, first, inds, c', rs', delta, flat, entries, last, rows,
    hsrc, hmuts, _, horder, hrecB, hmutsB, _, honlyR, _,
    _, _, _, _, _, hdecl, hslots, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA)
  subst hsrcEq
  have hcEq : c' = crb := Option.some.inj (hrecB.symm.trans hFamRec.record)
  subst hcEq
  have hrsEq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec.muts)
  subst rs'
  have hlenE : es.length = rs.size := by
    rw [atSlots_length honlyR hslots, Array.length_toList]
  intro ci₀ hci₀
  unfold Declared.block at hci₀
  rcases List.mem_append.mp hci₀ with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h1
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      obtain ⟨ind, ty, xs, hindJ, hmEq, _, _⟩ := declaredMembers_getElem hdecl hj
      have hmsJ : members[j]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
      refine ⟨memberAddr (ixAddr b₀) j (.indc ind), Or.inl (Or.inr ⟨members, j, .indc ind, hmuts, hmsJ, Or.inl rfl⟩), ?_⟩
      rw [hmEq]; simp only [Declared.fromRecord, Member.cv, ConstantInfo.name, ConstantInfo.toConstantVal, Nat.zero_add]
    · obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp h2
      obtain ⟨fr, hfr_flat, rfl⟩ := List.mem_map.mp hct
      obtain ⟨m, hm, hfr_m⟩ := List.mem_flatMap.mp hfr_flat
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hfr_m
      have hcidx := (hctorFields m hm k fr hk).1
      obtain ⟨ind, ty, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem hdecl hj
      have hmsJ : members[j]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
      have hkLt : k < ind.ctors.size := by
        have hkM : k < m.ctors.length := (List.getElem?_eq_some_iff.mp hk).1
        rw [hmEq] at hkM
        simp only [Declared.fromRecord, Declared.fieldRows, List.length_map, mapM_option_length hxs,
          Array.length_toList] at hkM
        exact hkM
      have hfrKey : fr.key = keyOf t (ctorAddr (ixAddr b₀) j k) := by
        have h1 : (m.ctors[k]?) = some fr := hk
        rw [hmEq] at h1
        simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map, Nat.zero_add] at h1
        obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp h1
        change keyOf t (ctorAddr (ixAddr b₀) j x.cidx) = keyOf t (ctorAddr (ixAddr b₀) j k)
        rw [show x.cidx = k from hcidx]
      refine ⟨ctorAddr (ixAddr b₀) j k,
        Or.inl (Or.inr ⟨members, j, .indc ind, hmuts, hmsJ, Or.inr ⟨ind, k, rfl, hkLt, rfl⟩⟩), ?_⟩
      exact hfrKey
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h3
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    have hjR : j < rs.size := hlenE ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨r, hr⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem hjR))
    have hrat : rs.toList[j]? = some (.recr r) := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjR, ← hr]
    obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hrat
    have heEq : e = e' := Option.some.inj (hj.symm.trans he')
    subst heEq
    have hrat' : rs[j]? = some (.recr r) := by rwa [Array.getElem?_toList] at hrat
    refine ⟨memberAddr (ixAddr bRec) j (.recr r),
      Or.inr (Or.inr ⟨rs, j, .recr r, hmutsB, hrat', Or.inl rfl⟩), ?_⟩
    exact hrecIn.1

/-- **Conjunct 4 of `UniformFamilyEndToEndBridge`**: the constant names of
`Declared.block data es` are pairwise distinct (`Nodup`), using `t.wf = true` (`Core.keyOf_inj`)
and the distinctness of projection records stored in `E₀`. -/
theorem declaredBlock_names_nodup
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {b₀ bRec : ByteAddr} {ptrBlk : SV} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {data : List Member} {es : List Eliminator}
    (htwf : t.wf = true)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
    (hrecA : recordOf E₀ (ixAddr b₀) = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs)
    (hmemLt : data.length < UInt64.size)
    (hctorLt : ∀ m ∈ data, m.ctors.length < UInt64.size)
    (hrecLt : es.length < UInt64.size)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j)) :
    ((Declared.block data es).map (·.name)).Nodup := by
  obtain ⟨_, _, _, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨source, members, first, inds, c', rs', _, _, _, _, _,
    hsrc, hmuts, _, horder, hrecB, hmutsB, _, honlyR, _,
    _, _, _, _, _, hdecl, hslots, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA)
  subst source
  have hcEq : c' = crb := Option.some.inj (hrecB.symm.trans hFamRec.record)
  subst c'
  have hrsEq : rs' = rs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hFamRec.muts)
  subst rs'
  have hlenE : es.length = rs.size := by
    rw [atSlots_length honlyR hslots, Array.length_toList]
  have hu64_inj : ∀ {a b : Nat}, a < UInt64.size → b < UInt64.size → a.toUInt64 = b.toUInt64 → a = b := by
    intro a b ha hb h
    have h1 := congrArg UInt64.toNat h
    simp only [Nat.toUInt64, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat] at h1
    change a % UInt64.size = b % UInt64.size at h1
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  -- Key facts: each entry in inds, ctors, recs has a projection record in `E₀` with unique tag/index
  have hIndKey : ∀ j (hj : j < data.length),
      ∃ ind, members[j]? = some (.indc ind) ∧
        (data[j]'hj).key = keyOf t (memberAddr (ixAddr b₀) j (.indc ind)) ∧
        recordOf E₀ (memberAddr (ixAddr b₀) j (.indc ind)) =
          some (memberProjection (ixAddr b₀) j (.indc ind)) := by
    intro j hj
    obtain ⟨ind, ty, xs, hindJ, hmEq, _, _⟩ := declaredMembers_getElem hdecl (List.getElem?_eq_getElem hj)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
    refine ⟨ind, hmsJ, ?_, (hmembersA members hmuts j (.indc ind) hmsJ).1⟩
    rw [hmEq]; simp only [Declared.fromRecord, Nat.zero_add]
  have hCtorKey : ∀ j (hj : j < data.length) k (hk : k < (data[j]'hj).ctors.length),
      ((data[j]'hj).ctors[k]'hk).key = keyOf t (ctorAddr (ixAddr b₀) j k) ∧
      recordOf E₀ (ctorAddr (ixAddr b₀) j k) = some (constructorProjection (ixAddr b₀) j k) := by
    intro j hj k hk
    have hmMem : data[j]'hj ∈ data := List.getElem_mem hj
    have hcidx := (hctorFields _ hmMem k _ (List.getElem?_eq_getElem hk)).1
    obtain ⟨ind, ty, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem hdecl (List.getElem?_eq_getElem hj)
    have hmsJ : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
    have hkLt : k < ind.ctors.size := by
      have hkM : k < (data[j]'hj).ctors.length := hk
      rw [hmEq] at hkM
      simp only [Declared.fromRecord, Declared.fieldRows, List.length_map, mapM_option_length hxs,
        Array.length_toList] at hkM
      exact hkM
    have hkey : ((data[j]'hj).ctors[k]'hk).key = keyOf t (ctorAddr (ixAddr b₀) j k) := by
      let fr := (data[j]'hj).ctors[k]'hk
      have h1 : (data[j]'hj).ctors[k]? = some fr := List.getElem?_eq_getElem hk
      rw [hmEq] at h1
      simp only [Declared.fromRecord, Declared.fieldRows, List.getElem?_map, Nat.zero_add] at h1
      obtain ⟨x, _, hfx⟩ := Option.map_eq_some_iff.mp h1
      change fr.key = keyOf t (ctorAddr (ixAddr b₀) j k)
      rw [← hfx]
      change keyOf t (ctorAddr (ixAddr b₀) j x.cidx) = keyOf t (ctorAddr (ixAddr b₀) j k)
      have hxeq : x.cidx = k := by
        have := congrArg (fun f : FieldRow => f.raw.cidx) hfx
        exact this.trans hcidx
      rw [hxeq]
    exact ⟨hkey, (hmembersA members hmuts j (.indc ind) hmsJ).2 ind k rfl hkLt⟩
  have hRecKey : ∀ j (hj : j < es.length),
      ∃ r, (es[j]'hj).key = keyOf t (memberAddr (ixAddr bRec) j (.recr r)) ∧
        recordOf E₀ (memberAddr (ixAddr bRec) j (.recr r)) =
          some (memberProjection (ixAddr bRec) j (.recr r)) := by
    intro j hj
    have hjR : j < rs.size := hlenE ▸ hj
    obtain ⟨r, hr⟩ := honlyR _ (Array.mem_toList_iff.mpr (Array.getElem_mem hjR))
    have hrat : rs.toList[j]? = some (.recr r) := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjR, ← hr]
    obtain ⟨e', he', hrecIn⟩ := hslots.2 j r hrat
    have heEq : es[j]'hj = e' := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans he')
    have hrat' : rs[j]? = some (.recr r) := by rwa [Array.getElem?_toList] at hrat
    exact ⟨r, by rw [heEq]; exact hrecIn.1, hFamRec.members j (.recr r) hrat'⟩
  -- Prove each of the 3 sublists is Nodup and pairwise disjoint
  have hnd_inds : ((data.map fun m => ConstantInfo.indInfo m.cv {}).map (·.name)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [Fin.mk.injEq]
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hEq
    obtain ⟨ind1, _, hk1, hr1⟩ := hIndKey i hi
    obtain ⟨ind2, _, hk2, hr2⟩ := hIndKey j hj
    change (data[i]'hi).key = (data[j]'hj).key at hEq
    rw [hk1, hk2] at hEq
    have haddr := Core.keyOf_inj htwf hEq
    rw [haddr] at hr1
    have hcEq := Option.some.inj (hr1.symm.trans hr2)
    have hinfo := congrArg Ixon.Constant.info hcEq
    have hidx := congrArg Ixon.InductiveProj.idx (Ixon.ConstantInfo.iPrj.inj hinfo)
    exact hu64_inj (by omega) (by omega) hidx
  have hnd_recs : ((es.map fun r => ConstantInfo.recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2).map (·.name)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [Fin.mk.injEq]
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hEq
    obtain ⟨r1, hk1, hr1⟩ := hRecKey i hi
    obtain ⟨r2, hk2, hr2⟩ := hRecKey j hj
    change (es[i]'hi).key = (es[j]'hj).key at hEq
    rw [hk1, hk2] at hEq
    have haddr := Core.keyOf_inj htwf hEq
    rw [haddr] at hr1
    have hcEq := Option.some.inj (hr1.symm.trans hr2)
    have hinfo := congrArg Ixon.Constant.info hcEq
    have hidx := congrArg Ixon.RecursorProj.idx (Ixon.ConstantInfo.rPrj.inj hinfo)
    exact hu64_inj (by omega) (by omega) hidx
  have hnd_ctors : (((Declared.ctors data).map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2).map (·.name)).Nodup := by
    have hflatEq : ∀ (ms : List Member),
        (((Declared.ctors ms).map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2).map (·.name)) =
        (ms.map fun m => m.ctors.map FieldRow.key).flatten := by
      intro ms
      induction ms with
      | nil => rfl
      | cons m rest ih =>
        unfold Declared.ctors at ih ⊢
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons, ih]
        congr 1
        simp [List.map_map, Function.comp_def, FieldRow.split, FieldRow.cv,
          ConstantInfo.name, ConstantInfo.toConstantVal]
    rw [hflatEq data, List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      have hjD : j < data.length := (List.getElem?_eq_some_iff.mp hj).1
      have hmEq : data[j]'hjD = m := Option.some.inj ((List.getElem?_eq_getElem hjD).symm.trans hj)
      rw [← hmEq, List.nodup_iff_injective_getElem]
      intro ⟨k1, hk1⟩ ⟨k2, hk2⟩ hEq
      simp only [Fin.mk.injEq]
      simp only [List.length_map] at hk1 hk2
      simp only [List.getElem_map] at hEq
      obtain ⟨hkey1, hrec1⟩ := hCtorKey j hjD k1 hk1
      obtain ⟨hkey2, hrec2⟩ := hCtorKey j hjD k2 hk2
      rw [hkey1, hkey2] at hEq
      have haddr := Core.keyOf_inj htwf hEq
      rw [haddr] at hrec1
      have hcEq := Option.some.inj (hrec1.symm.trans hrec2)
      have hinfo := congrArg Ixon.Constant.info hcEq
      have hcidx := congrArg Ixon.ConstructorProj.cidx (Ixon.ConstantInfo.cPrj.inj hinfo)
      have hlt : (data[j]'hjD).ctors.length < UInt64.size :=
        hctorLt (data[j]'hjD) (List.getElem_mem hjD)
      exact hu64_inj (by omega) (by omega) hcidx
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map]
      intro key hki hkj
      obtain ⟨fr1, hfr1, rfl⟩ := List.mem_map.mp hki
      obtain ⟨fr2, hfr2, hkeyEq⟩ := List.mem_map.mp hkj
      obtain ⟨k1, hk1⟩ := List.getElem?_of_mem hfr1
      obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hfr2
      have hk1L : k1 < (data[i]'hi).ctors.length := (List.getElem?_eq_some_iff.mp hk1).1
      have hk2L : k2 < (data[j]'hj).ctors.length := (List.getElem?_eq_some_iff.mp hk2).1
      have hfr1Eq : (data[i]'hi).ctors[k1]'hk1L = fr1 :=
        Option.some.inj ((List.getElem?_eq_getElem hk1L).symm.trans hk1)
      have hfr2Eq : (data[j]'hj).ctors[k2]'hk2L = fr2 :=
        Option.some.inj ((List.getElem?_eq_getElem hk2L).symm.trans hk2)
      obtain ⟨hkey1, hrec1⟩ := hCtorKey i hi k1 hk1L
      obtain ⟨hkey2, hrec2⟩ := hCtorKey j hj k2 hk2L
      rw [hfr1Eq] at hkey1
      rw [hfr2Eq] at hkey2
      rw [hkey1, hkey2] at hkeyEq
      have haddr := Core.keyOf_inj htwf hkeyEq.symm
      rw [haddr] at hrec1
      have hcEq := Option.some.inj (hrec1.symm.trans hrec2)
      have hinfo := congrArg Ixon.Constant.info hcEq
      have hidx := congrArg Ixon.ConstructorProj.idx (Ixon.ConstantInfo.cPrj.inj hinfo)
      have hij := hu64_inj (by omega) (by omega) hidx
      omega
  -- Combine the 3 sublists using pairwise disjointness (iPrj vs cPrj vs rPrj)
  have hdisj_ic : ∀ k ∈ ((data.map fun m => ConstantInfo.indInfo m.cv {}).map (·.name)),
      ∀ k' ∈ (((Declared.ctors data).map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2).map (·.name)),
      k ≠ k' := by
    intro k hk k' hk' heq
    subst heq
    obtain ⟨ci1, hci1, rfl⟩ := List.mem_map.mp hk
    obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hci1
    obtain ⟨j1, hj1⟩ := List.getElem?_of_mem hm1
    have hj1D : j1 < data.length := (List.getElem?_eq_some_iff.mp hj1).1
    obtain ⟨ind1, _, hkey1, hrec1⟩ := hIndKey j1 hj1D
    have hm1Eq : data[j1]'hj1D = m1 := Option.some.inj ((List.getElem?_eq_getElem hj1D).symm.trans hj1)
    rw [hm1Eq] at hkey1
    obtain ⟨ci2, hci2, hname2⟩ := List.mem_map.mp hk'
    obtain ⟨ct2, hct2, rfl⟩ := List.mem_map.mp hci2
    obtain ⟨fr2, hfr2_flat, rfl⟩ := List.mem_map.mp hct2
    obtain ⟨m2, hm2, hfr2⟩ := List.mem_flatMap.mp hfr2_flat
    obtain ⟨j2, hj2⟩ := List.getElem?_of_mem hm2
    have hj2D : j2 < data.length := (List.getElem?_eq_some_iff.mp hj2).1
    have hm2Eq : data[j2]'hj2D = m2 := Option.some.inj ((List.getElem?_eq_getElem hj2D).symm.trans hj2)
    rw [← hm2Eq] at hfr2
    obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hfr2
    have hk2L : k2 < (data[j2]'hj2D).ctors.length := (List.getElem?_eq_some_iff.mp hk2).1
    obtain ⟨hkey2, hrec2⟩ := hCtorKey j2 hj2D k2 hk2L
    have hfr2Eq : (data[j2]'hj2D).ctors[k2]'hk2L = fr2 :=
      Option.some.inj ((List.getElem?_eq_getElem hk2L).symm.trans hk2)
    rw [hfr2Eq] at hkey2
    change fr2.key = m1.key at hname2
    rw [hkey1, hkey2] at hname2
    have haddr := Core.keyOf_inj htwf hname2.symm
    rw [haddr] at hrec1
    have hcEq := Option.some.inj (hrec1.symm.trans hrec2)
    exact nomatch (congrArg Ixon.Constant.info hcEq)
  have hdisj_ir : ∀ k ∈ ((data.map fun m => ConstantInfo.indInfo m.cv {}).map (·.name)),
      ∀ k' ∈ ((es.map fun r => ConstantInfo.recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2).map (·.name)),
      k ≠ k' := by
    intro k hk k' hk' heq
    subst heq
    obtain ⟨ci1, hci1, rfl⟩ := List.mem_map.mp hk
    obtain ⟨m1, hm1, rfl⟩ := List.mem_map.mp hci1
    obtain ⟨j1, hj1⟩ := List.getElem?_of_mem hm1
    have hj1D : j1 < data.length := (List.getElem?_eq_some_iff.mp hj1).1
    obtain ⟨ind1, _, hkey1, hrec1⟩ := hIndKey j1 hj1D
    have hm1Eq : data[j1]'hj1D = m1 := Option.some.inj ((List.getElem?_eq_getElem hj1D).symm.trans hj1)
    rw [hm1Eq] at hkey1
    obtain ⟨ci2, hci2, hname2⟩ := List.mem_map.mp hk'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.mp hci2
    obtain ⟨j2, hj2⟩ := List.getElem?_of_mem he2
    have hj2E : j2 < es.length := (List.getElem?_eq_some_iff.mp hj2).1
    obtain ⟨r2, hkey2, hrec2⟩ := hRecKey j2 hj2E
    have he2Eq : es[j2]'hj2E = e2 := Option.some.inj ((List.getElem?_eq_getElem hj2E).symm.trans hj2)
    rw [he2Eq] at hkey2
    change e2.key = m1.key at hname2
    rw [hkey1, hkey2] at hname2
    have haddr := Core.keyOf_inj htwf hname2.symm
    rw [haddr] at hrec1
    have hcEq := Option.some.inj (hrec1.symm.trans hrec2)
    exact nomatch (congrArg Ixon.Constant.info hcEq)
  have hdisj_cr : ∀ k ∈ (((Declared.ctors data).map fun c => ConstantInfo.ctorInfo c.1 c.2.1 c.2.2).map (·.name)),
      ∀ k' ∈ ((es.map fun r => ConstantInfo.recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2).map (·.name)),
      k ≠ k' := by
    intro k hk k' hk' heq
    subst heq
    obtain ⟨ci1, hci1, rfl⟩ := List.mem_map.mp hk
    obtain ⟨ct1, hct1, rfl⟩ := List.mem_map.mp hci1
    obtain ⟨fr1, hfr1_flat, rfl⟩ := List.mem_map.mp hct1
    obtain ⟨m1, hm1, hfr1⟩ := List.mem_flatMap.mp hfr1_flat
    obtain ⟨j1, hj1⟩ := List.getElem?_of_mem hm1
    have hj1D : j1 < data.length := (List.getElem?_eq_some_iff.mp hj1).1
    have hm1Eq : data[j1]'hj1D = m1 := Option.some.inj ((List.getElem?_eq_getElem hj1D).symm.trans hj1)
    rw [← hm1Eq] at hfr1
    obtain ⟨k1, hk1⟩ := List.getElem?_of_mem hfr1
    have hk1L : k1 < (data[j1]'hj1D).ctors.length := (List.getElem?_eq_some_iff.mp hk1).1
    obtain ⟨hkey1, hrec1⟩ := hCtorKey j1 hj1D k1 hk1L
    have hfr1Eq : (data[j1]'hj1D).ctors[k1]'hk1L = fr1 :=
      Option.some.inj ((List.getElem?_eq_getElem hk1L).symm.trans hk1)
    rw [hfr1Eq] at hkey1
    obtain ⟨ci2, hci2, hname2⟩ := List.mem_map.mp hk'
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.mp hci2
    obtain ⟨j2, hj2⟩ := List.getElem?_of_mem he2
    have hj2E : j2 < es.length := (List.getElem?_eq_some_iff.mp hj2).1
    obtain ⟨r2, hkey2, hrec2⟩ := hRecKey j2 hj2E
    have he2Eq : es[j2]'hj2E = e2 := Option.some.inj ((List.getElem?_eq_getElem hj2E).symm.trans hj2)
    rw [he2Eq] at hkey2
    change e2.key = fr1.key at hname2
    rw [hkey1, hkey2] at hname2
    have haddr := Core.keyOf_inj htwf hname2.symm
    rw [haddr] at hrec1
    have hcEq := Option.some.inj (hrec1.symm.trans hrec2)
    exact nomatch (congrArg Ixon.Constant.info hcEq)
  unfold Declared.block
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨hnd_inds, hnd_ctors, hdisj_ic⟩, hnd_recs, fun k hk k' hk' => ?_⟩
  rcases List.mem_append.mp hk with h1 | h2
  · exact hdisj_ir k h1 k' hk'
  · exact hdisj_cr k h2 k' hk'

/-- **Inductive & constructor half of Conjunct 5 of `UniformFamilyEndToEndBridge`**: every
`ConstAddrOf (ixAddr b₀) c x` reads to its corresponding entry in `Declared.block data es`. -/
theorem declaredBlock_reads_ind_ctor
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {b₀ bRec : ByteAddr} {ptrBlk : SV} {c : Ixon.Constant}
    {data : List Member} {es : List Eliminator}
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk data es)
    (hrecA : recordOf E₀ (ixAddr b₀) = some c)
    (hmemLt : data.length < UInt64.size)
    (hctorLt : ∀ m ∈ data, m.ctors.length < UInt64.size)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j)) :
    ∀ x, ConstAddrOf (ixAddr b₀) c x →
      ∃ ci₀ ∈ Declared.block data es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀ := by
  obtain ⟨_, _, _, hctorFields⟩ := readsBlock_member_ctor_fields hread
  obtain ⟨source, members, first, inds, c', rs', _, _, _, _, _,
    hsrc, hmuts, _, horder, _, _, _, _, _,
    _, _, _, _, _, hdecl, _, _, _, _, _⟩ := hread
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA)
  subst source
  have hu64_nat : ∀ {n : Nat}, n < UInt64.size → n.toUInt64.toNat = n := by
    intro n hn
    simp only [Nat.toUInt64, UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  intro x hx
  rcases hx with ⟨_, hstand⟩ | ⟨ms, i, m, hms, hmi, hmem | ⟨ind, k, rfl, hkLt, rfl⟩⟩
  · unfold Standalone at hstand
    rw [hmuts] at hstand
    rcases hstand with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · have hmsEq : ms = members := Ixon.ConstantInfo.muts.inj (hms.symm.trans hmuts)
    subst ms
    have hmiList : members.toList[i]? = some m := by rwa [Array.getElem?_toList]
    rw [horder, List.getElem?_map] at hmiList
    obtain ⟨ind, hindI, rfl⟩ := Option.map_eq_some_iff.mp hmiList
    obtain ⟨ty, xs, hmAt, htyR, _⟩ := hdecl.atMember hindI
    rw [Nat.zero_add] at hmAt
    subst hmem
    have hmemBlock : ConstantInfo.indInfo (Declared.fromRecord t (ixAddr b₀) i ind ty xs).cv {} ∈
        Declared.block data es := by
      unfold Declared.block
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_of_getElem? hmAt)))
    have hiLt : i < UInt64.size := by
      have hiD : i < data.length := (List.getElem?_eq_some_iff.mp hmAt).1
      omega
    have hproj := (hmembersA members hmuts i (.indc ind) hmi).1
    refine ⟨_, hmemBlock, rfl, memberProjection (ixAddr b₀) i (.indc ind), hproj, ?_⟩
    show ReadsRecord t (recordOf E₀) (fun z => E₀.blobs.get? z) (memberAddr (ixAddr b₀) i (.indc ind))
      (memberProjection (ixAddr b₀) i (.indc ind))
      (.indInfo (Declared.fromRecord t (ixAddr b₀) i ind ty xs).cv {})
      (.iPrj ⟨i.toUInt64, ixAddr b₀⟩)
    refine ⟨c, members, ind, ⟨hrecA, hmuts, ?_, ?_, ?_, hlogA⟩, ty, {}, htyR, rfl⟩
    · simpa [hu64_nat hiLt] using hmi
    · simp [memberProjection, hu64_nat hiLt]
    · simp [memberAddr, hu64_nat hiLt]
  · have hmsEq : ms = members := Ixon.ConstantInfo.muts.inj (hms.symm.trans hmuts)
    subst ms
    have hmiList : members.toList[i]? = some (.indc ind) := by rwa [Array.getElem?_toList]
    rw [horder, List.getElem?_map] at hmiList
    obtain ⟨ind', hindI, heqInd⟩ := Option.map_eq_some_iff.mp hmiList
    cases Ixon.MutConst.indc.inj heqInd
    obtain ⟨ty, xs, hmAt, _, hxs⟩ := hdecl.atMember hindI
    rw [Nat.zero_add] at hmAt
    have hkList : ind.ctors.toList[k]? = some (ind.ctors[k]'hkLt) := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hkLt]
    obtain ⟨ctRec, hxsK, hwire⟩ := mapM_option_getElem hxs hkList
    let mMem := Declared.fromRecord t (ixAddr b₀) i ind ty xs
    let fr : FieldRow := ⟨keyOf t (ctorAddr (ixAddr b₀) i ctRec.cidx), ctRec⟩
    have hfrAt : mMem.ctors[k]? = some fr := by
      simp [mMem, Declared.fromRecord, Declared.fieldRows, List.getElem?_map, hxsK, fr]
    have hcidx : ctRec.cidx = k :=
      (hctorFields mMem (List.mem_of_getElem? hmAt) k fr hfrAt).1
    have hctMem : ConstantInfo.ctorInfo fr.split.1 fr.split.2.1 fr.split.2.2 ∈
        Declared.block data es := by
      unfold Declared.block Declared.ctors
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr
        ⟨mMem, List.mem_of_getElem? hmAt, List.mem_of_getElem? hfrAt⟩))
    have hiLt : i < UInt64.size := by
      have hiD : i < data.length := (List.getElem?_eq_some_iff.mp hmAt).1
      omega
    have hkU64 : k < UInt64.size := by
      have hkM : k < mMem.ctors.length := (List.getElem?_eq_some_iff.mp hfrAt).1
      have hlt := hctorLt mMem (List.mem_of_getElem? hmAt)
      omega
    have hproj := (hmembersA members hmuts i (.indc ind) hmi).2 ind k rfl hkLt
    unfold ctorWireAt at hwire
    cases hreadC : (exprReader t (fun z => E₀.blobs.get? z) c id (blockSelf t (ixAddr b₀) members)).read
        (ind.ctors[k]'hkLt).typ with
    | error _ => rw [hreadC] at hwire; simp [Except.toOption] at hwire
    | ok tyC =>
      rw [hreadC] at hwire
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hwire
      have hctCidx : (ind.ctors[k]'hkLt).cidx.toNat = k := by
        have := congrArg Ix.Kernel.Inductives.Gate.CtorRecord.cidx hwire
        exact this.trans hcidx
      refine ⟨_, hctMem,
        by simp [fr, FieldRow.split, FieldRow.cv, ConstantInfo.name, ConstantInfo.toConstantVal, hcidx],
        constructorProjection (ixAddr b₀) i k, hproj, ?_⟩
      show ReadsRecord t (recordOf E₀) (fun z => E₀.blobs.get? z) (ctorAddr (ixAddr b₀) i k)
        (constructorProjection (ixAddr b₀) i k)
        (.ctorInfo fr.split.1 fr.split.2.1 fr.split.2.2)
        (.cPrj ⟨i.toUInt64, k.toUInt64, ixAddr b₀⟩)
      refine ⟨c, members, ind, ind.ctors[k]'hkLt, hrecA, hmuts, ?_, ?_, ?_, ?_, ?_, hlogA,
        tyC, hreadC, ?_⟩
      · simpa [hu64_nat hiLt] using hmi
      · simp [hu64_nat hkU64]
      · simpa [hu64_nat hkU64] using hctCidx
      · simp [constructorProjection, hu64_nat hiLt, hu64_nat hkU64]
      · simp [ctorAddr, hu64_nat hiLt, hu64_nat hkU64]
      · simp only [fr, FieldRow.split, FieldRow.cv, ← hwire, Ix.Kernel.Reader.ctorRecordOf, hctCidx]

/-- **Freshness excludes `reservedBasisNames`**: if `envT` stores every reserved basis constant
and `envT.consts ⊆ env.consts`, then any key fresh in `env` satisfies
`reservedBasisNames.contains k = false`. -/
theorem reservedBasisNames_false_of_fresh {envT env : Env .anon} {k : Key .anon}
    (hext : ∀ ci ∈ envT.consts, ci ∈ env.consts)
    (hbasis : ∀ bk ∈ reservedBasisNames, (envT.find? bk).isSome = true)
    (hfresh : env.find? k = none) :
    reservedBasisNames.contains k = false := by
  cases hc : reservedBasisNames.contains k with
  | false => rfl
  | true =>
    exfalso
    have hmem : k ∈ reservedBasisNames := List.contains_iff_mem.mp hc
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hbasis k hmem)
    have hmemE : ci ∈ env.consts := hext ci (Env.find?_mem hci)
    have hsome : (env.find? k).isSome = true := by
      unfold Env.find?
      exact List.find?_isSome.mpr ⟨ci, hmemE, beq_iff_eq.mpr (Env.find?_name hci)⟩
    rw [hfresh] at hsome
    exact nomatch hsome

#guard_kernel_axioms IxVM_A.Ordinary.exprReader_read_hasFvar_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.readsBlock_unpack [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declaredBlock_names_subset_constAddr [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declaredBlock_names_nodup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declaredBlock_reads_ind_ctor [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.reservedBasisNames_false_of_fresh [propext, Quot.sound]

/-! ## Section 3: Stage hooks & `UniformFamilyEndToEndBridge` assembly -/

/-- Minimal residual context and stage-1..4 hooks for a modeled family `(A, c, rb, crb)` after
`OrdinaryGateAt`, `OrdinaryFamRecRecord`, `RunStore`, `Bounded`, `TopGraph.members`, `TableShape.pins`,
and `blockRouteJ_storedAs` have discharged Stage 0, `Declared.ReadsBlock`, `DeclaredElimination`,
`Nodup`, `ConstAddrOf` provenance, `Reads` for inductives/constructors, `reservedBasisNames`
freshness, and `StoredAs` for `BlockRouteJ`. -/
structure OrdinaryFamilyStageHooks (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) (lim : Option Nat) : Prop where
  /-- Recursor `Reads` witness for each slot of `crb` (connecting `RecInput` to `RecReads`). -/
  recReads : ∀ (b₀ bRec : ByteAddr) (ptrBlk : SV) (m0 : Member) (dataRest : List Member)
      (es : List Eliminator),
    ixAddr b₀ = A → ixAddr bRec = rb →
    Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
    ∀ x, ConstAddrOf rb crb x →
      ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀
  /-- Per-step context invariants and Stage 1–4 circuit-to-kernel hooks at `cS = ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩`. -/
  atEnv : ∀ (env : Env .anon) (b₀ bRec : ByteAddr) (ptrBlk : SV)
      (m0 : Member) (dataRest : List Member) (es : List Eliminator) (delta : Nat),
    ixAddr b₀ = A → ixAddr bRec = rb →
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
    DeclaredElimination (m0 :: dataRest) es →
    delta ≤ 1 →
    (∀ e0, es[0]? = some e0 → e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) →
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    ∃ (annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon))
      (srtPinC : Env .anon → Nat → Expr .anon → Option Level)
      (annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)),
      Ix.Kernel.Open.StoreInv env ∧
      Core.CoreEnvFacts cS.toCtx ∧
      Core.ScopedLoadFacts cS ∧
      Core.CoreGood cS calls ∧
      (∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u) ∧
      (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
        Declared.Returns (m0.raw.params + ct.raw.fields) ct.raw.type m.key m0.raw.lvls) ∧
      (m0 :: dataRest).length < UInt64.size ∧
      (∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size) ∧
      es.length < UInt64.size ∧
      (∀ env' d e e', annPinC env' d e = some e' → rulesJ.annot env' d e e') ∧
      (∀ env' d e ty, infPinC env' d e = some ty → rulesJ.infer env' d e ty) ∧
      (∀ env' d e ty, infPinC env' d e = some ty → ∃ u, rulesJ.sort env' d ty u) ∧
      (∀ env' d ty u, srtPinC env' d ty = some u → rulesJ.sort env' d ty u) ∧
      (∀ env' d e e', annPinR env' d e = some e' → rulesJ.annot env' d e e') ∧
      (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, ct.raw.type.looseBVarsBounded 0 = true) ∧
      (∀ (p₀ : BlockParts .anon),
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        p₀.members = (m0 :: dataRest).map Member.shape →
        p₀.nP = m0.raw.params →
        p₀.lps = List.range m0.raw.lvls →
        p₀.large = (delta == 1) →
        ∃ (csOrig csPeers : List (Call F)) (h₀ h₀' h₁ h₁' : Heap F)
          (rc₀ block originals np₀ nl₀ outOrig : SV)
          (rc₁ typeAddrs nl₁ lvl0 outPeers : SV) (ℓ0 : KLevel)
          (bytes : ByteArray) (src : Ixon.Constant) (ms : Array Ixon.MutConst)
          (inds : List Ixon.Inductive) (xs : List ByteAddr)
          (blob : _root_.Address → Option ByteArray),
          Core.RCRep cS.t cS.lim h₀ rc₀ ∧
          Core.RCRep cS.t cS.lim h₁ rc₁ ∧
          RepKLevel h₁ ℓ0 lvl0 ∧
          Bounded calls ∧
          ¬ HashConflict calls ∧
          BlobCoverage calls blob ∧
          Hashed calls bytes ∧
          _root_.Address.blake3Pure bytes = ixAddr b₀ ∧
          Ixon.deConstantExact bytes = .ok src ∧
          src.info = .muts ms ∧
          ms.size < 2 ^ 39 ∧
          ms.toList = inds.map .indc ∧
          (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
            ⟨Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m, #[], #[], #[], #[]⟩)) ∧
          AddressRef h₀ b₀ block ∧
          RepList addrListEnum AddressRef h₀ xs originals ∧
          RepList addrListEnum AddressRef h₁ xs typeAddrs ∧
          xs.length = ms.size ∧
          xs.map ixAddr = (ms.toList.mapIdx fun i m =>
            Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m)) ∧
          (∀ cl ∈ csOrig, cl ∈ calls) ∧
          ObsFn Obs.W "KernelModeled::check_originals"
            [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig ∧
          (∀ cl ∈ csPeers, cl ∈ calls) ∧
          ObsFn Obs.W "KernelModeled::peers_agree"
            [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers ∧
          (∀ j (hj : j < (m0 :: dataRest).length),
            ∃ ind, inds[j]? = some ind ∧
              p₀.nP = ind.params.toNat ∧
              (m0 :: dataRest)[j].key = Core.keyOf cS.t (memberAddr (ixAddr b₀) j (.indc ind)) ∧
              (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
              (exprReader cS.t blob src id (blockSelf cS.t (ixAddr b₀) ms)).read ind.typ =
                .ok (m0 :: dataRest)[j].type) ∧
          (∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none)) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
        p₀.members = (m0 :: dataRest).map Member.shape →
        p₀.nP = m0.raw.params →
        p₀.lps = List.range m0.raw.lvls →
        p₀.large = (delta == 1) →
        ∀ added : List (ConstantInfo .anon),
          env₁ = ⟨added ++ cS.env.consts⟩ →
          (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
          NewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let cS₁ := liftScopedCtx cS env₁
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
        p₀.members = (m0 :: dataRest).map Member.shape →
        p₀.nP = m0.raw.params →
        p₀.lps = List.range m0.raw.lvls →
        p₀.large = (delta == 1) →
        cvTas.length = p.members.length →
        Core.CoreEnvFacts cS₁.toCtx →
        Core.ScopedLoadFacts cS₁ →
        ∃ (ind_lvl : KLevel),
          (∀ m u d, (m0 :: dataRest)[0]? = some m →
            EndsAt (m.raw.params + m.raw.indices) m.type u →
            (d == (1 : Nat)) = u.isNeverZero →
            p.large = (d == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u) ∧
          m0.raw.lvls < 4294967296 ∧
          p.nP < 72057594037927936 ∧
          Core.LvEq p.resSort ind_lvl ∧
          p.isProp = (Level.isEquiv p.resSort .zero == some true) ∧
          (∀ idx < p.members.length,
            ∃ (mem : Member) (cvTa : ConstantVal .anon)
              (rcCtors blockArgCtors rCtors : SV) (startCtors stopCtors : Heap F)
              (csCtors : List (Call F))
              (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SV)
              (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
              (m0 :: dataRest)[idx]? = some mem ∧
              cvTas[idx]? = some cvTa ∧
              idx < 72057594037927936 ∧
              cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
              mem.shape.nIdx < 72057594037927936 ∧
              mem.shape.ctors.length < 72057594037927936 ∧
              (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
              (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
              (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
              Core.RCRep cS₁.t cS₁.lim startCtors rcCtors ∧
              Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
              (∀ cl ∈ csCtors, cl ∈ calls) ∧
              ObsFn W "KernelCheck::check_modeled_ctors"
                [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
                  .field (m0.raw.lvls : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
                startCtors rCtors stopCtors csCtors ∧
              Core.RCRep cS₁.t cS₁.lim startGuards rcGuards ∧
              Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
              Decl.TmExact cS₁.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
              RepKLevel startGuards ind_lvl lvl0 ∧
              (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
              (∀ cl ∈ csGuards, cl ∈ calls) ∧
              ObsFn W "KernelModeled::check_modeled_ctor_guards"
                [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
                  membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
                startGuards rGuards stopGuards csGuards)) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
          (sortsss : List (List (List Level))) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let cS₁ := liftScopedCtx cS env₁
        let env_ctors := consBlockCtors p.nP ctorsAs env₁
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
        CtorCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) ctorsAs →
        Core.CoreEnvFacts cS₁.toCtx →
        Core.ScopedLoadFacts cS₁ →
        ∀ added : List (ConstantInfo .anon),
          env_ctors = ⟨added ++ env₁.consts⟩ →
          (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
          NewLoads (liftScopedCtx cS₁ ⟨added ++ env₁.consts⟩) added) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
          (sortsss : List (List (List Level))) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let env_ctors := consBlockCtors p.nP ctorsAs env₁
        let cS₁ := liftScopedCtx cS env₁
        let T := composeStageOracles cS.env env₁ env_ctors T_formers
          (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) mkPosOracle (mkRecsOracle annPinR)
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
        Core.CoreEnvFacts cS₁.toCtx →
        Core.ScopedLoadFacts cS₁ →
        ∃ (rc block paramsV blockLevelV entries members nl np : SV)
          (hAux hAux' : Heap F)
          (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
          (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
          AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux' ∧
          p₁.recs.head? = some rc0 ∧
          rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
          openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
          (∀ i (hi : i < motiveKeys.length), ∀ cur,
            (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
            ∃ dom rest bm, cur = .forallE dom rest bm ∧
              MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
          (∀ i < nMin, ∀ cur,
            (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
            ∃ dom rest bm, cur = .forallE dom rest bm ∧
              MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
          (∀ rc ∈ p₁.recs,
            ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
              openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
              concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
              c < motiveKeys.length) ∧
          p₁.k ≤ motiveKeys.length ∧
          (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
            p₁.memberNames[t]? = some k.ind) ∧
          (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
          (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
            e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
          (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
            m < p₁.memberNames.length →
            Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
            Ingress.ConstantTablesValid cm →
            cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
            ixAddr a = Core.iprjAddr (ixAddr b₀) m) ∧
          (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
            blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
            PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
            (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
              rulesJ.whnf env₁ d_circ e_raw w_raw →
              exprMentionsAny ctx.names e_raw = false →
              PosRel ctx d_circ dep e_raw e_nest →
              ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
                PosRel ctx d_circ dep w_raw w_nest) ∧
            (∀ k ∈ motiveKeys,
              ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
            (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
              ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
            (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
              (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
              ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
                { classKeyCanon ctx.params k with ds := ds' }) ∧
            (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
              ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
                c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
                (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
                (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
            (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
              LevelParam.nodup c.1.levelParams = true ∧
              ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
                ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
                  (∀ h₀, Heap.Extends h h₀ →
                    RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
                  (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                    v₂ ≠ .field 0 →
                    NoLetHeap h₂ wv) ∧
                  nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                    (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
                  (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
                  (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
                  Core.RCRep cS₁.t cS₁.lim h rc ∧
                  Core.TypesRep cS₁.κ Γ h d_circ types ∧
                  Core.GhostScoped Γ d_circ ∧
                  Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
                  PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
                  crest.stripPis c.2 = some (bs, body) ∧
                  (∃ h_fv ty_fv, body.getAppFn = .fvar h_fv ty_fv) ∧
                  ∀ fuel ks nds cur,
                    FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                      c.2 0 crest ks nds cur →
                    cur.looseBVarsBounded 0 = true ∧
                    (∀ i < c.2, ks.getD i .ordinary ≠ .ordinary →
                      (∀ q ∈ nds.drop (i + 1), q.1.looseBVarsBounded 0 = true ∧
                        exprHasFVar (ctx.hiAt 0 + i) q.1 = false) ∧
                      exprHasFVar (ctx.hiAt 0 + i) cur = false) ∧
                    cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
            (∀ (rootFuel : Expr .anon → Nat)
                (outss : List (List (List NestFieldKind × Expr .anon))),
              ctorsAs.length = outss.length →
              (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
                ctorsAs[m]? = some cs → outss[m]? = some os →
                CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
                  (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
              ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
                ctorsAs[m]? = some cs →
                ∀ (os : List (List NestFieldKind × Expr .anon)),
                  outss[m]? = some os →
                  ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
                  ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                    o.2.allLevelParamsDefined ctx.lps = true ∧
                    ∃ xq : List (Expr .anon) × Expr .anon,
                      openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                      ∀ j < c.2, ∃ fv ty u,
                        xq.1[j]? = some fv ∧
                        (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                        (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                        ((Level.isEquiv ctx.sort .zero == some true) = false →
                          ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
            (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
              checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
              ∀ M ∈ Ms, M.member = none →
                let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
                ∃ cvC capsC ty sL F,
                  ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
                  s.1.lvls.length = cvC.levelParams.length ∧
                  (cvC.type.stripPis s.1.ds.length).isSome = true ∧
                  instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
                  ty.piBinders.2 = .sort sL ∧
                  ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
                  (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
                  ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                    [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
            (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
            (∀ x ∈ holes, x.occDeep p.memberNames = false))) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
          (sortsss : List (List (List Level)))
          (ctx : NestCtx .anon) (holes : List (Expr .anon)) (rd : ClassRead .anon)
          (Ms : List (TargetMajor .anon)) (rootFuel : Expr .anon → Nat) (seedFuel : NestKey .anon → Nat)
          (outss : List (List (List NestFieldKind × Expr .anon))) (pos st : NestState .anon)
          (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let env_ctors := consBlockCtors p.nP ctorsAs env₁
        let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
        let T := composeStageOracles cS.env env₁ env_ctors T_formers
          (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) mkPosOracle (mkRecsOracle annPinR)
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
        BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) →
        checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
          .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) →
        nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st →
        Core.CoreEnvFacts cS₂.toCtx →
        Core.ScopedLoadFacts cS₂ →
        ∃ (rc block recBlock originals flat own family count np bnl off : SV)
          (hStart hEnd : Heap F)
          (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
          (ctors : List (List (ClassCtor .anon))) (formerTysC : List (Expr .anon))
          (pre : List (Expr .anon × BinderMeta))
          (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
          p.toBlockShape.recs.length = es.length ∧
          p.toBlockShape.recs.length = tyAs.length ∧
          (delta = 1 → p.toBlockShape.elim = m0.raw.lvls) ∧
          (∀ rcS ∈ p.toBlockShape.recs,
            rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) ∧
          (∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false) ∧
          ((p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
            List.range p.toBlockShape.k) ∧
          (p.toBlockShape.recs.map (·.cvR.name)).Nodup ∧
          (∀ m u d, (m0 :: dataRest)[0]? = some m →
            EndsAt (m.raw.params + m.raw.indices) m.type u →
            (d == (1 : Nat)) = u.isNeverZero →
            p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero) ∧
          Core.RCRep cS₂.t cS₂.lim hStart rc ∧
          (∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
            p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
            ∃ (slotAddr : ByteAddr),
              rcS.cvR.levelParams.length < 4294967296 ∧
              env_ctors.find? rcS.cvR.name = none ∧
              reservedBasisNames.contains rcS.cvR.name = false ∧
              rcS.cvR.name.isProjFnShape = false ∧
              rcS.cvR.type.looseBVarsBounded 0 = true ∧
              rcS.cvR.type.hasFvar = false ∧
              rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
              (mkRecsOracle annPinR).ann env_ctors 0 rcS.cvR.type = some tyA ∧
              tyA.constsResolve env_ctors = true ∧
              (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
              ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
                  j slotAddr hStart hEnd ∧
                ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
                  Heap.Extends hStart h →
                  ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
                  loadValue m₁ x = .ok ci →
                  ci = .construct "KernelTypes::KConstantInfo" "Rec"
                    [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
                  ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
                    (.field (j : F)) ci m₁ m₂ →
                  nl' = .field (rcS.cvR.levelParams.length : F) ∧
                  ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
          (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
            Level.isEquivList M.lvls e.lvls = some true →
            ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
              a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
              let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
                (targetHoles (cvTas.map (·.type)) M.pfvs.length)
              let a' := absM (targetCanonParams M.pfvs a)
              let b' := absM (targetCanonParams M.pfvs b)
              a' ≠ b' →
                (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
                (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
          (∀ Ms' : List (TargetMajor .anon),
            classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' →
            classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors ∧
            (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
            Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC ∧
            (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
              some pre ∧
            classRecTysOk (oracleOps T) (mkFEnv env_ctors)
              ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
                structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
              p.toBlockShape.k p.toBlockShape.recs
              ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
              rd.recCls = .ok cvGs ∧
            classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
              (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctors))
              ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
                structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
              (classRecOf rd.recCls cvGs)
              (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
              cvGs rd.recCls = .ok out) ∧
          (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            out[j]? = some entry ∨ out'[j]? = some entry →
            ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
              (np_n nmot_n nmin_n ni_n : Nat),
              np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
              p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
              p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
              cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
              ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
                (.field (ni_n : F)) expected aux args levels hm hm' ∧
              (∀ m, entry.2.1.member = some m →
                aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
                Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
                ∃ expLvls, RepKLevelList hm expLvls levels ∧
                  ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
                    expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                      (entry.1.levelParams.map Level.param))) ∧
              (entry.2.1.member = none →
                entry.1.type.constsResolve env_ctors = true ∧
                entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
                ∀ lvls pins,
                  Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
                    (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
                  pins.length = entry.2.1.nPc)) ∧
          es.length = out.length ∧
          out'.length = out.length ∧
          (∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            out[j]? = some g → g.2.1.member.isSome = true →
            ∀ c ∈ g.2.1.ctors, recRuleKOf env_ctors.find? c.1.name = false) ∧
          (∀ (j : Nat) (e : Eliminator)
            (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            es[j]? = some e → out[j]? = some g → out'[j]? = some x →
            e.key = g.1.name ∧
            e.params = g.1.levelParams ∧
            e.rules.length = g.2.1.ctors.length ∧
            (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
              e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
            x.2.1 = g.2.1 ∧
            x.1 = { g.1 with type := x.1.type } ∧
            ∃ (sh : LeanRecShape) (l : Bool),
              storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
              leanRecEq env_ctors.find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
                (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
              (g.2.1.member = none →
                auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams x.1.type =
                  auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams g.1.type)) ∧
          (∀ o ∈ out, env_ctors.find? o.1.name = none) ∧
          (∀ o ∈ out, Decl.NonAuxKey o.1.name))

/-- **Main discharge theorem**: constructs `UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb`
(feeding `IxVM_A.Ordinary.ordinary_circuitComposed_endToEnd`) from an authenticated ordinary gate
(`OrdinaryGateAt calls t E₀ A rb` + `OrdinaryFamRecRecord E₀ rb crb rs`), `RunStore`, `Bounded`,
`t.check = .ok ()`, `InLogic`, `TopGraph.members`, basis pins in `envT`, and
`OrdinaryFamilyStageHooks`. -/
theorem uniformFamilyEndToEndBridge_of_ordinaryGate
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (hgate : OrdinaryGateAt calls t E₀ A rb)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hbasis : ∀ bk ∈ reservedBasisNames, (envT.find? bk).isSome = true)
    (hcheckedOrig : ∀ rc blk h owner,
      (⟨"KernelModeled::check_modeled_block", [rc, blk], h⟩ : Call F) ∈ calls →
      AddressRef h owner blk → CheckedOriginals calls owner blk)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hStages : OrdinaryFamilyStageHooks.{u} calls t envT E₀ A c rb crb lim) :
    UniformFamilyEndToEndBridge.{u} calls t envT E₀ A c rb crb where
  step env hext hinv hrefs hfreshA hfreshRb := by
    obtain ⟨rcBlk, ptrBlk, hBlkStart, locator, mid, b₀, bRec,
      hcallMem, _, hownerRef, hownerEq, _, hrecEq, hwire, _, hblkAt⟩ := hgate
    obtain ⟨data, es, hread, _, _⟩ := hblkAt
    have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hownerEq ▸ hrecA
    have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hrecEq ▸ hFamRec
    have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
        recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
        ∀ ind j, m = .indc ind → j < ind.ctors.size →
          recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
      simpa only [hownerEq] using hmembersA
    obtain ⟨m0, dataRest, delta, rfl, hdelta, he0, hprojRec,
      hrecNoFv, hctorNoFv⟩ := readsBlock_unpack hread hrecA' hFamRec'
    have helim : DeclaredElimination (m0 :: dataRest) es :=
      hwire.declaredElimination ht hS hbound (hcheckedOrig rcBlk ptrBlk hBlkStart b₀ hcallMem hownerRef) hread
    let cS : ScopedCtx := ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩
    obtain ⟨annPinC, infPinC, srtPinC, annPinR,
      hstore_env, hef, hlf, hgood, hends, hret, hmemLt, hctorLt, hrecLt,
      hAnnPinC, hInfPinC, hInfSortPinC, hSrtPinC, hAnnPinR, hctorsClosed,
      hstage1, hnewLoads₁, hstage2, hnewLoads₂, hstage3, hstage4⟩ :=
      hStages.atEnv env b₀ bRec ptrBlk m0 dataRest es delta hownerEq hrecEq
        hext hinv hrefs hfreshA hfreshRb hread helim hdelta he0
    have hblockNd : ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup :=
      declaredBlock_names_nodup hinv.tableWf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
    have hblockNames : ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
        ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x := by
      simpa only [hownerEq, hrecEq] using declaredBlock_names_subset_constAddr hread hrecA' hFamRec'
    have hblockReads : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀ := by
      intro x hx
      rcases hx with hxA | hxRb
      · exact declaredBlock_reads_ind_ctor hread hrecA' hmemLt hctorLt hlogA hmembersA' x (hownerEq.symm ▸ hxA)
      · exact hStages.recReads b₀ bRec ptrBlk m0 dataRest es hownerEq hrecEq hread x hxRb
    have hfresh_ci : ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es, env.find? ci₀.name = none := by
      intro ci₀ hci₀
      obtain ⟨x, hx, hname⟩ := hblockNames ci₀ hci₀
      rw [hname]
      rcases hx with hx | hx
      · exact hfreshA x hx
      · exact hfreshRb x hx
    have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
      intro m hm
      have hmem : ConstantInfo.indInfo m.cv {} ∈ Declared.block (m0 :: dataRest) es := by
        unfold Declared.block
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
      exact reservedBasisNames_false_of_fresh hext hbasis (hfresh_ci _ hmem)
    have hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
      intro m hm ct hct
      have hmem : ConstantInfo.ctorInfo ct.split.1 ct.split.2.1 ct.split.2.2 ∈
          Declared.block (m0 :: dataRest) es := by
        unfold Declared.block Declared.ctors
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hct⟩))))
      exact reservedBasisNames_false_of_fresh hext hbasis (hfresh_ci _ hmem)
    have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
      intro e he
      have hmem : ConstantInfo.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2 ∈
          Declared.block (m0 :: dataRest) es := by
        unfold Declared.block
        exact List.mem_append_right _ (List.mem_map_of_mem he)
      exact reservedBasisNames_false_of_fresh hext hbasis (hfresh_ci _ hmem)
    have hprojInd : ∀ (j : Nat) (m : Member), (m0 :: dataRest)[j]? = some m →
        ∃ ind, recordOf E₀ (memberAddr (ixAddr b₀) j (.indc ind)) =
          some (memberProjection (ixAddr b₀) j (.indc ind)) := by
      intro j m hm
      obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
        hsrc, hmuts, _, horder, _, _, _, _, _, _, _, _, _, _, hdecl, _, _, _, _, _⟩ := hread
      have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA')
      subst hsrcEq
      obtain ⟨ind, _, _, hindJ, _, _, _⟩ := declaredMembers_getElem hdecl hm
      have hmsJ : members[j]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
      exact ⟨ind, (hmembersA' members hmuts j (.indc ind) hmsJ).1⟩
    have hprojCtor : ∀ (j : Nat) (m : Member) (k : Nat) (ct : FieldRow),
        (m0 :: dataRest)[j]? = some m → m.ctors[k]? = some ct →
        recordOf E₀ (ctorAddr (ixAddr b₀) j k) =
          some (constructorProjection (ixAddr b₀) j k) := by
      intro j m k ct hm hct
      obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
        hsrc, hmuts, _, horder, _, _, _, _, _, _, _, _, _, _, hdecl, _, _, _, _, _⟩ := hread
      have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA')
      subst hsrcEq
      obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem hdecl hm
      have hmsJ : members[j]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
      have hkLt : k < ind.ctors.size := by
        have hkM : k < m.ctors.length := (List.getElem?_eq_some_iff.mp hct).1
        rw [hmEq] at hkM
        simp only [Declared.fromRecord, Declared.fieldRows, List.length_map, mapM_option_length hxs,
          Array.length_toList] at hkM
        exact hkM
      exact (hmembersA' members hmuts j (.indc ind) hmsJ).2 ind k rfl hkLt
    have hblockObs : ∃ (rcBlk' rBlk : SV) (hBlkStart' hBlkEnd : Heap F) (csBlk : List (Call F)),
        (∀ cl ∈ csBlk, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_block" [rcBlk', ptrBlk] hBlkStart' rBlk hBlkEnd csBlk := by
      obtain ⟨rBlk, hBlkEnd, csBlk, hsub, hob⟩ := hobs _ _ _ hcallMem
      exact ⟨rcBlk, rBlk, hBlkStart, hBlkEnd, csBlk, hsub, hob⟩
    have hctorsAnnotEx : ∀ (env₁ : Env .anon) (m : Member), m ∈ (m0 :: dataRest) →
        ∀ ct ∈ m.shape.ctors, ∃ tyA, rulesJ.annot env₁ 0 ct.1.type tyA := by
      intro env₁ m hm ct hct
      simp only [Member.shape, List.mem_map] at hct
      obtain ⟨fr, hfr, rfl⟩ := hct
      exact ⟨zetaErase fr.raw.type,
        Decl.annot_of_annotates (annotates_zetaErase fr.raw.type)
          (hctorNoFv m hm fr hfr) (hctorsClosed m hm fr hfr) 0⟩
    have hyps : OrdinaryEndToEndHyps cS calls b₀ bRec ptrBlk m0 dataRest es delta
        annPinC infPinC srtPinC annPinR :=
      { ht := ht
        htwf := hinv.tableWf
        hstore_run := hS
        hstore_env := hstore_env
        hef := hef
        hlf := hlf
        hgood := hgood
        hall := fun _ => trivial
        hauxSynced := hinv.auxSynced
        hread := hread
        helim := helim
        hdelta := hdelta
        he0 := he0
        hends := hends
        hresM := hresM
        hresC := hresC
        hresR := hresR
        hret := hret
        hmemLt := hmemLt
        hctorLt := hctorLt
        hrecLt := hrecLt
        hprojInd := hprojInd
        hprojCtor := hprojCtor
        hprojRec := hprojRec
        hblockObs := hblockObs
        hAnnPinC := hAnnPinC
        hInfPinC := hInfPinC
        hInfSortPinC := hInfSortPinC
        hSrtPinC := hSrtPinC
        hAnnPinR := hAnnPinR
        hctorsAnnotEx := hctorsAnnotEx
        hstage1 := hstage1
        hnewLoads₁ := hnewLoads₁
        hstage2 := hstage2
        hnewLoads₂ := hnewLoads₂
        hstage3 := hstage3
        hstage4 := hstage4 }
    -- Prove `hstored` unconditionally via `blockRouteJ_storedAs` + `Declared.blockParts_of_ordinary`!
    obtain ⟨first, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
    obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
    have hmlvl : ∀ m ∈ (m0 :: dataRest), m.raw.lvls = m0.raw.lvls := fun m hm =>
      (hmemFields m hm).1.trans hmlvl0.symm
    have hclvl : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
        ct.raw.params = m0.raw.params ∧ ct.raw.lvls = m0.raw.lvls := by
      intro m hm ct hct
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
      obtain ⟨_, hp, hl⟩ := hctorFields m hm k ct hk
      exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩
    have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
      unfold Declared.block at hblockNd
      rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
      simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name,
        ConstantInfo.toConstantVal] using hblockNd.1.1
    obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hread
    have hes0 : es[0]? = some e0 := by
      cases es with
      | nil => cases he0Head
      | cons x _ => simpa using he0Head
    obtain ⟨p₀_ord, hparts_ord, hmembers_ord, _, _, _⟩ :=
      Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0)
        (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta)
        rfl hes0 rfl hdelta (he0 e0 hes0) hends hmlvl hclvl hresM hresC hresR hmemNd hret
    refine ⟨cS, inferInstance, b₀, bRec, ptrBlk, m0, dataRest, es, delta,
      annPinC, infPinC, srtPinC, annPinR,
      rfl, hyps, hblockNd, hblockReads, hblockNames, ?_⟩
    intro p₀ env₂ hparts hroute
    have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
    subst hp₀Eq
    exact blockRouteJ_storedAs hparts hmembers_ord
      (fun m hm ct hct => (hclvl m hm ct hct).1) hroute hrecNoFv

#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyEndToEndBridge_of_ordinaryGate
  [propext, Classical.choice, Quot.sound]

/-! ## Section 5: Scoped `OrdinaryFamilyStageHooksScoped` (`noBlockProjScopedCtx` + `mkPosOraclePinned` + `canonRecAnnPin`) -/

/-- Scoped stage hooks parameterized over arbitrary `cS : ScopedCtx` (`cS.toCtx = ⟨E₀, env, t, lim⟩`,
such as `noBlockProjScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) b₀`) and arbitrary
positivity oracle `T_pos : OracleTables` with empty `ann`/`inf` (such as `mkPosOraclePinned whPin`),
passing `CtorCanonAlignedAt` directly from Stage 2 into Stage 3 and keeping `annPinR` plumbed for
Stage 4 (`canonRecAnnPin`). -/
structure OrdinaryFamilyStageHooksScoped (calls : List (Call F)) (t : RoleTable) (envT : Env .anon)
    (E₀ : Ixon.Env) (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) (lim : Option Nat) : Prop where
  recReads : ∀ (b₀ bRec : ByteAddr) (ptrBlk : SV) (m0 : Member) (dataRest : List Member)
      (es : List Eliminator),
    ixAddr b₀ = A → ixAddr bRec = rb →
    Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
    ∀ x, ConstAddrOf rb crb x →
      ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀
  atEnv : ∀ (env : Env .anon) (b₀ bRec : ByteAddr) (ptrBlk : SV)
      (m0 : Member) (dataRest : List Member) (es : List Eliminator) (delta : Nat),
    ixAddr b₀ = A → ixAddr bRec = rb →
    (∀ ci ∈ envT.consts, ci ∈ env.consts) →
    UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es →
    DeclaredElimination (m0 :: dataRest) es →
    delta ≤ 1 →
    (∀ e0, es[0]? = some e0 → e0.params = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) →
    ∃ (cS : ScopedCtx) (_ : cS.TableKeyed)
      (annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon))
      (srtPinC : Env .anon → Nat → Expr .anon → Option Level)
      (T_pos : OracleTables)
      (annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)),
      cS.toCtx = ⟨E₀, env, t, lim⟩ ∧
      Ix.Kernel.Open.StoreInv env ∧
      Core.CoreEnvFacts cS.toCtx ∧
      Core.ScopedLoadFacts cS ∧
      Core.CoreGood cS calls ∧
      (∀ m ∈ (m0 :: dataRest), ∃ u, EndsAt (m0.raw.params + m.raw.indices) m.type u) ∧
      (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
        Declared.Returns (m0.raw.params + ct.raw.fields) ct.raw.type m.key m0.raw.lvls) ∧
      (m0 :: dataRest).length < UInt64.size ∧
      (∀ m ∈ (m0 :: dataRest), m.ctors.length < UInt64.size) ∧
      es.length < UInt64.size ∧
      (∀ env' d e e', annPinC env' d e = some e' → rulesJ.annot env' d e e') ∧
      (∀ env' d e ty, infPinC env' d e = some ty → rulesJ.infer env' d e ty) ∧
      (∀ env' d e ty, infPinC env' d e = some ty → ∃ u, rulesJ.sort env' d ty u) ∧
      (∀ env' d ty u, srtPinC env' d ty = some u → rulesJ.sort env' d ty u) ∧
      OracleSound T_pos ∧
      (∀ env' d e, T_pos.ann env' d e = none) ∧
      (∀ env' d e, T_pos.inf env' d e = none) ∧
      (∀ env' d e e', annPinR env' d e = some e' → rulesJ.annot env' d e e') ∧
      (∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, ct.raw.type.looseBVarsBounded 0 = true) ∧
      (∀ (p₀ : BlockParts .anon),
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        p₀.members = (m0 :: dataRest).map Member.shape →
        p₀.nP = m0.raw.params →
        p₀.lps = List.range m0.raw.lvls →
        p₀.large = (delta == 1) →
        ∃ (csOrig csPeers : List (Call F)) (h₀ h₀' h₁ h₁' : Heap F)
          (rc₀ block originals np₀ nl₀ outOrig : SV)
          (rc₁ typeAddrs nl₁ lvl0 outPeers : SV) (ℓ0 : KLevel)
          (bytes : ByteArray) (src : Ixon.Constant) (ms : Array Ixon.MutConst)
          (inds : List Ixon.Inductive) (xs : List ByteAddr)
          (blob : _root_.Address → Option ByteArray),
          Core.RCRep cS.t cS.lim h₀ rc₀ ∧
          Core.RCRep cS.t cS.lim h₁ rc₁ ∧
          RepKLevel h₁ ℓ0 lvl0 ∧
          Bounded calls ∧
          ¬ HashConflict calls ∧
          BlobCoverage calls blob ∧
          Hashed calls bytes ∧
          _root_.Address.blake3Pure bytes = ixAddr b₀ ∧
          Ixon.deConstantExact bytes = .ok src ∧
          src.info = .muts ms ∧
          ms.size < 2 ^ 39 ∧
          ms.toList = inds.map .indc ∧
          (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
            ⟨Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m, #[], #[], #[], #[]⟩)) ∧
          AddressRef h₀ b₀ block ∧
          RepList addrListEnum AddressRef h₀ xs originals ∧
          RepList addrListEnum AddressRef h₁ xs typeAddrs ∧
          xs.length = ms.size ∧
          xs.map ixAddr = (ms.toList.mapIdx fun i m =>
            Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b₀) i m)) ∧
          (∀ cl ∈ csOrig, cl ∈ calls) ∧
          ObsFn Obs.W "KernelModeled::check_originals"
            [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig ∧
          (∀ cl ∈ csPeers, cl ∈ calls) ∧
          ObsFn Obs.W "KernelModeled::peers_agree"
            [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers ∧
          (∀ j (hj : j < (m0 :: dataRest).length),
            ∃ ind, inds[j]? = some ind ∧
              p₀.nP = ind.params.toNat ∧
              (m0 :: dataRest)[j].key = Core.keyOf cS.t (memberAddr (ixAddr b₀) j (.indc ind)) ∧
              (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
              (exprReader cS.t blob src id (blockSelf cS.t (ixAddr b₀) ms)).read ind.typ =
                .ok (m0 :: dataRest)[j].type) ∧
          (∀ m ∈ (m0 :: dataRest), cS.env.find? m.key = none)) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
        p₀.members = (m0 :: dataRest).map Member.shape →
        p₀.nP = m0.raw.params →
        p₀.lps = List.range m0.raw.lvls →
        p₀.large = (delta == 1) →
        EtaStable cS.env →
        ∀ added : List (ConstantInfo .anon),
          env₁ = ⟨added ++ cS.env.consts⟩ →
          (∀ ci ∈ added, ∃ cv ∈ cvTas, ∃ caps, ci = .indInfo cv caps) →
          EnvExt cS.env ⟨added ++ cS.env.consts⟩ →
          Core.ScopedLoadFacts (liftScopedCtx cS ⟨added ++ cS.env.consts⟩)) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let cS₁ := liftScopedCtx cS env₁
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
        p₀.members = (m0 :: dataRest).map Member.shape →
        p₀.nP = m0.raw.params →
        p₀.lps = List.range m0.raw.lvls →
        p₀.large = (delta == 1) →
        cvTas.length = p.members.length →
        Core.CoreEnvFacts cS₁.toCtx →
        Core.ScopedLoadFacts cS₁ →
        ∃ (ind_lvl : KLevel),
          (∀ m u d, (m0 :: dataRest)[0]? = some m →
            EndsAt (m.raw.params + m.raw.indices) m.type u →
            (d == (1 : Nat)) = u.isNeverZero →
            p.large = (d == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u) ∧
          m0.raw.lvls < 4294967296 ∧
          p.nP < 72057594037927936 ∧
          Core.LvEq p.resSort ind_lvl ∧
          p.isProp = (Level.isEquiv p.resSort .zero == some true) ∧
          (∀ idx < p.members.length,
            ∃ (mem : Member) (cvTa : ConstantVal .anon)
              (rcCtors blockArgCtors rCtors : SV) (startCtors stopCtors : Heap F)
              (csCtors : List (Call F))
              (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SV)
              (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
              (m0 :: dataRest)[idx]? = some mem ∧
              cvTas[idx]? = some cvTa ∧
              idx < 72057594037927936 ∧
              cS₁.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
              mem.shape.nIdx < 72057594037927936 ∧
              mem.shape.ctors.length < 72057594037927936 ∧
              (∀ c ∈ mem.shape.ctors, env₁.find? c.1.name = none) ∧
              (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
              (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
              Core.RCRep cS₁.t cS₁.lim startCtors rcCtors ∧
              Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
              (∀ cl ∈ csCtors, cl ∈ calls) ∧
              ObsFn W "KernelCheck::check_modeled_ctors"
                [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
                  .field (m0.raw.lvls : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
                startCtors rCtors stopCtors csCtors ∧
              Core.RCRep cS₁.t cS₁.lim startGuards rcGuards ∧
              Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
              Decl.TmExact cS₁.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
              RepKLevel startGuards ind_lvl lvl0 ∧
              (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
              (∀ cl ∈ csGuards, cl ∈ calls) ∧
              ObsFn W "KernelModeled::check_modeled_ctor_guards"
                [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
                  membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
                startGuards rGuards stopGuards csGuards)) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
          (sortsss : List (List (List Level))) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let cS₁ := liftScopedCtx cS env₁
        let env_ctors := consBlockCtors p.nP ctorsAs env₁
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
        CtorCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) ctorsAs →
        Core.CoreEnvFacts cS₁.toCtx →
        Core.ScopedLoadFacts cS₁ →
        EtaStable env₁ →
        ∀ added : List (ConstantInfo .anon),
          env_ctors = ⟨added ++ env₁.consts⟩ →
          (∀ ci ∈ added, ∃ cs ∈ ctorsAs, ∃ x ∈ cs, ci = .ctorInfo x.1 p.nP x.2) →
          EnvExt env₁ ⟨added ++ env₁.consts⟩ →
          Core.ScopedLoadFacts (liftScopedCtx cS₁ ⟨added ++ env₁.consts⟩)) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
          (sortsss : List (List (List Level))) (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let env_ctors := consBlockCtors p.nP ctorsAs env₁
        let cS₁ := liftScopedCtx cS env₁
        let T := composeStageOracles cS.env env₁ env_ctors T_formers
          (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) T_pos (mkRecsOracle annPinR)
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
        CtorCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) ctorsAs →
        Core.CoreEnvFacts cS₁.toCtx →
        Core.ScopedLoadFacts cS₁ →
        ∃ (rc block paramsV blockLevelV entries members nl np : SV)
          (hAux hAux' : Heap F)
          (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
          (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
          AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux' ∧
          p₁.recs.head? = some rc0 ∧
          rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
          openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
          (∀ i (hi : i < motiveKeys.length), ∀ cur,
            (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
            ∃ dom rest bm, cur = .forallE dom rest bm ∧
              MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
          (∀ i < nMin, ∀ cur,
            (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
            ∃ dom rest bm, cur = .forallE dom rest bm ∧
              MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
          (∀ rc ∈ p₁.recs,
            ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
              openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
              concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
              c < motiveKeys.length) ∧
          p₁.k ≤ motiveKeys.length ∧
          (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
            p₁.memberNames[t]? = some k.ind) ∧
          (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
          (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
            e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
          (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
            m < p₁.memberNames.length →
            Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
            Ingress.ConstantTablesValid cm →
            cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
            ixAddr a = Core.iprjAddr (ixAddr b₀) m) ∧
          (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
            blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
            PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
            (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
              rulesJ.whnf env₁ d_circ e_raw w_raw →
              exprMentionsAny ctx.names e_raw = false →
              PosRel ctx d_circ dep e_raw e_nest →
              ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
                PosRel ctx d_circ dep w_raw w_nest) ∧
            (∀ k ∈ motiveKeys,
              ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
            (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
              ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
            (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
              (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
              ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
                { classKeyCanon ctx.params k with ds := ds' }) ∧
            (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
              ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
                c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
                (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
                (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
            (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
              LevelParam.nodup c.1.levelParams = true ∧
              ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
                ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
                  (∀ h₀, Heap.Extends h h₀ →
                    RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
                  (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                    v₂ ≠ .field 0 →
                    NoLetHeap h₂ wv) ∧
                  nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                    (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
                  (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
                  (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
                  Core.RCRep cS₁.t cS₁.lim h rc ∧
                  Core.TypesRep cS₁.κ Γ h d_circ types ∧
                  Core.GhostScoped Γ d_circ ∧
                  Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
                  PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
                  crest.stripPis c.2 = some (bs, body) ∧
                  ∀ fuel ks nds cur,
                    FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                      c.2 0 crest ks nds cur →
                    (((List.range c.2).any fun i =>
                      ks.getD i .ordinary != .ordinary &&
                      structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
                    nestResHead cur = true ∧
                    cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
            (∀ (rootFuel : Expr .anon → Nat)
                (outss : List (List (List NestFieldKind × Expr .anon))),
              ctorsAs.length = outss.length →
              (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
                ctorsAs[m]? = some cs → outss[m]? = some os →
                CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
                  (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
              ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
                ctorsAs[m]? = some cs →
                ∀ (os : List (List NestFieldKind × Expr .anon)),
                  outss[m]? = some os →
                  ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
                  ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                    o.2.allLevelParamsDefined ctx.lps = true ∧
                    ∃ xq : List (Expr .anon) × Expr .anon,
                      openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                      ∀ j < c.2, ∃ fv ty u,
                        xq.1[j]? = some fv ∧
                        (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                        (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                        ((Level.isEquiv ctx.sort .zero == some true) = false →
                          ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
            (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
              checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
              ∀ M ∈ Ms, M.member = none →
                let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
                ∃ cvC capsC ty sL F,
                  ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
                  s.1.lvls.length = cvC.levelParams.length ∧
                  (cvC.type.stripPis s.1.ds.length).isSome = true ∧
                  instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
                  ty.piBinders.2 = .sort sL ∧
                  ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
                  (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
                  ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                    [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
            (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
            (∀ x ∈ holes, x.occDeep p.memberNames = false))) ∧
      (∀ (p₀ : BlockParts .anon) (p₁ : BlockShape .anon)
          (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat)))
          (sortsss : List (List (List Level)))
          (ctx : NestCtx .anon) (holes : List (Expr .anon)) (rd : ClassRead .anon)
          (Ms : List (TargetMajor .anon)) (rootFuel : Expr .anon → Nat) (seedFuel : NestKey .anon → Nat)
          (outss : List (List (List NestFieldKind × Expr .anon))) (pos st : NestState .anon)
          (T_formers : OracleTables),
        let isRec := blockRawRec p₀
        let p := p₀.complete p₁
        let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
        let env_ctors := consBlockCtors p.nP ctorsAs env₁
        let cS₂ := liftScopedCtx (liftScopedCtx cS env₁) env_ctors
        let T := composeStageOracles cS.env env₁ env_ctors T_formers
          (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC) T_pos (mkRecsOracle annPinR)
        blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ →
        OracleSound T_formers →
        BlockIndsRunJ rulesJ cS.env p₀ isRec env₁ cvTas p₁ →
        FormerCanonAlignedAt cS.E (ixAddr b₀) (m0 :: dataRest) cvTas →
        BlockCtorsRunJ rulesJ env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss →
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape ctx.params ctorsAs = .ok (rd, Ms) →
        checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
          .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) →
        nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st →
        Core.CoreEnvFacts cS₂.toCtx →
        Core.ScopedLoadFacts cS₂ →
        ∃ (rc block recBlock originals flat own family count np bnl off : SV)
          (hStart hEnd : Heap F)
          (cvGs : List (ConstantVal .anon)) (tyAs : List (Expr .anon))
          (ctors : List (List (ClassCtor .anon))) (formerTysC : List (Expr .anon))
          (pre : List (Expr .anon × BinderMeta))
          (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
          p.toBlockShape.recs.length = es.length ∧
          p.toBlockShape.recs.length = tyAs.length ∧
          (delta = 1 → p.toBlockShape.elim = m0.raw.lvls) ∧
          (∀ rcS ∈ p.toBlockShape.recs,
            rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range m0.raw.lvls)) ∧
          (∀ rcS ∈ p.toBlockShape.recs, reservedRecName rcS.cvR.name = false) ∧
          ((p.toBlockShape.recs.filter (fun rcS => decide (rcS.tgt < p.toBlockShape.k))).map (·.tgt) =
            List.range p.toBlockShape.k) ∧
          (p.toBlockShape.recs.map (·.cvR.name)).Nodup ∧
          (∀ m u d, (m0 :: dataRest)[0]? = some m →
            EndsAt (m.raw.params + m.raw.indices) m.type u →
            (d == (1 : Nat)) = u.isNeverZero →
            p.toBlockShape.large = (d == 1) ∧ p.toBlockShape.resSort.isNeverZero = u.isNeverZero) ∧
          Core.RCRep cS₂.t cS₂.lim hStart rc ∧
          (∀ (j : Nat) (rcS : RecShape .anon) (tyA : Expr .anon),
            p.toBlockShape.recs[j]? = some rcS → tyAs[j]? = some tyA →
            ∃ (slotAddr : ByteAddr),
              rcS.cvR.levelParams.length < 4294967296 ∧
              env_ctors.find? rcS.cvR.name = none ∧
              reservedBasisNames.contains rcS.cvR.name = false ∧
              rcS.cvR.name.isProjFnShape = false ∧
              rcS.cvR.type.looseBVarsBounded 0 = true ∧
              rcS.cvR.type.hasFvar = false ∧
              rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
              (mkRecsOracle annPinR).ann env_ctors 0 rcS.cvR.type = some tyA ∧
              tyA.constsResolve env_ctors = true ∧
              (∀ s, rulesJ.infer env_ctors 0 tyA s → ∃ u, rulesJ.sort env_ctors 0 s u) ∧
              ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
                  j slotAddr hStart hEnd ∧
                ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
                  Heap.Extends hStart h →
                  ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
                  loadValue m₁ x = .ok ci →
                  ci = .construct "KernelTypes::KConstantInfo" "Rec"
                    [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
                  ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
                    (.field (j : F)) ci m₁ m₂ →
                  nl' = .field (rcS.cvR.levelParams.length : F) ∧
                  ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) ∧
          (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
            Level.isEquivList M.lvls e.lvls = some true →
            ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
              a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
              let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
                (targetHoles (cvTas.map (·.type)) M.pfvs.length)
              let a' := absM (targetCanonParams M.pfvs a)
              let b' := absM (targetCanonParams M.pfvs b)
              a' ≠ b' →
                (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
                (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
          (∀ Ms' : List (TargetMajor .anon),
            classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' →
            classesCtors (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors ∧
            (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum ∧
            Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC ∧
            (⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
              structElimLevel p.toBlockShape.elim p.toBlockShape.large, []⟩ : ClassGen .anon).prefixBinders =
              some pre ∧
            classRecTysOk (oracleOps T) (mkFEnv env_ctors)
              ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
                structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
              p.toBlockShape.k p.toBlockShape.recs
              ((p.toBlockShape.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA })
              rd.recCls = .ok cvGs ∧
            classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
              (classFeR p.toBlockShape Ms' cvGs rd.recCls (mkFEnv env_ctors))
              ⟨p.toBlockShape.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
                structElimLevel p.toBlockShape.elim p.toBlockShape.large, pre⟩
              (classRecOf rd.recCls cvGs)
              (Level.zeronessOf (structElimLevel p.toBlockShape.elim p.toBlockShape.large))
              cvGs rd.recCls = .ok out) ∧
          (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            out[j]? = some entry ∨ out'[j]? = some entry →
            ∃ (ty expected aux args levels : SV) (hm hm' : Heap F)
              (np_n nmot_n nmin_n ni_n : Nat),
              np_n + nmot_n + nmin_n + ni_n < 549755813888 ∧
              p.toBlockShape.rulePrefixAt j = np_n + nmot_n + nmin_n ∧
              p.toBlockShape.majorIdxAt j = np_n + nmot_n + nmin_n + ni_n ∧
              cS₂.tmk 0 Core.FireAux.Γ₀ 0 hm (Core.posOf entry.1.levelParams entry.1.type) ty ∧
              ScopedMajorFacts calls ty (.field (np_n : F)) (.field (nmot_n : F)) (.field (nmin_n : F))
                (.field (ni_n : F)) expected aux args levels hm hm' ∧
              (∀ m, entry.2.1.member = some m →
                aux = .field 0 ∧ entry.2.1.nPc = np_n ∧
                Decl.TmExact cS₂.κ 0 Core.FireAux.Γ₀ hm 0 (Core.posOf entry.1.levelParams entry.1.type) ty ∧
                ∃ expLvls, RepKLevelList hm expLvls levels ∧
                  ∀ ct ∈ entry.2.1.ctors, ct.1.levelParams.map Level.param =
                    expLvls.map (Level.subst (List.range entry.1.levelParams.length)
                      (entry.1.levelParams.map Level.param))) ∧
              (entry.2.1.member = none →
                entry.1.type.constsResolve env_ctors = true ∧
                entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
                ∀ lvls pins,
                  Ix.Kernel.Tier.nestedPins entry.1.type (p.toBlockShape.majorIdxAt j)
                    (p.toBlockShape.rulePrefixAt j) pins.length = some (lvls, pins) →
                  pins.length = entry.2.1.nPc)) ∧
          es.length = out.length ∧
          out'.length = out.length ∧
          (∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            out[j]? = some g → g.2.1.member.isSome = true →
            ∀ c ∈ g.2.1.ctors, recRuleKOf env_ctors.find? c.1.name = false) ∧
          (∀ (j : Nat) (e : Eliminator)
            (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
            es[j]? = some e → out[j]? = some g → out'[j]? = some x →
            e.key = g.1.name ∧
            e.params = g.1.levelParams ∧
            e.rules.length = g.2.1.ctors.length ∧
            (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
              e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
            x.2.1 = g.2.1 ∧
            x.1 = { g.1 with type := x.1.type } ∧
            ∃ (sh : LeanRecShape) (l : Bool),
              storedRecShape p.toBlockShape rd j g.2.1 = some sh ∧
              leanRecEq env_ctors.find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
                (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
              (g.2.1.member = none →
                auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams x.1.type =
                  auxMajorRead p.toBlockShape j g.2.1.nPc g.1.levelParams g.1.type)) ∧
          (∀ o ∈ out, env_ctors.find? o.1.name = none) ∧
          (∀ o ∈ out, Decl.NonAuxKey o.1.name))

/-- Scoped main discharge theorem: constructs `UniformFamilyEndToEndBridgeScoped` from
`OrdinaryFamilyStageHooksScoped`, supporting `noBlockProjScopedCtx`, `mkPosOraclePinned`, and
`canonRecAnnPin`. -/
theorem uniformFamilyEndToEndBridgeScoped_of_ordinaryGate
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (hgate : OrdinaryGateAt calls t E₀ A rb)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hbasis : ∀ bk ∈ reservedBasisNames, (envT.find? bk).isSome = true)
    (hcheckedOrig : ∀ rc blk h owner,
      (⟨"KernelModeled::check_modeled_block", [rc, blk], h⟩ : Call F) ∈ calls →
      AddressRef h owner blk → CheckedOriginals calls owner blk)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hStages : OrdinaryFamilyStageHooksScoped.{u} calls t envT E₀ A c rb crb lim) :
    UniformFamilyEndToEndBridgeScoped.{u} calls t envT E₀ A c rb crb where
  step env hext hinv hrefs hfreshA hfreshRb := by
    obtain ⟨rcBlk, ptrBlk, hBlkStart, locator, mid, b₀, bRec,
      hcallMem, _, hownerRef, hownerEq, _, hrecEq, hwire, _, hblkAt⟩ := hgate
    obtain ⟨data, es, hread, _, _⟩ := hblkAt
    have hrecA' : recordOf E₀ (ixAddr b₀) = some c := hownerEq ▸ hrecA
    have hFamRec' : OrdinaryFamRecRecord E₀ (ixAddr bRec) crb rs := hrecEq ▸ hFamRec
    have hmembersA' : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
        recordOf E₀ (memberAddr (ixAddr b₀) i m) = some (memberProjection (ixAddr b₀) i m) ∧
        ∀ ind j, m = .indc ind → j < ind.ctors.size →
          recordOf E₀ (ctorAddr (ixAddr b₀) i j) = some (constructorProjection (ixAddr b₀) i j) := by
      simpa only [hownerEq] using hmembersA
    obtain ⟨m0, dataRest, delta, rfl, hdelta, he0, hprojRec,
      hrecNoFv, hctorNoFv⟩ := readsBlock_unpack hread hrecA' hFamRec'
    have helim : DeclaredElimination (m0 :: dataRest) es :=
      hwire.declaredElimination ht hS hbound (hcheckedOrig rcBlk ptrBlk hBlkStart b₀ hcallMem hownerRef) hread
    obtain ⟨cS, hTK, annPinC, infPinC, srtPinC, T_pos, annPinR, htoCtx,
      hstore_env, hef, hlf, hgood, hends, hret, hmemLt, hctorLt, hrecLt,
      hAnnPinC, hInfPinC, hInfSortPinC, hSrtPinC, hT_pos, hT_pos_ann, hT_pos_inf, hAnnPinR,
      hctorsClosed, hstage1, hliftLoads₁, hstage2, hliftLoads₂, hstage3, hstage4⟩ :=
      hStages.atEnv env b₀ bRec ptrBlk m0 dataRest es delta hownerEq hrecEq
        hext hinv hrefs hfreshA hfreshRb hread helim hdelta he0
    have : cS.TableKeyed := hTK
    have hE : cS.E = E₀ := congrArg Core.Ctx.E htoCtx
    have henv : cS.env = env := congrArg Core.Ctx.env htoCtx
    have ht_eq : cS.t = t := congrArg Core.Ctx.t htoCtx
    have hblockNd : ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup :=
      declaredBlock_names_nodup hinv.tableWf hread hrecA' hFamRec' hmemLt hctorLt hrecLt hmembersA'
    have hblockNames : ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es,
        ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x := by
      simpa only [hownerEq, hrecEq] using declaredBlock_names_subset_constAddr hread hrecA' hFamRec'
    have hblockReads : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀ := by
      intro x hx
      rcases hx with hxA | hxRb
      · exact declaredBlock_reads_ind_ctor hread hrecA' hmemLt hctorLt hlogA hmembersA' x (hownerEq.symm ▸ hxA)
      · exact hStages.recReads b₀ bRec ptrBlk m0 dataRest es hownerEq hrecEq hread x hxRb
    have hfresh_ci : ∀ ci₀ ∈ Declared.block (m0 :: dataRest) es, env.find? ci₀.name = none := by
      intro ci₀ hci₀
      obtain ⟨x, hx, hname⟩ := hblockNames ci₀ hci₀
      rw [hname]
      rcases hx with hx | hx
      · exact hfreshA x hx
      · exact hfreshRb x hx
    have hresM : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false := by
      intro m hm
      have hmem : ConstantInfo.indInfo m.cv {} ∈ Declared.block (m0 :: dataRest) es := by
        unfold Declared.block
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
      exact reservedBasisNames_false_of_fresh hext hbasis (hfresh_ci _ hmem)
    have hresC : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors, reservedBasisNames.contains ct.key = false := by
      intro m hm ct hct
      have hmem : ConstantInfo.ctorInfo ct.split.1 ct.split.2.1 ct.split.2.2 ∈
          Declared.block (m0 :: dataRest) es := by
        unfold Declared.block Declared.ctors
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨m, hm, hct⟩))))
      exact reservedBasisNames_false_of_fresh hext hbasis (hfresh_ci _ hmem)
    have hresR : ∀ e ∈ es, reservedBasisNames.contains e.key = false := by
      intro e he
      have hmem : ConstantInfo.recInfo e.split.1 e.split.2.1 e.split.2.2.1 e.split.2.2.2 ∈
          Declared.block (m0 :: dataRest) es := by
        unfold Declared.block
        exact List.mem_append_right _ (List.mem_map_of_mem he)
      exact reservedBasisNames_false_of_fresh hext hbasis (hfresh_ci _ hmem)
    have hprojInd : ∀ (j : Nat) (m : Member), (m0 :: dataRest)[j]? = some m →
        ∃ ind, recordOf E₀ (memberAddr (ixAddr b₀) j (.indc ind)) =
          some (memberProjection (ixAddr b₀) j (.indc ind)) := by
      intro j m hm
      obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
        hsrc, hmuts, _, horder, _, _, _, _, _, _, _, _, _, _, hdecl, _, _, _, _, _⟩ := hread
      have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA')
      subst hsrcEq
      obtain ⟨ind, _, _, hindJ, _, _, _⟩ := declaredMembers_getElem hdecl hm
      have hmsJ : members[j]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
      exact ⟨ind, (hmembersA' members hmuts j (.indc ind) hmsJ).1⟩
    have hprojCtor : ∀ (j : Nat) (m : Member) (k : Nat) (ct : FieldRow),
        (m0 :: dataRest)[j]? = some m → m.ctors[k]? = some ct →
        recordOf E₀ (ctorAddr (ixAddr b₀) j k) =
          some (constructorProjection (ixAddr b₀) j k) := by
      intro j m k ct hm hct
      obtain ⟨source, members, _, inds, _, _, _, _, _, _, _,
        hsrc, hmuts, _, horder, _, _, _, _, _, _, _, _, _, _, hdecl, _, _, _, _, _⟩ := hread
      have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans hrecA')
      subst hsrcEq
      obtain ⟨ind, _, xs, hindJ, hmEq, _, hxs⟩ := declaredMembers_getElem hdecl hm
      have hmsJ : members[j]? = some (.indc ind) := by
        rw [← Array.getElem?_toList, horder, List.getElem?_map, hindJ]; rfl
      have hkLt : k < ind.ctors.size := by
        have hkM : k < m.ctors.length := (List.getElem?_eq_some_iff.mp hct).1
        rw [hmEq] at hkM
        simp only [Declared.fromRecord, Declared.fieldRows, List.length_map, mapM_option_length hxs,
          Array.length_toList] at hkM
        exact hkM
      exact (hmembersA' members hmuts j (.indc ind) hmsJ).2 ind k rfl hkLt
    have hblockObs : ∃ (rcBlk' rBlk : SV) (hBlkStart' hBlkEnd : Heap F) (csBlk : List (Call F)),
        (∀ cl ∈ csBlk, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_block" [rcBlk', ptrBlk] hBlkStart' rBlk hBlkEnd csBlk := by
      obtain ⟨rBlk, hBlkEnd, csBlk, hsub, hob⟩ := hobs _ _ _ hcallMem
      exact ⟨rcBlk, rBlk, hBlkStart, hBlkEnd, csBlk, hsub, hob⟩
    have hctorsAnnotEx : ∀ (env₁ : Env .anon) (m : Member), m ∈ (m0 :: dataRest) →
        ∀ ct ∈ m.shape.ctors, ∃ tyA, rulesJ.annot env₁ 0 ct.1.type tyA := by
      intro env₁ m hm ct hct
      simp only [Member.shape, List.mem_map] at hct
      obtain ⟨fr, hfr, rfl⟩ := hct
      exact ⟨zetaErase fr.raw.type,
        Decl.annot_of_annotates (annotates_zetaErase fr.raw.type)
          (hctorNoFv m hm fr hfr) (hctorsClosed m hm fr hfr) 0⟩
    have hyps : OrdinaryEndToEndHypsScoped cS calls b₀ bRec ptrBlk m0 dataRest es delta
        annPinC infPinC srtPinC T_pos annPinR :=
      { ht := ht_eq.symm ▸ ht
        htwf := ht_eq.symm ▸ hinv.tableWf
        hstore_run := hE.symm ▸ hS
        hstore_env := henv.symm ▸ hstore_env
        hef := hef
        hlf := hlf
        hgood := hgood
        hauxSynced := henv.symm ▸ hinv.auxSynced
        hread := hE.symm ▸ ht_eq.symm ▸ hread
        helim := helim
        hdelta := hdelta
        he0 := he0
        hends := hends
        hresM := hresM
        hresC := hresC
        hresR := hresR
        hret := hret
        hmemLt := hmemLt
        hctorLt := hctorLt
        hrecLt := hrecLt
        hprojInd := hE.symm ▸ hprojInd
        hprojCtor := hE.symm ▸ hprojCtor
        hprojRec := hE.symm ▸ hprojRec
        hblockObs := hblockObs
        hAnnPinC := hAnnPinC
        hInfPinC := hInfPinC
        hInfSortPinC := hInfSortPinC
        hSrtPinC := hSrtPinC
        hT_pos := hT_pos
        hT_pos_ann := hT_pos_ann
        hT_pos_inf := hT_pos_inf
        hAnnPinR := hAnnPinR
        hctorsAnnotEx := hctorsAnnotEx
        hstage1 := hstage1
        hliftLoads₁ := hliftLoads₁
        hstage2 := hstage2
        hliftLoads₂ := hliftLoads₂
        hstage3 := hstage3
        hstage4 := hstage4 }
    obtain ⟨first, hfirst0, hmemFields, hctorFields⟩ := readsBlock_member_ctor_fields hread
    obtain ⟨hmlvl0, hnP0⟩ := hfirst0 m0 rfl
    have hmlvl : ∀ m ∈ (m0 :: dataRest), m.raw.lvls = m0.raw.lvls := fun m hm =>
      (hmemFields m hm).1.trans hmlvl0.symm
    have hclvl : ∀ m ∈ (m0 :: dataRest), ∀ ct ∈ m.ctors,
        ct.raw.params = m0.raw.params ∧ ct.raw.lvls = m0.raw.lvls := by
      intro m hm ct hct
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hct
      obtain ⟨_, hp, hl⟩ := hctorFields m hm k ct hk
      exact ⟨hp.trans hnP0.symm, hl.trans hmlvl0.symm⟩
    have hmemNd : ((m0 :: dataRest).map Member.key).Nodup := by
      unfold Declared.block at hblockNd
      rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hblockNd
      simpa [List.map_map, Function.comp_def, Member.cv, ConstantInfo.name,
        ConstantInfo.toConstantVal] using hblockNd.1.1
    obtain ⟨_, e0, he0Head⟩ := readsBlock_recs_nonempty hread
    have hes0 : es[0]? = some e0 := by
      cases es with
      | nil => cases he0Head
      | cons x _ => simpa using he0Head
    obtain ⟨p₀_ord, hparts_ord, hmembers_ord, _, _, _⟩ :=
      Declared.blockParts_of_ordinary (m0 := m0) (e0 := e0)
        (nP := m0.raw.params) (nl := m0.raw.lvls) (delta := delta)
        rfl hes0 rfl hdelta (he0 e0 hes0) hends hmlvl hclvl hresM hresC hresR hmemNd hret
    refine ⟨cS, hTK, b₀, bRec, ptrBlk, m0, dataRest, es, delta,
      annPinC, infPinC, srtPinC, T_pos, annPinR,
      henv, hyps, hblockNd, hblockReads, hblockNames, ?_⟩
    intro p₀ env₂ hparts hroute
    have hp₀Eq : p₀ = p₀_ord := Option.some.inj (hparts.symm.trans hparts_ord)
    subst hp₀Eq
    exact blockRouteJ_storedAs hparts hmembers_ord
      (fun m hm ct hct => (hclvl m hm ct hct).1) hroute hrecNoFv

/-- Direct `UniformFamilyStep` discharge from `OrdinaryFamilyStageHooksScoped`. -/
theorem uniformFamilyStep_of_ordinaryGate_scoped
    {calls : List (Call F)} {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {lim : Option Nat}
    (hgate : OrdinaryGateAt calls t E₀ A rb)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (ht : t.check = .ok ())
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hbasis : ∀ bk ∈ reservedBasisNames, (envT.find? bk).isSome = true)
    (hcheckedOrig : ∀ rc blk h owner,
      (⟨"KernelModeled::check_modeled_block", [rc, blk], h⟩ : Call F) ∈ calls →
      AddressRef h owner blk → CheckedOriginals calls owner blk)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn W fname args h r h' cs)
    (hStages : OrdinaryFamilyStageHooksScoped.{u} calls t envT E₀ A c rb crb lim) :
    UniformFamilyStep.{u} t envT E₀ A c rb crb :=
  uniformFamilyStep_of_endToEnd_scoped
    (uniformFamilyEndToEndBridgeScoped_of_ordinaryGate hgate hrecA hFamRec hS hbound ht hlogA
      hmembersA hbasis hcheckedOrig hobs hStages)

#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyEndToEndBridgeScoped_of_ordinaryGate
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformFamilyStep_of_ordinaryGate_scoped
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary

