import IxVM_A_Refinement.Ordinary.OrdinaryTypingDischarge
import IxVM_A_Refinement.Decl.UniformPrefixInv
import IxVM_A_Refinement.Endpoint.WalkedKindSteps
import IxVM_A_Refinement.Assembly.BlockRouteFunctional
import IxVM_A_Refinement.Assembly.NativeAliasWalked
import IxVM_A_Refinement.Assembly.ValueUnitStep
import IxVM_A_Refinement.Assembly.TypingDefnBlock
import IxVM_A_Refinement.Assembly.NativeBlockInstallLim
import IxVM_A_Refinement.Assembly.NativeBlockNewLoads
import IxVM_A_Refinement.Assembly.NativeAliasInstallOut
import IxVM_A_Refinement.Assembly.NativeFormerLength
import IxVM_A_Refinement.Assembly.TypingRecLateRegistered
import IxVM_A_Refinement.Lib.Bytes

/-! # Walked Plain-Unit Discharge (`OrdinaryPlainTyping`)

Wires all six model-free plain-unit check modules directly over `Decl.UniformPrefixInv` /
`Core.ScopedCoreFacts` (zero `Decl.PrefixInv`, zero `FullDeclInv`, zero `RecK`, zero `HasModel`):

- Standalone definitions, theorems, and opaques: `ValueUnitStep.valueInstall_uniform`
- Definition blocks: member-by-member fold of `ValueUnitStep.memberInstall_uniform` with
  `Decl.UniformPrefixInv.cons_value`
- Standalone late recursors: `TypingRecLateRegistered.recLate_uniform`
- 1-member telescope-former native inductive blocks: `NativeBlockInstallLim.nativeBlockNoRec_of_member_uniform`
  with `NativeFormerLength.formerTele_length_core`
- 1-member alias-former native inductive blocks: `NativeAliasInstallOut.aliasInstall_uniform`
  dispatching to `uniformEnvInv_of_nativeBlockNoRec` or `uniformEnvInv_of_nativeNoRecAlias`
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ixAddr)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: Pure kernel self-annotation, `RefsIn NonAuxKey`, and value-step transfer -/

private theorem refsIn_liftLooseBVars_pt {K : Key .anon → Prop} (amt : Nat) :
    ∀ (e : Expr .anon) (cut : Nat), e.RefsIn K →
      (Expr.liftLooseBVars amt cut e).RefsIn K
  | .bvar _, cut, _ => by rw [Expr.liftLooseBVars]; split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, hk => hk
  | .app f a, cut, ⟨hf, ha⟩ =>
    ⟨refsIn_liftLooseBVars_pt amt f cut hf, refsIn_liftLooseBVars_pt amt a cut ha⟩
  | .lam ty b _, cut, ⟨ht, hb⟩ =>
    ⟨refsIn_liftLooseBVars_pt amt ty cut ht, refsIn_liftLooseBVars_pt amt b (cut + 1) hb⟩
  | .forallE ty b _, cut, ⟨ht, hb⟩ =>
    ⟨refsIn_liftLooseBVars_pt amt ty cut ht, refsIn_liftLooseBVars_pt amt b (cut + 1) hb⟩
  | .letE ty v b _, cut, ⟨ht, hv, hb⟩ =>
    ⟨refsIn_liftLooseBVars_pt amt ty cut ht, refsIn_liftLooseBVars_pt amt v cut hv,
      refsIn_liftLooseBVars_pt amt b (cut + 1) hb⟩
  | .proj _ _ e, cut, he => refsIn_liftLooseBVars_pt amt e cut he

private theorem refsIn_instantiate1Lift_pt {K : Key .anon → Prop} {v : Expr .anon}
    (hv : v.RefsIn K) :
    ∀ (e : Expr .anon) (d : Nat), e.RefsIn K → (e.instantiate1Lift v d).RefsIn K
  | .bvar _, d, _ => by
    rw [Expr.instantiate1Lift]
    split
    · exact refsIn_liftLooseBVars_pt d v 0 hv
    · split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, hk => hk
  | .app f a, d, ⟨hf, ha⟩ =>
    ⟨refsIn_instantiate1Lift_pt hv f d hf, refsIn_instantiate1Lift_pt hv a d ha⟩
  | .lam ty b _, d, ⟨ht, hb⟩ =>
    ⟨refsIn_instantiate1Lift_pt hv ty d ht, refsIn_instantiate1Lift_pt hv b (d + 1) hb⟩
  | .forallE ty b _, d, ⟨ht, hb⟩ =>
    ⟨refsIn_instantiate1Lift_pt hv ty d ht, refsIn_instantiate1Lift_pt hv b (d + 1) hb⟩
  | .letE ty val b _, d, ⟨ht, hval, hb⟩ =>
    ⟨refsIn_instantiate1Lift_pt hv ty d ht, refsIn_instantiate1Lift_pt hv val d hval,
      refsIn_instantiate1Lift_pt hv b (d + 1) hb⟩
  | .proj _ _ e, d, he => refsIn_instantiate1Lift_pt hv e d he

/-- `Annotates` preserves `RefsIn K`. -/
theorem annotates_refsIn_pt {K : Key .anon → Prop} {e' e : Expr .anon}
    (h : Annotates e' e) : e.RefsIn K → e'.RefsIn K := by
  induction h with
  | bvar | fvar _ _ | sort | lit => intro _; trivial
  | const => exact id
  | app _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | forallE _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | proj _ ihe => intro he; exact ihe he
  | letE _ ih => intro ⟨_, hv, hb⟩; exact ih (refsIn_instantiate1Lift_pt hv _ 0 hb)

private theorem letFree_abstract1_pt :
    ∀ (e : Expr .anon) (id depth : Nat), letFree e = true →
      letFree (e.abstract1 id depth) = true
  | .bvar _, _, _, _ => rfl
  | .fvar j ty, id, depth, h => by
    unfold Expr.abstract1
    split <;> simp [letFree]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, id, depth, h => by
    simp only [Expr.abstract1, letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_abstract1_pt f id depth h.1, letFree_abstract1_pt a id depth h.2⟩
  | .lam ty b _, id, depth, h => by
    simp only [Expr.abstract1, letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_abstract1_pt ty id depth h.1, letFree_abstract1_pt b id (depth + 1) h.2⟩
  | .forallE ty b _, id, depth, h => by
    simp only [Expr.abstract1, letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_abstract1_pt ty id depth h.1, letFree_abstract1_pt b id (depth + 1) h.2⟩
  | .letE _ _ _ _, _, _, h => nomatch h
  | .proj _ _ e, id, depth, h => by
    simp only [Expr.abstract1, letFree] at h ⊢
    exact letFree_abstract1_pt e id depth h

private theorem annot_letFree_pt {d : Nat} {e e' : Expr .anon} (h : Annot d e e') :
    letFree e' = true := by
  induction h with
  | bvar | fvar _ | sort | const | lit => rfl
  | app _ _ ihf iha => simp [letFree, ihf, iha]
  | forallE _ _ iht ihb => simp [letFree, iht, letFree_abstract1_pt _ _ _ ihb]
  | lam _ _ iht ihb => simp [letFree, iht, letFree_abstract1_pt _ _ _ ihb]
  | proj _ ihe => simpa [letFree] using ihe
  | letE _ ih => exact ih
  | letE' _ _ _ ihb => exact ihb

private theorem hasFvar_false_of_wscoped_zero_pt {e : Expr .anon} :
    Expr.WScoped 0 e → e.hasFvar = false := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar id _ => intro hw; simp only [Expr.WScoped] at hw; omega
  | app f a ihf iha =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, ihf hw.1, iha hw.2]
  | lam ty b _ iht ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, iht hw.1, ihb hw.2]
  | forallE ty b _ iht ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, iht hw.1, ihb hw.2]
  | letE ty v b _ iht ihv ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, iht hw.1, ihv hw.2.1, ihb hw.2.2]
  | proj _ _ e ihe => intro hw; simp only [Expr.WScoped] at hw; exact ihe hw

private theorem wscoped_zero_of_hasFvar_false_pt {e : Expr .anon} :
    e.hasFvar = false → Expr.WScoped 0 e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; simp [Expr.WScoped]
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app f a ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe => intro h; simp only [Expr.WScoped]; exact ihe h

private theorem annot_hasFvar_false_pt {e e' : Expr .anon} (h : Annot 0 e e')
    (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  hasFvar_false_of_wscoped_zero_pt (annot_wscoped h (wscoped_zero_of_hasFvar_false_pt hfv))

private theorem annotates_refl_of_letFree_hasFvar_pt :
    ∀ {e : Expr .anon}, letFree e = true → e.hasFvar = false → Annotates e e
  | .bvar _, _, _ => .bvar
  | .fvar _ _, _, hfv => by simp [Expr.hasFvar] at hfv
  | .sort _, _, _ => .sort
  | .const _ _, _, _ => .const
  | .lit _, _, _ => .lit
  | .app f a, hl, hfv => by
    simp only [letFree, Bool.and_eq_true] at hl
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .app (annotates_refl_of_letFree_hasFvar_pt hl.1 hfv.1)
      (annotates_refl_of_letFree_hasFvar_pt hl.2 hfv.2)
  | .lam ty b _, hl, hfv => by
    simp only [letFree, Bool.and_eq_true] at hl
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .lam (annotates_refl_of_letFree_hasFvar_pt hl.1 hfv.1)
      (annotates_refl_of_letFree_hasFvar_pt hl.2 hfv.2)
  | .forallE ty b _, hl, hfv => by
    simp only [letFree, Bool.and_eq_true] at hl
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .forallE (annotates_refl_of_letFree_hasFvar_pt hl.1 hfv.1)
      (annotates_refl_of_letFree_hasFvar_pt hl.2 hfv.2)
  | .letE _ _ _ _, hl, _ => nomatch hl
  | .proj _ _ e, hl, hfv => .proj (annotates_refl_of_letFree_hasFvar_pt hl hfv)

private theorem annot_self_of_annot_pt {e e' : Expr .anon} (h : Annot 0 e e')
    (hb : e.looseBVarsBounded 0 = true) (hfv : e.hasFvar = false) :
    Annot 0 e' e' := by
  have hb' : e'.looseBVarsBounded 0 = true := annot_bounded h hb
  have hfv' : e'.hasFvar = false := annot_hasFvar_false_pt h hfv
  have hl' : letFree e' = true := annot_letFree_pt h
  exact Decl.annot_of_annotates (annotates_refl_of_letFree_hasFvar_pt hl' hfv') hfv' hb' 0

private theorem constantValRunJ_self_pt {env : Env .anon} {cv : ConstantVal .anon}
    {type' : Expr .anon} (h : ConstantValRunJ rulesJ env cv type') :
    ConstantValRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ type' := by
  obtain ⟨h1, h2, h3, h4, hb, hfv, hann, hdef, hres, hsort⟩ := h
  exact ⟨h1, h2, h3, h4, annot_bounded hann hb, annot_hasFvar_false_pt hann hfv,
    annot_self_of_annot_pt hann hb hfv, hdef, hres, hsort⟩

private theorem valueFrontRunJ_self_pt {env : Env .anon} {cv : ConstantVal .anon}
    {value type' value' : Expr .anon}
    (h : ValueFrontRunJ rulesJ env cv value type' value') :
    ValueFrontRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ value' type' value' := by
  obtain ⟨hb, hfv, hann, hdef, hres, hinf⟩ := h
  exact ⟨annot_bounded hann hb, annot_hasFvar_false_pt hann hfv,
    annot_self_of_annot_pt hann hb hfv, hdef, hres, hinf⟩

private theorem nonAux_keyOf_pt (t : RoleTable) (a : _root_.Address) :
    Decl.NonAuxKey (keyOf t a) := by
  unfold keyOf
  cases t.bound.find? (fun x => x.2 == a) <;> intro _ _ h <;> cases h

private theorem memberReader_nonAux_solo_pt {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {c : Ixon.Constant} {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t (fun x => E.blobs.get? x) c id (soloSelf t a)).read e = .ok v) :
    v.RefsIn Decl.NonAuxKey :=
  Assembly.memberReader_read_refsIn_nonAux
    (cx := readCtx t (fun x => E.blobs.get? x))
    (fun ref k hk => Ix.Cert.ReaderUnits.bindingsOf_keyed _ t ref k hk)
    (fun i m k hs hr => by
      unfold soloSelf at hs
      split at hs
      · cases hs; cases hr; exact nonAux_keyOf_pt t a
      · cases hs) h

private theorem memberReader_nonAux_block_pt {t : RoleTable} {E : Ixon.Env} {B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read e = .ok v) :
    v.RefsIn Decl.NonAuxKey :=
  Assembly.memberReader_read_refsIn_nonAux
    (cx := readCtx t (fun x => E.blobs.get? x))
    (fun ref k hk => Ix.Cert.ReaderUnits.bindingsOf_keyed _ t ref k hk)
    (fun i m k hs hr => by
      unfold blockSelf at hs
      cases hget : ms[i]? with
      | none => rw [hget] at hs; cases hs
      | some m' =>
        rw [hget] at hs; cases hs; cases hr; exact nonAux_keyOf_pt t (memberAddr B i m')) h

private theorem memberReader_nonAux_none_pt {t : RoleTable} {E : Ixon.Env}
    {c : Ixon.Constant} {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t (fun x => E.blobs.get? x) c id (fun _ => none)).read e = .ok v) :
    v.RefsIn Decl.NonAuxKey :=
  Assembly.memberReader_read_refsIn_nonAux
    (cx := readCtx t (fun x => E.blobs.get? x))
    (fun ref k hk => Ix.Cert.ReaderUnits.bindingsOf_keyed _ t ref k hk)
    (fun _ _ _ hs _ => by cases hs) h

private def ValueRefsNonAux (ci : ConstantInfo .anon) : Prop :=
  ci.toConstantVal.type.RefsIn Decl.NonAuxKey ∧
  match ci with
  | .defnInfo _ v _ => v.RefsIn Decl.NonAuxKey
  | .thmInfo _ v => v.RefsIn Decl.NonAuxKey
  | _ => True

private theorem readsRecord_value_refsIn_nonAux_pt {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {c : Ixon.Constant} {ci₀ : ConstantInfo .anon} (hval : IsValueConst ci₀)
    (info : Ixon.ConstantInfo) (h : ReadsRecord t (recordOf E) (fun x => E.blobs.get? x) a c ci₀ info) :
    ValueRefsNonAux ci₀ := by
  cases info with
  | defn d =>
    obtain ⟨_, ty, val, rty, rval, hsh⟩ := h
    have hty := memberReader_nonAux_solo_pt rty
    have hvalR := memberReader_nonAux_solo_pt rval
    cases hk : d.kind with
    | defn => rw [hk] at hsh; obtain ⟨_, rfl⟩ := hsh; exact ⟨hty, hvalR⟩
    | thm => rw [hk] at hsh; subst hsh; exact ⟨hty, hvalR⟩
    | opaq => rw [hk] at hsh; subst hsh; exact ⟨hty, trivial⟩
  | axio ax =>
    obtain ⟨_, _, ty, rty, rfl⟩ := h
    exact ⟨memberReader_nonAux_none_pt rty, trivial⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, _, ty, val, rty, rval, hsh⟩ := h
    have hty := memberReader_nonAux_block_pt rty
    have hvalR := memberReader_nonAux_block_pt rval
    cases hk : d.kind with
    | defn => rw [hk] at hsh; obtain ⟨_, rfl⟩ := hsh; exact ⟨hty, hvalR⟩
    | thm => rw [hk] at hsh; subst hsh; exact ⟨hty, hvalR⟩
    | opaq => rw [hk] at hsh; subst hsh; exact ⟨hty, trivial⟩
  | quot q =>
    obtain ⟨_, _, _, hget⟩ := h
    cases hk : q.kind <;> rw [hk] at hget <;>
      simp only [BasisKind.declsA, quotSlot, QuotKind.slot, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at hget <;>
      subst hget <;>
      exact ⟨(Decl.exprNonAuxB_eq_true_iff _).mp (by decide), trivial⟩
  | recr rc =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | iPrj _ =>
    obtain ⟨_, _, _, _, _, _, rty, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | cPrj _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rty, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | rPrj _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | muts _ => exact False.elim h

private theorem reads_value_refsIn_nonAux_pt {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (hval : IsValueConst ci₀) (hr : Reads t E a ci₀) :
    ValueRefsNonAux ci₀ := by
  obtain ⟨c, _, h⟩ := hr
  exact readsRecord_value_refsIn_nonAux_pt hval c.info h

private theorem indMembersRunJ_noValue_pt {J : Judgements .anon} {bns : List (Key .anon)}
    {caps : IndCaps .anon} :
    ∀ {env₁ env₂ : Env .anon} {nonrecs : List (ConstantInfo .anon)},
      IndMembersRunJ J bns caps env₁ nonrecs env₂ →
      ∀ ci ∈ env₂.consts, ci ∈ env₁.consts ∨ ¬ IsValueConst ci
  | env₁, env₂, [], h, ci, hci => by subst h; exact Or.inl hci
  | env₁, env₂, m :: rest, h, ci, hci => by
    cases m with
    | indInfo cv _ =>
      obtain ⟨cvA, _, hrest⟩ := h
      rcases indMembersRunJ_noValue_pt hrest ci hci with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h0
        · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
        · exact Or.inl h0
      · exact Or.inr h2
    | ctorInfo cv nP nF =>
      obtain ⟨cvA, _, hrest⟩ := h
      rcases indMembersRunJ_noValue_pt hrest ci hci with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h0
        · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
        · exact Or.inl h0
      · exact Or.inr h2
    | defnInfo _ _ _ | thmInfo _ _ | axiomInfo _ | recInfo _ _ _ _ | projInfo _ =>
      obtain ⟨_, _, hfalse⟩ := h; exact hfalse.elim

private theorem indRecsFoldRunJ_noValue_pt {J : Judgements .anon} {bns : List (Key .anon)}
    {envBase envSelf : Env .anon} :
    ∀ {acc out : Env .anon} {checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      IndRecsFoldRunJ J bns envBase envSelf acc checked out →
      ∀ ci ∈ out.consts, ci ∈ acc.consts ∨ ¬ IsValueConst ci
  | acc, out, [], h, ci, hci => by subst h; exact Or.inl hci
  | acc, out, c :: rest, h, ci, hci => by
    obtain ⟨rules', _, hrest⟩ := h
    rcases indRecsFoldRunJ_noValue_pt hrest ci hci with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h0
      · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
      · exact Or.inl h0
    · exact Or.inr h2

private theorem declIndRunJ_noValue_pt {J : Judgements .anon} {env env₂ : Env .anon}
    {blk : List (ConstantInfo .anon)} (h : DeclIndRunJ J env blk env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ¬ IsValueConst ci := by
  obtain ⟨_, envM, hM, hR⟩ := h
  intro ci hci
  rcases hR with ⟨_, rfl⟩ | ⟨_, _, _, checked, _, hfold⟩
  · exact indMembersRunJ_noValue_pt hM ci hci
  · rcases indRecsFoldRunJ_noValue_pt hfold ci hci with h1 | h2
    · exact indMembersRunJ_noValue_pt hM ci h1
    · exact Or.inr h2

private theorem consSumCtors_noValue_pt {nP : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consSumCtors nP cs env).consts → ci ∈ env.consts ∨ ¬ IsValueConst ci
  | [], _, _, h => Or.inl h
  | x :: rest, env, ci, h => by
    rcases consSumCtors_noValue_pt (cs := rest) h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h0
      · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
      · exact Or.inl h0
    · exact Or.inr h2

private theorem checkNativeTable_noValue_pt {env env₂ : Env .anon} {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    (h : checkNativeTable (m := CheckM .anon) p ctorsA sortss env = .ok env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ¬ IsValueConst ci := by
  unfold checkNativeTable at h
  split at h
  · split at h
    · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv h
      intro ci hci
      rcases List.mem_cons.mp hci with rfl | h0
      · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
      · exact Or.inl h0
    · obtain rfl := Except.ok.inj h; exact fun _ h => Or.inl h
  · obtain rfl := Except.ok.inj h; exact fun _ h => Or.inl h

private theorem indRoutesJ_not_single_value_pt {env : Env .anon} {blk : List (ConstantInfo .anon)}
    {nP : Nat} {cn : ConstantInfo .anon}
    (hval : IsValueConst cn) (hfresh : env.find? cn.name = none)
    (h : IndRoutesJ rulesJ env blk nP ⟨cn :: env.consts⟩) : False := by
  have hnotmem : cn ∉ env.consts := fun hm => by
    have hs : (env.find? cn.name).isSome = true := Decl.env_find?_isSome_of_mem hm
    rw [hfresh] at hs; cases hs
  rcases h with ⟨p₀, _, hnat⟩ | hind | ⟨p₀, _, hnorec⟩ | htwin
  · obtain ⟨_, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
      hInd, _, _, _, _, _, _, _, _, _, htbl, _⟩ := hnat
    obtain ⟨_, _, _, cvS, _, _, _, _, _, hEqEnv₁⟩ := hInd
    rcases checkNativeTable_noValue_pt htbl cn List.mem_cons_self with h1 | h2
    · rcases List.mem_cons.mp h1 with hrec | h1'
      · rw [hrec] at hval
        rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
      · rcases consSumCtors_noValue_pt h1' with h3 | h4
        · rw [hEqEnv₁] at h3
          rcases List.mem_cons.mp h3 with hind' | h0
          · rw [hind'] at hval
            rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
          · exact hnotmem h0
        · exact h4 hval
    · exact h2 hval
  · rcases declIndRunJ_noValue_pt hind cn List.mem_cons_self with h0 | hnv
    · exact hnotmem h0
    · exact hnv hval
  · obtain ⟨_, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
      hInd, _, _, _, _, _, _, _, htbl, _⟩ := hnorec
    obtain ⟨_, _, _, cvS, _, _, _, _, _, hEqEnv₁⟩ := hInd
    rcases checkNativeTable_noValue_pt htbl cn List.mem_cons_self with h1 | h2
    · rcases consSumCtors_noValue_pt h1 with h3 | h4
      · rw [hEqEnv₁] at h3
        rcases List.mem_cons.mp h3 with hind' | h0
        · rw [hind'] at hval
          rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
        · exact hnotmem h0
      · exact h4 hval
    · exact h2 hval
  · obtain ⟨ws, _, hne, _, heq, _, _, _, _⟩ := htwin
    cases ws with
    | nil => exact hne rfl
    | cons w rest =>
      have hhd := (List.cons.inj (Env.mk.inj heq)).1
      rw [hhd] at hval
      rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he

private theorem basisInstallRun_length_pt :
    ∀ {env env₂ : Env .anon} {ds : List (ConstantInfo .anon)},
      BasisInstallRun env ds env₂ → env₂.consts.length = ds.length + env.consts.length
  | env, env₂, [], h => by subst h; simp
  | env, env₂, ci :: rest, ⟨_, hrest⟩ => by
    have h := basisInstallRun_length_pt hrest
    simp only [List.length_cons] at h ⊢
    omega

private theorem basisKind_declsA_len_ne_one_pt (k : BasisKind) :
    (k.declsA (md := .anon)).length ≠ 1 := by
  cases k <;> decide

/-- Transfers any `DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d₀ ⟨cn :: env.consts⟩` step
installing a fresh non-aux value constant `cn` to a `Decl.DeclNonAux` step over
`BlockRouteJ rulesJ env`. -/
theorem valueConst_declRunJ_to_blockRoute_pt {t : RoleTable} {E₀ : Ixon.Env} {env : Env .anon}
    {A : _root_.Address} {cn ci₀ : ConstantInfo .anon} {d₀ : Declaration .anon}
    (hname : cn.name = keyOf t A)
    (hfresh : env.find? (keyOf t A) = none)
    (hval : IsValueConst cn)
    (hreads : Reads t E₀ A ci₀)
    (hsto : StoredAs cn ci₀)
    (hrun : DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d₀ ⟨cn :: env.consts⟩) :
    ∃ decl : Declaration .anon,
      Decl.DeclNonAux decl ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩ := by
  have hfreshCn : env.find? cn.name = none := hname ▸ hfresh
  have hnonAuxName : Decl.NonAuxKey cn.name := hname ▸ nonAux_keyOf_pt t A
  cases d₀ with
  | defnDecl cv val hint =>
    obtain ⟨t1, v1, hcv, hvf, heq, hnat, hdm⟩ := hrun
    have hcnEq : cn = .defnInfo ⟨cv.name, cv.levelParams, t1⟩ v1 hint :=
      (List.cons.inj (Env.mk.inj heq)).1
    subst hcnEq
    have hrun' : DeclDefnRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩ v1 hint
        ⟨.defnInfo ⟨cv.name, cv.levelParams, t1⟩ v1 hint :: env.consts⟩ :=
      ⟨t1, v1, constantValRunJ_self_pt hcv, valueFrontRunJ_self_pt hvf, rfl, hnat, hdm⟩
    cases ci₀ with
    | defnInfo cv₀ val₀ hint₀ =>
      obtain ⟨⟨_, _, hannT⟩, hannV, _⟩ := hsto
      obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux_pt (Or.inl ⟨_, _, _, rfl⟩) hreads
      refine ⟨.defnDecl ⟨cv.name, cv.levelParams, t1⟩ v1 hint, ?_, hrun'⟩
      refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton.mp hci]
      exact ⟨hnonAuxName, annotates_refsIn_pt hannT hrT, annotates_refsIn_pt hannV hrV⟩
    | _ => exact hsto.2.elim
  | thmDecl cv val =>
    obtain ⟨t1, v1, hcv, hzero, hvf, heq⟩ := hrun
    have hcnEq : cn = .thmInfo ⟨cv.name, cv.levelParams, t1⟩ v1 :=
      (List.cons.inj (Env.mk.inj heq)).1
    subst hcnEq
    have hrun' : DeclThmRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩ v1
        ⟨.thmInfo ⟨cv.name, cv.levelParams, t1⟩ v1 :: env.consts⟩ :=
      ⟨t1, v1, constantValRunJ_self_pt hcv, hzero, valueFrontRunJ_self_pt hvf, rfl⟩
    cases ci₀ with
    | thmInfo cv₀ val₀ =>
      obtain ⟨⟨_, _, hannT⟩, hannV⟩ := hsto
      obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux_pt (Or.inr (Or.inl ⟨_, _, rfl⟩)) hreads
      refine ⟨.thmDecl ⟨cv.name, cv.levelParams, t1⟩ v1, ?_, hrun'⟩
      refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton.mp hci]
      exact ⟨hnonAuxName, annotates_refsIn_pt hannT hrT, annotates_refsIn_pt hannV hrV⟩
    | _ => exact hsto.2.elim
  | opaqueDecl cv val =>
    obtain ⟨t1, v1, hcv, hvf, heq⟩ := hrun
    have hcnEq : cn = .axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :=
      (List.cons.inj (Env.mk.inj heq)).1
    subst hcnEq
    have hrun' : DeclOpaqueRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩ v1
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :: env.consts⟩ :=
      ⟨t1, v1, constantValRunJ_self_pt hcv, valueFrontRunJ_self_pt hvf, rfl⟩
    cases ci₀ with
    | axiomInfo cv₀ =>
      obtain ⟨_, _, hannT⟩ := hsto.1
      obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux_pt (Or.inr (Or.inr ⟨_, rfl⟩)) hreads
      refine ⟨.opaqueDecl ⟨cv.name, cv.levelParams, t1⟩ v1, ?_, hrun'⟩
      refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton.mp hci]
      exact ⟨hnonAuxName, annotates_refsIn_pt hannT hrT, trivial⟩
    | _ => exact hsto.2.elim
  | axiomDecl cv =>
    rcases hrun with ⟨_, heq⟩ | ⟨t1, hcv, hbr⟩
    · exfalso
      have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
      simp at hlen
    · rcases hbr with ⟨hstd, heq⟩ | ⟨_, _, _, _, heq⟩
      · have hcnEq : cn = .axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :=
          (List.cons.inj (Env.mk.inj heq)).1
        subst hcnEq
        have hrun' : DeclAxiomRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩
            ⟨.axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :: env.consts⟩ :=
          Or.inr ⟨t1, constantValRunJ_self_pt hcv, Or.inl ⟨hstd, rfl⟩⟩
        cases ci₀ with
        | axiomInfo cv₀ =>
          obtain ⟨_, _, hannT⟩ := hsto.1
          obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux_pt (Or.inr (Or.inr ⟨_, rfl⟩)) hreads
          refine ⟨.axiomDecl ⟨cv.name, cv.levelParams, t1⟩, ?_, hrun'⟩
          unfold Decl.DeclNonAux
          simp only [IxVM.Consistency.installs]
          split
          · simp
          · refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
            rw [List.mem_singleton.mp hci]
            exact ⟨hnonAuxName, annotates_refsIn_pt hannT hrT, trivial⟩
        | _ => exact hsto.2.elim
      · exfalso
        have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
        simp at hlen
  | basisDecl kind =>
    exfalso
    have hlen := basisInstallRun_length_pt hrun.2
    simp only [List.length_cons] at hlen
    exact basisKind_declsA_len_ne_one_pt kind (by omega)
  | quotDecl k _ =>
    exfalso
    cases k with
    | type =>
      have hlen := basisInstallRun_length_pt hrun.2
      simp only [List.length_cons] at hlen
      exact basisKind_declsA_len_ne_one_pt .quotK (by omega)
    | ctor | lift | ind | sound =>
      have hlen := congrArg (fun e : Env .anon => e.consts.length) hrun
      simp at hlen
  | indDecl blk nP =>
    exfalso
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit blk with
    | some kind =>
      rw [hpin] at hrun
      have hlen := basisInstallRun_length_pt hrun.2
      simp only [List.length_cons] at hlen
      exact basisKind_declsA_len_ne_one_pt kind (by omega)
    | none =>
      rw [hpin] at hrun
      exact indRoutesJ_not_single_value_pt hval hfreshCn hrun

/-! ## Section 2: Model-free plain-unit steps from `UniformPrefixInv` -/

/-- Uniform model-free context for discharging all plain-unit steps of a top-walked run over
`Decl.UniformPrefixInv` (zero `Decl.PrefixInv`). -/
structure OrdinaryPlainWalkedBridge (calls : List (Call F)) (b : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (fam twin : _root_.Address → Option _root_.Address) (R : Ixon.Env) (envT : Env .anon) : Prop where
  stepCtxUniform : ∃ E : Ixon.Env,
    StepCtx.{u} calls t R envT E₀ E ∧
    Ingress.CanonicalHashCoverage E calls ∧
    (∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      Decl.UniformPrefixInv.{u} E t lim env ∧ HashKeyed t env) ∧
    (∀ (env : Env .anon) (Reg : NativeFam .anon → Prop),
      (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      UniformEnvInvReg.{u} t Reg env → NativeCapsRegComplete env Reg →
      UniformNativeReg t E env Reg) ∧
    (∀ A c rc, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
      c.info = .recr rc → fam A = none → twin A = none →
      RecMajorFreshNotBasis.{u} t envT E₀ E lim A c rc)
  nativeOneInd : ∀ A c ind, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts #[.indc ind] → fam A = none → twin A = none →
    BlockUnitRecord E₀ A c ind ∧ NativeRouteAt calls A
  otherBlock : ∀ A c ms, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts ms → ¬ (∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d) →
    (∀ ind : Ixon.Inductive, ms ≠ #[.indc ind]) → fam A = none → twin A = none →
    UniformUnitStep.{u} t envT E₀ A c

private theorem declsRunJ_snoc_pt {R : Env .anon → List (ConstantInfo .anon) → Nat → Env .anon → Prop}
    {env env₁ env₂ : Env .anon} {ds : List (Declaration .anon)} {d : Declaration .anon}
    (h1 : DeclsRunJ rulesJ R env ds env₁)
    (h2 : DeclRunJ rulesJ (R env₁) env₁ d env₂) :
    DeclsRunJ rulesJ R env (ds ++ [d]) env₂ := by
  induction h1 with
  | nil => exact .cons h2 .nil
  | cons hd _ ih => exact .cons hd (ih h2)

/-- Folds `ValueUnitStep.memberInstall_uniform` across all members `0..ms.size-1` of a definition
block, preserving `Decl.UniformPrefixInv` via `Decl.UniformPrefixInv.cons_value` and producing
a `DeclsRunJ rulesJ (BlockRouteJ rulesJ)` chain of `Decl.DeclNonAux` steps. -/
theorem defnBlock_uniformPrefix_of_memberInstall {calls : List (Call F)}
    {bAddr A : _root_.Address} {t : RoleTable} {E₀ Ec : Ixon.Env} {lc : Option Nat}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {env : Env .anon}
    (ht : t.check = .ok ()) (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀) (hst : StepStore calls t E₀ Ec)
    (hc : recordOf E₀ A = some c) (hmuts : c.info = .muts ms) (hlog : InLogic c)
    (hdefs : DefnBlock ms)
    (hchk : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lc)
    (hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x))
    (hUp : Decl.UniformPrefixInv.{u} Ec t lc env)
    (hstored : Decl.UsedRefsStored t env c)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) :
    ∃ (new : List (ConstantInfo .anon)) (ds : List (Declaration .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      Decl.UniformPrefixInv.{u} Ec t lc ⟨new ++ env.consts⟩ ∧
      (∀ d ∈ ds, Decl.DeclNonAux d) ∧
      DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨new ++ env.consts⟩ ∧
      (∀ i m, ms[i]? = some m →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t (memberAddr A i m) ∧
          Reads t E₀ (memberAddr A i m) ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, ∃ i m, ms[i]? = some m ∧ ci.name = keyOf t (memberAddr A i m)) := by
  have hbound : Bounded calls := (hst.good env none).2
  have hroles : (t.bound.toList.map (·.1)).Nodup := (RoleTable.check_nodup ht).1
  have hrecB : Ix.Cert.recordAt E₀ A = some c := (hS.recordOf_eq_recordAt A).symm.trans hc
  have hmem : ∀ i mi, ms[i]? = some mi → i < UInt64.size ∧
      Ix.Cert.recordAt E₀ (memberAddr A i mi) = some (memberProjection A i mi) :=
    fun i mi h => LoadedReads.memberCheckedLimAt_record hbound hS hcov
      (hchk i (Array.getElem?_eq_some_iff.mp h).1) h
  have hkeyM : ∀ i mi, ms[i]? = some mi → Decl.KeyFree (keyOf t (memberAddr A i mi)) :=
    fun i mi h => hkeys _ (Or.inr ⟨ms, i, mi, hmuts, h, Or.inl rfl⟩)
  have hfreshM : ∀ i mi, ms[i]? = some mi → env.find? (keyOf t (memberAddr A i mi)) = none :=
    fun i mi h => hfresh _ (Or.inr ⟨ms, i, mi, hmuts, h, Or.inl rfl⟩)
  have hdistinct : ∀ i j mi mj, ms[i]? = some mi → ms[j]? = some mj →
      keyOf t (memberAddr A i mi) = keyOf t (memberAddr A j mj) → i = j := by
    intro i j mi mj hi hj hk
    obtain ⟨di, rfl⟩ := hdefs i mi hi
    obtain ⟨dj, rfl⟩ := hdefs j mj hj
    obtain ⟨hi64, hri⟩ := hmem i _ hi
    obtain ⟨hj64, hrj⟩ := hmem j _ hj
    exact memberAddr_inj hi64 hj64 hri hrj (keyOf_inj hroles hk)
  have hfold : ∀ m, m ≤ ms.size →
      ∃ (acc : List (ConstantInfo .anon)) (ds : List (Declaration .anon)),
        (acc.map (·.name)).Nodup ∧
        (∀ ci ∈ acc, env.find? ci.name = none) ∧
        Decl.UniformPrefixInv.{u} Ec t lc ⟨acc ++ env.consts⟩ ∧
        (∀ d ∈ ds, Decl.DeclNonAux d) ∧
        DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨acc ++ env.consts⟩ ∧
        (∀ i mi, i < m → ms[i]? = some mi →
          ∃ ci ∈ acc, ∃ ci₀, ci.name = keyOf t (memberAddr A i mi) ∧
            Reads t E₀ (memberAddr A i mi) ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ acc, ∃ i mi, i < m ∧ ms[i]? = some mi ∧ ci.name = keyOf t (memberAddr A i mi)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], [], List.nodup_nil, (fun _ h => nomatch h), hUp, (fun _ h => nomatch h), .nil,
        (fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)), (fun _ h => nomatch h)⟩
    | succ m ih =>
      intro hm
      obtain ⟨acc, ds, hndAcc, hfrAcc, hUpAcc, hnaDs, hrunDs, hdoneAcc, hnamedAcc⟩ := ih (by omega)
      have hlt : m < ms.size := by omega
      obtain ⟨mi, hmi⟩ : ∃ mi, ms[m]? = some mi := ⟨ms[m], Array.getElem?_eq_getElem hlt⟩
      obtain ⟨d, rfl⟩ := hdefs m mi hmi
      have hnotacc : ∀ ci ∈ acc, ci.name ≠ keyOf t (memberAddr A m (.defn d)) := by
        intro ci hci he
        obtain ⟨i, mj, hi, hmj, hn⟩ := hnamedAcc ci hci
        have hieq := hdistinct i m mj (.defn d) hmj hmi (hn.symm.trans he)
        omega
      have hfreshCur : (⟨acc ++ env.consts⟩ : Env .anon).find?
          (keyOf t (memberAddr A m (.defn d))) = none := by
        apply find_none_of_not_storedAt
        rintro ⟨ci, hci, hn⟩
        rcases List.mem_append.mp hci with hca | hce
        · exact hnotacc ci hca hn
        · have hs := find_isSome_of_storedAt (t := t) (env := env)
            (x := memberAddr A m (.defn d)) ⟨ci, hce, hn⟩
          rw [hfreshM m _ hmi] at hs; simp at hs
      obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, hreload⟩ :=
        memberInstall_uniform ht hS hcov hst hrecB hmuts hlog hmi (hchk m hlt) (hkeyM m _ hmi)
          hUpAcc.scopedCoreFacts (usedRefsStored_append hstored acc) hfreshCur
      obtain ⟨decl, hnaDecl, hrunDecl⟩ :=
        valueConst_declRunJ_to_blockRoute_pt hname hfreshCur hval hreads hsto
          (hrunAll (IndRoutesJ rulesJ ⟨acc ++ env.consts⟩))
      have hprojEc : recordOf Ec (memberAddr A m (.defn d)) =
          some (memberProjection A m (.defn d)) :=
        hst.held (hS.recordOf_of_recordAt (hmem m _ hmi).2)
      have hnt : ∀ T : KKey, cn.name ≠ Ix.Kernel.projTableName T := fun T => by
        rw [hname]
        exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t _)
      have hind : ∀ cv caps, cn ≠ .indInfo cv caps := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ h <;> cases h
      have hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ h <;> cases h
      have hrecC : ∀ cv mI rP rls, cn ≠ .recInfo cv mI rP rls := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ _ h <;> cases h
      have hprojC : ∀ tbl, cn ≠ .projInfo tbl := by
        rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ h <;> cases h
      have hUpNext : Decl.UniformPrefixInv.{u} Ec t lc ⟨(cn :: acc) ++ env.consts⟩ :=
        hUpAcc.cons_value (a₀ := memberAddr A m (.defn d))
          (hname.trans (LoadedReads.keyOf_eq t _).symm)
          (by rw [hname]; exact hfreshCur) hnt hind hctor hrecC hprojC hnaDecl hrunDecl
          (hreload Ec hprojEc (hst.held hc) hst.runBlob)
      refine ⟨cn :: acc, ds ++ [decl], ?_, ?_, hUpNext, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmemn => ?_, hndAcc⟩
        obtain ⟨ci, hci, he⟩ := List.mem_map.mp hmemn
        exact hnotacc ci hci (he.trans hname)
      · intro ci hci
        rcases List.mem_cons.mp hci with rfl | hci'
        · rw [hname]; exact hfreshM m _ hmi
        · exact hfrAcc ci hci'
      · intro d' hd'
        rcases List.mem_append.mp hd' with h1 | h2
        · exact hnaDs d' h1
        · rw [List.mem_singleton.mp h2]; exact hnaDecl
      · exact declsRunJ_snoc_pt hrunDs hrunDecl
      · intro i mj hi hmj
        by_cases hi' : i < m
        · obtain ⟨ci, hci, ci₀', h1, h2, h3⟩ := hdoneAcc i mj hi' hmj
          exact ⟨ci, List.mem_cons_of_mem _ hci, ci₀', h1, h2, h3⟩
        · have hieq : i = m := by omega
          rw [hieq] at hmj
          rw [hmi] at hmj
          rw [hieq, ← Option.some.inj hmj]
          exact ⟨cn, List.mem_cons_self, ci₀, hname, hreads, hsto⟩
      · intro ci hci
        rcases List.mem_cons.mp hci with rfl | hci'
        · exact ⟨m, _, Nat.lt_succ_self m, hmi, hname⟩
        · obtain ⟨i, mj, hi, hmj, hn⟩ := hnamedAcc ci hci'
          exact ⟨i, mj, Nat.lt_succ_of_lt hi, hmj, hn⟩
  obtain ⟨acc, ds, hnd, hfr, hUpEnd, hna, hrun, hdone, hnamed⟩ := hfold ms.size (Nat.le_refl _)
  exact ⟨acc, ds, hnd, hfr, hUpEnd, hna, hrun,
    fun i m hm => hdone i m (Array.getElem?_eq_some_iff.mp hm).1 hm,
    fun ci hci => let ⟨i, m, _, hm, hn⟩ := hnamed ci hci; ⟨i, m, hm, hn⟩⟩

private theorem defnBlock_declsRun_of_memberInstall_uniform {calls : List (Call F)}
    {bAddr A : _root_.Address} {t : RoleTable} {E₀ Ec : Ixon.Env} {lc : Option Nat}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {env : Env .anon}
    (ht : t.check = .ok ()) (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀) (hst : StepStore calls t E₀ Ec)
    (hc : recordOf E₀ A = some c) (hmuts : c.info = .muts ms) (hlog : InLogic c)
    (hdefs : DefnBlock ms)
    (hchk : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls bAddr t A ms k lc)
    (hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x))
    (hUp : Decl.UniformPrefixInv.{u} Ec t lc env)
    (hstored : Decl.UsedRefsStored t env c)
    (hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) :
    ∃ (new : List (ConstantInfo .anon)) (ds : List (Declaration .anon)),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ d ∈ ds, Decl.DeclNonAux d) ∧
      DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨new ++ env.consts⟩ ∧
      (∀ i m, ms[i]? = some m →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t (memberAddr A i m) ∧
          Reads t E₀ (memberAddr A i m) ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new, ∃ i m, ms[i]? = some m ∧ ci.name = keyOf t (memberAddr A i m)) := by
  obtain ⟨new, ds, hnd, hfr, _, hna, hrun, hdone, hnamed⟩ :=
    defnBlock_uniformPrefix_of_memberInstall ht hS hcov hst hc hmuts hlog hdefs hchk hkeys hUp
      hstored hfresh
  exact ⟨new, ds, hnd, hfr, hna, hrun, hdone, hnamed⟩

/-- Discharges `UniformUnitStep` for a 1-member alias-former native inductive block directly from
`NativeAliasInstallOut.aliasInstall_uniform`, dispatching to Route 1
(`uniformEnvInv_of_nativeBlockNoRec`) or Route 2 (`uniformEnvInv_of_nativeNoRecAlias`). -/
theorem uniformUnitStep_of_nativeBlockAlias_or_tele {t : RoleTable} {envT : Env .anon}
    {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant} {ind : Ixon.Inductive}
    (_hmuts : c.info = .muts #[.indc ind])
    (hblock : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        (DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∨
          (DeclNativeNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
            ∀ cv caps, (⟨new ++ env.consts⟩ : Env .anon).find? p₀.cvT.name =
              some (.indInfo cv caps) → ¬ cv.HasInstSort)) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)) :
    UniformUnitStep.{u} t envT E₀ A c := by
  intro env hext hinv hrefs hfresh
  obtain ⟨blk, new, nP, nIdx, p₀, hdp, hnames, hndNew, hfreshNew, hrun, hreads, hciNames⟩ :=
    hblock env hext hinv hrefs hfresh
  rcases hrun with htele | ⟨halias, hns⟩
  · exact ⟨new, hndNew, hfreshNew,
      uniformEnvInv_of_nativeBlockNoRec hinv hdp hnames htele, hreads, hciNames⟩
  · exact ⟨new, hndNew, hfreshNew,
      uniformEnvInv_of_nativeNoRecAlias hinv hdp hnames halias hns, hreads, hciNames⟩

/-- **Discharges `UniformUnitStep.{u} t envT E₀ A c` for ALL six plain unit kinds** directly from
`Decl.UniformPrefixInv` (zero `Decl.PrefixInv`): standalone definitions, standalone
theorems/opaques, definition blocks, standalone late recursors, 1-member telescope-former native
inductive blocks, 1-member alias-former native inductive blocks (handling both Route 1 and
Route 2), and other non-modeled blocks. -/
theorem ordinaryPlainUnitStep_walked_uniform {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Env .anon}
    {fam twin : _root_.Address → Option _root_.Address}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hS : TableShape.{u} t (fun _ => True) R envT)
    (hB : OrdinaryPlainWalkedBridge.{u} calls b t E₀ lim Top fam twin R envT)
    {A : _root_.Address} {c : Ixon.Constant}
    (hT : Top A) (hU : Unclaimed fam A) (hc : recordOf E₀ A = some c)
    (hlog : InLogic c) (hkind : UnitKind c) (hfa : fam A = none) (htw : twin A = none) :
    UniformUnitStep.{u} t envT E₀ A c := by
  have hW := hOrd.1
  have ht : t.check = .ok () := hW.check_ok
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hWalk : Claim.TopWalk calls t seeds E₀ lim Top rank := ⟨b, hW, hG⟩
  obtain ⟨E, hStepCtx, hcanonCov, hUpFn, hRegFn, hRecBasis⟩ := hB.stepCtxUniform
  have hst : StepStore calls t E₀ E := hStepCtx.toStepStore
  have hP : HashedBlockProjectionsHeld E := hashedBlockProjectionsHeld_of_decoded hst.decoded
  have hns_of_fresh : ∀ (env : Env .anon), (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
    intro env hext hfresh x hx hst'
    obtain ⟨ci, hci, hname⟩ := hst'
    have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext ci hci, hname⟩
    rw [hfresh x hx] at hs; cases hs
  rcases hkind with ⟨d, hinfo⟩ | ⟨rc, hinfo⟩ | ⟨ms, hmuts⟩
  · -- Standalone definition, theorem, or opaque
    refine uniformUnitStep_of_singleDecl (Or.inl ⟨d, hinfo⟩) fun env hext hinv hrefs hfreshA => ?_
    have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
      intro x hx
      rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
      · exact hfreshA
      · exact (standalone_not_block (Or.inl ⟨d, hinfo⟩) ⟨ms, hms⟩).elim
    have hneed := Claim.TopWalk.need hWalk hT hc (Or.inl ⟨d, hinfo⟩) hlog
    have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfreshAll⟩
    have hstored : Decl.UsedRefsStored t env c :=
      usedRefsStored_of_cover hcov (hW.inertClause hT hc)
    have hchk : Claim.CheckedLimAt calls b t A lim := by
      obtain ⟨c', hc', hchk⟩ := hW.checked A hT
      rw [Option.some.inj (hc'.symm.trans hc)] at hchk
      rcases hchk with ⟨ms, hms, _⟩ | h
      · exact nomatch (hinfo.symm.trans hms)
      · exact h
    have hown : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inl ⟨d, hinfo⟩⟩
    have hkeyA : Decl.KeyFree (keyOf t A) :=
      keyFree_of_not_stored hS ht (hns_of_fresh env hext hfreshAll A hown)
    obtain ⟨hUp, _⟩ := hUpFn env hext hinv
    obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, _⟩ :=
      valueInstall_uniform ht hW.runStore hst hc hinfo hlog hchk hkeyA
        hUp.scopedCoreFacts hstored hfreshA
    obtain ⟨decl, hna, hrun⟩ :=
      valueConst_declRunJ_to_blockRoute_pt hname hfreshA hval hreads hsto
        (hrunAll (IndRoutesJ rulesJ env))
    exact ⟨cn, ci₀, decl, hname, hreads, hsto, hna, hrun⟩
  · -- Standalone late recursor
    refine uniformUnitStep_of_standaloneRecursor hinfo
      fun env Reg hext hinvReg hComp hrefs hfreshA => ?_
    have hinv : UniformEnvInv.{u} t env := UniformEnvInv.ofReg hinvReg hComp
    have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
      intro x hx
      rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
      · exact hfreshA
      · exact (standalone_not_block (Or.inr (Or.inl ⟨rc, hinfo⟩)) ⟨ms, hms⟩).elim
    have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inl ⟨rc, hinfo⟩)) hlog
    have hcover : ∀ env', HandedRefs t envT E₀ A c env' → CoverAt t env' c :=
      coverAt_of_graph hG hS htwf hT hc hneed
    have hown : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inr (Or.inl ⟨rc, hinfo⟩)⟩
    have hkeyA : Decl.KeyFree (keyOf t A) :=
      keyFree_of_not_stored hS ht (hns_of_fresh env hext hfreshAll A hown)
    obtain ⟨hUp, _⟩ := hUpFn env hext hinv
    have hreg := hRegFn env Reg hext hinvReg hComp
    have hres := hRecBasis A c rc hT hU hc hlog hinfo hfa htw
    obtain ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hsto, hfamReg, harRes, hlps, hnaR,
      hrun, _⟩ :=
      recLate_uniform hW hT hc hlog hinfo ht hW.runStore hW.hashedStored hst (hW.inertClause hT hc)
        hcover hkeyA hres hext hinvReg.nodup hUp.scopedCoreFacts hinvReg.lvClauses hreg hrefs hfreshA
    exact ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hsto, hfamReg, harRes, hlps, hnaR, hrun⟩
  · -- Mutual block: definition block, 1-member native inductive (tele or alias), or otherBlock
    by_cases hdefs : ∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d
    · refine uniformUnitStep_of_defnBlock hmuts hdefs fun env hext hinv hrefs hfresh => ?_
      have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨ms, hmuts⟩)) hlog
      have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
      have hstored : Decl.UsedRefsStored t env c :=
        usedRefsStored_of_cover hcov (hW.inertClause hT hc)
      have hchk : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls b t A ms k lim := by
        obtain ⟨c', hc', hchk⟩ := hW.checked A hT
        rw [Option.some.inj (hc'.symm.trans hc)] at hchk
        exact memberChecked_of_walked_block hW.runStore hc hmuts hchk
      have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
        fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh env hext hfresh x hx)
      obtain ⟨hUp, _⟩ := hUpFn env hext hinv
      exact defnBlock_declsRun_of_memberInstall_uniform ht hW.runStore hW.hashedStored hst
        hc hmuts hlog hdefs hchk hkeys hUp hstored hfresh
    · by_cases hone : ∃ ind : Ixon.Inductive, ms = #[.indc ind]
      · obtain ⟨ind, rfl⟩ := hone
        obtain ⟨hrec, hnat⟩ := hB.nativeOneInd A c ind hT hU hc hlog hmuts hfa htw
        have hchk : Claim.MemberCheckedLimAt calls b t A #[.indc ind] 0 lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by simp)
        by_cases htele : IsFormerTelescope t E₀ A c ind
        · -- 1-member telescope-former native inductive (Route 1)
          refine uniformUnitStep_of_nativeBlockTele hmuts fun env hext hinv hrefs hfresh => ?_
          have hbound : Bounded calls := (hst.good env none).2
          have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨#[.indc ind], hmuts⟩)) hlog
          have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
          have hstored : Decl.UsedRefsStored t env c :=
            usedRefsStored_of_cover hcov (hW.inertClause hT hc)
          have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
            fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh env hext hfresh x hx)
          obtain ⟨hUp, hHashKeyed⟩ := hUpFn env hext hinv
          obtain ⟨ty₀, bs, s, hty₀, hpb⟩ := htele
          have hfreshT : env.find? (Core.keyOf t (Core.iprjAddr A 0)) = none :=
            hfresh _ (Or.inr ⟨_, 0, .indc ind, hmuts, rfl, Or.inl rfl⟩)
          have hlen := formerTele_length_core ht hst hUp.scopedCoreFacts hrec hchk hnat hstored
            hfreshT hty₀ hpb
          have hfat : FormerAtTele t E₀ A c ind := fun ty₀' hty₀' => by
            cases Except.ok.inj (hty₀.symm.trans hty₀')
            exact ⟨bs, s, hlen ▸ Decl.stripPis_of_piBinders_sort ty₀ hpb⟩
          obtain ⟨ty₀r, csr, -, -, -, hall⟩ := blockReads_of_member_lim ht hbound hW.runStore hrec hchk
          obtain ⟨hblk, -, -⟩ := hall {}
          obtain ⟨p₀, hp₀, -⟩ := nativeParts_of_member_lim ht hbound hW.runStore hrec hchk hfat hblk hkeys
          obtain ⟨new, p₀', hp₀', hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
            nativeBlockNoRec_of_member_uniform ht hW.runStore hst hrec hchk hnat hfat hblk hp₀
              hUp.scopedCoreFacts hUp.etaStable hstored hP hHashKeyed hfresh hkeys hcanonCov
              hinv.auxSynced hinv.nodup
          exact ⟨_, new, ind.params.toNat, p₀.nIdx, p₀', hp₀', hna, hndNew, hfrNew, hrun,
            hreads, hnamed⟩
        · -- 1-member alias-former native inductive (Route 1 or Route 2)
          refine uniformUnitStep_of_nativeBlockAlias_or_tele hmuts fun env hext hinv hrefs hfresh => ?_
          have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨#[.indc ind], hmuts⟩)) hlog
          have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
          have hstored : Decl.UsedRefsStored t env c :=
            usedRefsStored_of_cover hcov (hW.inertClause hT hc)
          have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
            fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh env hext hfresh x hx)
          obtain ⟨hUp, hHashKeyed⟩ := hUpFn env hext hinv
          have halias : FormerAtAlias t E₀ A c ind := fun ty₀ hty₀ bs s hpb =>
            htele ⟨ty₀, bs, s, hty₀, hpb⟩
          have hliterals := alias_literal_keys_distinct (address := memberAddr A 0 (.indc ind))
            htwf hStepCtx.shape hext hinv.nodup
            (hfresh _ (Or.inr ⟨_, 0, .indc ind, hmuts, rfl, Or.inl rfl⟩))
          obtain ⟨blk, new, p₀, hp₀, hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
            aliasInstall_uniform ht hW.runStore hst hrec hchk hnat halias hliterals hinv.nodup
              hUp.scopedCoreFacts hUp.etaStable hstored hHashKeyed hfresh hkeys hcanonCov
              hinv.auxSynced
          exact ⟨blk, new, ind.params.toNat, ind.indices.toNat, p₀, hp₀, hna, hndNew, hfrNew,
            hrun, hreads, hnamed⟩
      · exact hB.otherBlock A c ms hT hU hc hlog hmuts hdefs
          (fun ind heq => hone ⟨ind, heq⟩) hfa htw

/-- **Discharges `PlainKindSteps.{u} t envT E₀ Top fam twin`** directly from
`Decl.UniformPrefixInv` (zero `Decl.PrefixInv`), discharging all six plain unit kinds
(`standaloneDefinition`, `standaloneTheoremOrOpaque`, `definitionBlock`, `standaloneRecursor`,
`nativeIndBlockTele`, and `nativeIndBlockAlias` via `aliasInstall_uniform`). -/
theorem ordinaryPlainKindSteps_typing_walked {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Env .anon}
    {fam twin : _root_.Address → Option _root_.Address}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hS : TableShape.{u} t (fun _ => True) R envT)
    (hB : OrdinaryPlainWalkedBridge.{u} calls b t E₀ lim Top fam twin R envT) :
    PlainKindSteps.{u} t envT E₀ Top fam twin := by
  have hW := hOrd.1
  have ht : t.check = .ok () := hW.check_ok
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hWalk : Claim.TopWalk calls t seeds E₀ lim Top rank := ⟨b, hW, hG⟩
  obtain ⟨E, hStepCtx, hcanonCov, hUpFn, hRegFn, hRecBasis⟩ := hB.stepCtxUniform
  have hst : StepStore calls t E₀ E := hStepCtx.toStepStore
  have hP : HashedBlockProjectionsHeld E := hashedBlockProjectionsHeld_of_decoded hst.decoded
  have hns_of_fresh : ∀ A c (env : Env .anon), (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
    intro A c env hext hfresh x hx hst'
    obtain ⟨ci, hci, hname⟩ := hst'
    have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext ci hci, hname⟩
    rw [hfresh x hx] at hs; cases hs
  have hval_common : ∀ A c d, Top A → recordOf E₀ A = some c → InLogic c → c.info = .defn d →
      ∀ env : Env .anon,
        (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
        (∀ x, UsedRef E₀ A x →
          (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
        env.find? (keyOf t A) = none →
        ∃ (cn ci₀ : ConstantInfo .anon) (decl : Declaration .anon),
          cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
          Decl.DeclNonAux decl ∧
          DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩ := by
    intro A c d hT hc hlog hinfo env hext hinv hrefs hfreshA
    have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
      intro x hx
      rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
      · exact hfreshA
      · exact (standalone_not_block (Or.inl ⟨d, hinfo⟩) ⟨ms, hms⟩).elim
    have hneed := Claim.TopWalk.need hWalk hT hc (Or.inl ⟨d, hinfo⟩) hlog
    have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfreshAll⟩
    have hstored : Decl.UsedRefsStored t env c :=
      usedRefsStored_of_cover hcov (hW.inertClause hT hc)
    have hchk : Claim.CheckedLimAt calls b t A lim := by
      obtain ⟨c', hc', hchk⟩ := hW.checked A hT
      rw [Option.some.inj (hc'.symm.trans hc)] at hchk
      rcases hchk with ⟨ms, hms, _⟩ | h
      · exact nomatch (hinfo.symm.trans hms)
      · exact h
    have hown : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inl ⟨d, hinfo⟩⟩
    have hkeyA : Decl.KeyFree (keyOf t A) :=
      keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfreshAll A hown)
    obtain ⟨hUp, _⟩ := hUpFn env hext hinv
    obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, _⟩ :=
      valueInstall_uniform ht hW.runStore hst hc hinfo hlog hchk hkeyA
        hUp.scopedCoreFacts hstored hfreshA
    obtain ⟨decl, hna, hrun⟩ :=
      valueConst_declRunJ_to_blockRoute_pt hname hfreshA hval hreads hsto
        (hrunAll (IndRoutesJ rulesJ env))
    exact ⟨cn, ci₀, decl, hname, hreads, hsto, hna, hrun⟩
  refine
    { standaloneDefinition := fun A c d hT _ hc hlog hinfo _ _ _ =>
        hval_common A c d hT hc hlog hinfo
      standaloneTheoremOrOpaque := fun A c d hT _ hc hlog hinfo _ _ _ =>
        hval_common A c d hT hc hlog hinfo
      standaloneRecursor := fun A c rc hT hU hc hlog hinfo hfa htw env Reg hext hinvReg hComp
          hrefs hfreshA => by
        have hinv : UniformEnvInv.{u} t env := UniformEnvInv.ofReg hinvReg hComp
        have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
          intro x hx
          rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
          · exact hfreshA
          · exact (standalone_not_block (Or.inr (Or.inl ⟨rc, hinfo⟩)) ⟨ms, hms⟩).elim
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inl ⟨rc, hinfo⟩)) hlog
        have hcover : ∀ env', HandedRefs t envT E₀ A c env' → CoverAt t env' c :=
          coverAt_of_graph hG hS htwf hT hc hneed
        have hown : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inr (Or.inl ⟨rc, hinfo⟩)⟩
        have hkeyA : Decl.KeyFree (keyOf t A) :=
          keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfreshAll A hown)
        obtain ⟨hUp, _⟩ := hUpFn env hext hinv
        have hreg := hRegFn env Reg hext hinvReg hComp
        have hres := hRecBasis A c rc hT hU hc hlog hinfo hfa htw
        obtain ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hsto, hfamReg, harRes, hlps,
          hnaR, hrun, _⟩ :=
          recLate_uniform hW hT hc hlog hinfo ht hW.runStore hW.hashedStored hst
            (hW.inertClause hT hc) hcover hkeyA hres hext hinvReg.nodup hUp.scopedCoreFacts
            hinvReg.lvClauses hreg hrefs hfreshA
        exact ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hsto, hfamReg, harRes, hlps,
          hnaR, hrun⟩
      definitionBlock := fun A c ms hT _ hc hlog hmuts hdefs _ _ env hext hinv hrefs hfresh => by
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨ms, hmuts⟩)) hlog
        have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
        have hstored : Decl.UsedRefsStored t env c :=
          usedRefsStored_of_cover hcov (hW.inertClause hT hc)
        have hchk : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls b t A ms k lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk
        have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
          fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfresh x hx)
        obtain ⟨hUp, _⟩ := hUpFn env hext hinv
        exact defnBlock_declsRun_of_memberInstall_uniform ht hW.runStore hW.hashedStored hst
          hc hmuts hlog hdefs hchk hkeys hUp hstored hfresh
      nativeIndBlockTele := fun A c ind hT hU hc hlog hmuts htele hfa htw env hext hinv hrefs
          hfresh => by
        obtain ⟨hrec, hnat⟩ := hB.nativeOneInd A c ind hT hU hc hlog hmuts hfa htw
        have hchk : Claim.MemberCheckedLimAt calls b t A #[.indc ind] 0 lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by simp)
        have hbound : Bounded calls := (hst.good env none).2
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨#[.indc ind], hmuts⟩)) hlog
        have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
        have hstored : Decl.UsedRefsStored t env c :=
          usedRefsStored_of_cover hcov (hW.inertClause hT hc)
        have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
          fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfresh x hx)
        obtain ⟨hUp, hHashKeyed⟩ := hUpFn env hext hinv
        obtain ⟨ty₀, bs, s, hty₀, hpb⟩ := htele
        have hfreshT : env.find? (Core.keyOf t (Core.iprjAddr A 0)) = none :=
          hfresh _ (Or.inr ⟨_, 0, .indc ind, hmuts, rfl, Or.inl rfl⟩)
        have hlen := formerTele_length_core ht hst hUp.scopedCoreFacts hrec hchk hnat hstored
          hfreshT hty₀ hpb
        have hfat : FormerAtTele t E₀ A c ind := fun ty₀' hty₀' => by
          cases Except.ok.inj (hty₀.symm.trans hty₀')
          exact ⟨bs, s, hlen ▸ Decl.stripPis_of_piBinders_sort ty₀ hpb⟩
        obtain ⟨ty₀r, csr, -, -, -, hall⟩ := blockReads_of_member_lim ht hbound hW.runStore hrec hchk
        obtain ⟨hblk, -, -⟩ := hall {}
        obtain ⟨p₀, hp₀, -⟩ := nativeParts_of_member_lim ht hbound hW.runStore hrec hchk hfat hblk hkeys
        obtain ⟨new, p₀', hp₀', hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
          nativeBlockNoRec_of_member_uniform ht hW.runStore hst hrec hchk hnat hfat hblk hp₀
            hUp.scopedCoreFacts hUp.etaStable hstored hP hHashKeyed hfresh hkeys hcanonCov
            hinv.auxSynced hinv.nodup
        exact ⟨_, new, ind.params.toNat, p₀.nIdx, p₀', hp₀', hna, hndNew, hfrNew, hrun,
          hreads, hnamed⟩
      nativeIndBlockAlias := fun A c ind hT hU hc hlog hmuts hnotTele hfa htw env hext hinv hrefs
          hfresh => by
        obtain ⟨hrec, hnat⟩ := hB.nativeOneInd A c ind hT hU hc hlog hmuts hfa htw
        have hchk : Claim.MemberCheckedLimAt calls b t A #[.indc ind] 0 lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by simp)
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨#[.indc ind], hmuts⟩)) hlog
        have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
        have hstored : Decl.UsedRefsStored t env c :=
          usedRefsStored_of_cover hcov (hW.inertClause hT hc)
        have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
          fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfresh x hx)
        obtain ⟨hUp, hHashKeyed⟩ := hUpFn env hext hinv
        have halias : FormerAtAlias t E₀ A c ind := fun ty₀ hty₀ bs s hpb =>
          hnotTele ⟨ty₀, bs, s, hty₀, hpb⟩
        have hliterals := alias_literal_keys_distinct (address := memberAddr A 0 (.indc ind))
          htwf hStepCtx.shape hext hinv.nodup
          (hfresh _ (Or.inr ⟨_, 0, .indc ind, hmuts, rfl, Or.inl rfl⟩))
        obtain ⟨blk, new, p₀, hp₀, hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
          aliasInstall_uniform ht hW.runStore hst hrec hchk hnat halias hliterals hinv.nodup
            hUp.scopedCoreFacts hUp.etaStable hstored hHashKeyed hfresh hkeys hcanonCov
            hinv.auxSynced
        exact ⟨blk, new, ind.params.toNat, ind.indices.toNat, p₀, hp₀, hna, hndNew, hfrNew,
          hrun, hreads, hnamed⟩
      otherBlock := hB.otherBlock }

/-! ## Section 3: Unconditional `ordinaryFam`/`ordinaryTwin` route & `otherBlock` refusal -/

/-- Extracts `ModeledCallAt` from a top-walked inductive member on `ModeledRouteAt` at any
limit `lim : Option Nat`. -/
theorem modeledCallAt_of_memberInd_lim {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    {k : Nat}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hbound : Bounded calls)
    (hrecB : recordOf E₀ B = some cb) (hmuts : cb.info = .muts ms) (hlogic : InLogic cb)
    (hk : ms[k]? = some (.indc ind))
    (hrecP : recordOf E₀ (memberAddr B k (.indc ind)) = some (memberProjection B k (.indc ind)))
    (hchk : Claim.MemberCheckedLimAt calls b t B ms k lim)
    (hmod : ModeledRouteAt calls B) :
    ∃ rb, ModeledCallAt calls b t E₀ lim Top B rb := by
  have hS := hOrd.1.runStore
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_pa, hblk_pa, ev_pa, hcl_pa, hsub_pa,
    hrc_pre, hrc_m, ev_ld, _, hsub_ld, hld, ev_chk, _, hsub_chk⟩ := hchk
  have hlen : ms.toList.length < 2 ^ 39 :=
    RomBound.bounded_length_lt hbound hcl_pa (List.Mem.head _) hmem_pa
  have hk_sz : k < ms.size := (Array.getElem?_eq_some_iff.mp hk).1
  have hk_lt : k < ms.toList.length := by simpa using hk_sz
  have hk_val : ((k : F)).val = k :=
    ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
  obtain ⟨b', hb', rfl⟩ := hblk_pa
  obtain ⟨-, -, -, mc', a', hget', ha', hproj, -⟩ :=
    Ingress.projection_addr_hashed_spec hmem_pa hb' ev_pa
  rw [hk_val] at hget' hproj
  have hget_list : ms.toList[k]? = some (.indc ind) := by simpa using hk
  rw [hget_list] at hget'
  cases hget'
  have ha'_eq : Core.ixAddr a' = memberAddr (Core.ixAddr b') k (.indc ind) :=
    hproj.trans (LoadedReads.memberAddr_eq_projAddr _ k (.indc ind)).symm
  have hbound_ld : Bounded cs_load := RomBound.bounded_mono hbound hsub_ld
  obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
    Ingress.get_ci_loadedRecords_spec hbound_ld ha' ev_ld
  rw [ha'_eq] at hblake
  have hrecP' : Ix.Cert.recordAt E₀ (memberAddr (Core.ixAddr b') k (.indc ind)) =
      some (memberProjection (Core.ixAddr b') k (.indc ind)) :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecP
  have hrecB' : Ix.Cert.recordAt E₀ (Core.ixAddr b') = some cb :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecB
  obtain ⟨-, -, v', hld', hraw⟩ :=
    LoadedReads.loadedRecords_record hS hsub_ld hhash hblake hL1 hrecP'
  have hvv : v' = v := Except.ok.inj (hld'.symm.trans hld)
  subst hvv
  have hinfo : (memberProjection (Core.ixAddr b') k (.indc ind)).info =
      .iPrj ⟨k.toUInt64, Core.ixAddr b'⟩ := rfl
  unfold Ingress.RawCIRep at hraw
  rw [hinfo] at hraw
  obtain ⟨-, lcB, cb', ms', ind', blobs, hgetB, -, -, hexB, -, hcb', hms', -, raw⟩ := hraw
  obtain ⟨hhB, haB⟩ := hload_ld.1 _ lcB hgetB
  have hcb_eq : cb' = cb := hS.record_eq hrecB' (Core.hashed_mono hsub_ld hhB) haB hexB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
  subst ms'
  obtain ⟨-, -, -, -, -, tyPtr, blkPtr, b0, hb_eq, hbp_m, hv, -⟩ := raw
  subst hv
  have hsafe : ind'.isUnsafe = false := by
    have hl := hlogic
    simp only [IxVM.Consistency.InLogic, hmuts] at hl
    exact (hl (.indc ind') (List.mem_of_getElem? hms')).1
  simp only [Ingress.repBoolField, hsafe, Bool.false_eq_true, ↓reduceIte] at ev_chk
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
  | .Axiom_other_other (hv37 := hv) ..
  | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
  | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) ..
  | .Rec_n0 (hv2727 := hv) .. | .Rec_other (hv2727 := hv) .. =>
    injection hv with _ htag _; exact absurd htag (by decide)
  | .Induct_n0 (x_ind_block := xblk)
      (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1427 := m1427) (m1470 := m1470) (cs1503 := cs_mod)
      (ev14 := ev_iu) (hv1240 := hv_ind) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := ev_mod) (hc1634 := hc) .. =>
    injection hv_ind with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with hblk _
    subst hblk
    have e_1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc m1283 _
    have e_1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc m1376 _
    have e_1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc m1333 _
    have e_to_1470 : Heap.Extends m_chk m1470 :=
      ev_iu.heap_extends.trans (ev_ws.heap_extends.trans
        (e_1376.trans (e_1354.trans (ev_emb.heap_extends.trans
          (e_1427.trans (ev_es.heap_extends.trans (ev_saf.heap_extends.trans
            ev_mk.heap_extends)))))))
    have hbp := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_1470 hbp_m
    exact absurd rfl (hmod _ _ _ _ _ b0 ev_mod
      (fun cl hcl => hsub_chk cl (by rw [hc]; simp [hcl])) hbp hb_eq)
  | .Induct_other_other (hv1240 := hv_ind) (hne1975 := hne_u) .. =>
    injection hv_ind with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with hiu _
    exact absurd hiu.symm hne_u
  | .Induct_other_n0 (x_ind_block := xblk)
      (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1427 := m1427) (m1749 := m1701) (m1793 := m1745) (m1841 := m1793) (m1854 := m1806)
      (ev14 := ev_iu) (hv1240 := hv_ind) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := ev_mod) (ev1663 := ev_role)
      (ev1711 := ev_fa) (ev1759 := ev_tele)
      (hm1849 := hm1793) (ev1805 := ev_rsl) (ev1866 := ev_mc) (hc1974 := hc) .. =>
    injection hv_ind with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with hblk _
    subst hblk
    have e_1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc m1283 _
    have e_1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc m1376 _
    have e_1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc m1333 _
    have e_1793 : Heap.Extends m1701 m1793 := by rw [hm1793]; exact Heap.Extends.snoc m1701 _
    have e_to_1806 : Heap.Extends m_chk m1806 :=
      ev_iu.heap_extends.trans (ev_ws.heap_extends.trans
        (e_1376.trans (e_1354.trans (ev_emb.heap_extends.trans
          (e_1427.trans (ev_es.heap_extends.trans (ev_saf.heap_extends.trans
            (ev_mk.heap_extends.trans (ev_mod.heap_extends.trans
              (ev_role.heap_extends.trans
                (ev_fa.heap_extends.trans (ev_tele.heap_extends.trans
                  (e_1793.trans (ev_rsl.heap_extends.trans ev_mc.heap_extends))))))))))))))
    have hrc1806 : Claim.RCLimRep t b lim m1806 rc := hrc_m.mono e_to_1806
    have hcall : (⟨"KernelModeled::check_modeled_block", [rc, blkPtr], m1806⟩ : Call F) ∈ calls :=
      hsub_chk _ (by rw [hc]; simp)
    obtain ⟨locator, mid, after, recAddr, owner, c_rb, hloc, hrecA, hownA, hchkR, hrecRb, hrefs⟩ :=
      hOrd.2 rc blkPtr m1806 hrc1806 hcall
    have hbp1806 := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_1806 hbp_m
    have hownEq : owner = b0 :=
      Aiur.Library.IxVMRep.repAddressRef_det Aiur.Library.U32.Goldilocks.compatible hownA hbp1806
    rw [hownEq, hb_eq] at hrefs
    exact ⟨ixAddr recAddr, rc, blkPtr, locator, m1806, mid, after, recAddr, owner, c_rb,
      hrc1806, hcall, hloc, hrecA, hownA, hownEq ▸ hb_eq, rfl, hchkR, hrecRb, hrefs⟩

private theorem is_muts_block_of_muts_pt {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {a : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {x_a r : SourceValue F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (ha : Core.BaseSeams.addr h x_a a)
    (hc : recordOf E₀ a = some c) (hms : c.info = .muts ms)
    (ev : ObsFn Obs.W "KernelCheck::is_muts_block" [x_a] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    Heap.Extends h h' ∧ r = .field 1 := by
  match Obs.«KernelCheck::is_muts_block».obs ev with
  | .Muts (ev14 := ev14) (he90 := hr) (he91 := hh) .. =>
    exact ⟨hh ▸ ev14.heap_extends, hr⟩
  | .other (ev14 := ev14) (hne93 := hne) (hc99 := hcs) .. =>
    exfalso
    obtain ⟨-, _, c', -, hh, haddr, -, hexact, hrep, -⟩ := Claim.load_verified_constant_de ha ev14
    have hcc : c' = c :=
      hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
        (Claim.hashed_mono (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) hh) haddr hexact
    subst c'
    obtain ⟨infoVal, _, _, _, _, hmk, hinfo, -, -, -, -⟩ := hrep
    rw [hms] at hinfo
    obtain ⟨mv, hmv, -⟩ := hinfo
    injection hmk with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hmv
    exact hne [mv] rfl hmv

/-- Observed `KernelModeled::check_family` call authenticating recursor block `rb'` for inductive
block `B` at `(t, b, lim)` (structurally identical to `OrdinaryGraphs.CheckFamilyCallAt`). -/
def PlainCheckFamilyCallAt (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (B rb' : _root_.Address) : Prop :=
  ∃ (rc block recBlock r : SV) (h h' : Heap F) (cs : List (Call F))
    (owner recAddr : ByteAddr) (c : Ixon.Constant),
    Claim.RCLimRep t b lim h rc ∧
    AddressRef h owner block ∧ ixAddr owner = B ∧
    AddressRef h recAddr recBlock ∧ ixAddr recAddr = rb' ∧
    (⟨"KernelModeled::check_family", [rc, block, recBlock], h⟩ : Call F) ∈ calls ∧
    ObsFn Obs.W "KernelModeled::check_family" [rc, block, recBlock] h r h' cs ∧
    (∀ cl ∈ cs, cl ∈ calls) ∧
    recordOf E₀ rb' = some c

/-- Any top-walked non-empty recursor block (`c.info = .muts ms`, `0 < ms.size`, all `.recr`)
is checked through `check_const`'s `.Rec_other` arm (`.Rec_n0` is impossible because
`check_recursor_member` forces `rec_block = parent_blk`, contradicting all-recursors vs an
inductive member), yielding an inductive block `B` (`OrdinaryIndBlock E₀ B`) and an observed
`KernelModeled::check_family` call authenticating `(B, A)`. -/
theorem recBlock_checkFamilyObs_of_member {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {A : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hW : Claim.TopWalkCore calls b t seeds E₀ lim Top rank)
    (hbound : Bounded calls)
    (hrecA : recordOf E₀ A = some c) (hmuts : c.info = .muts ms)
    (hpos : 0 < ms.size) (hallRec : ∀ m ∈ ms.toList, ∃ r, m = Ixon.MutConst.recr r)
    (hchk : Claim.MemberCheckedLimAt calls b t A ms 0 lim) :
    ∃ B, OrdinaryIndBlock E₀ B ∧ PlainCheckFamilyCallAt calls b t E₀ lim B A := by
  have hS := hW.runStore
  have hH := hW.hashedStored
  obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 := ⟨ms[0], Array.getElem?_eq_getElem hpos⟩
  obtain ⟨rc0, rfl⟩ := hallRec m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_pa, hblk_pa, ev_pa, hcl_pa, hsub_pa,
    hrc_pre, hrc_m, ev_ld, _, hsub_ld, hld, ev_chk, _, hsub_chk⟩ := hchk
  obtain ⟨b_a, hb_a, rfl⟩ := hblk_pa
  obtain ⟨-, -, -, mc', a', hget', ha', hproj, -⟩ :=
    Ingress.projection_addr_hashed_spec hmem_pa hb_a ev_pa
  rw [Nat.cast_zero, ZMod.val_zero] at hget' hproj
  have hget_list : ms.toList[0]? = some (.recr rc0) := by simpa using hm0
  rw [hget_list] at hget'
  cases hget'
  have ha'_eq : Core.ixAddr a' = memberAddr (Core.ixAddr b_a) 0 (.recr rc0) :=
    hproj.trans (LoadedReads.memberAddr_eq_projAddr _ 0 (.recr rc0)).symm
  have hbound_ld : Bounded cs_load := RomBound.bounded_mono hbound hsub_ld
  obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
    Ingress.get_ci_loadedRecords_spec hbound_ld ha' ev_ld
  rw [ha'_eq] at hblake
  have hrecP : Ix.Cert.recordAt E₀ (memberAddr (Core.ixAddr b_a) 0 (.recr rc0)) =
      some (memberProjection (Core.ixAddr b_a) 0 (.recr rc0)) :=
    (LoadedReads.memberCheckedLimAt_record hbound hS hH
      ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
        cs_pa, cs_load, cs_chk, hmem_pa, ⟨b_a, hb_a, rfl⟩, ev_pa, hcl_pa, hsub_pa,
        hrc_pre, hrc_m, ev_ld, ‹_›, hsub_ld, hld, ev_chk, ‹_›, hsub_chk⟩ hm0).2
  have hrecA' : Ix.Cert.recordAt E₀ (Core.ixAddr b_a) = some c :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecA
  obtain ⟨-, -, v', hld', hraw⟩ :=
    LoadedReads.loadedRecords_record hS hsub_ld hhash hblake hL1 hrecP
  have hvv : v' = v := Except.ok.inj (hld'.symm.trans hld)
  subst hvv
  have hinfo : (memberProjection (Core.ixAddr b_a) 0 (.recr rc0)).info =
      .rPrj ⟨(0 : Nat).toUInt64, Core.ixAddr b_a⟩ := rfl
  unfold Ingress.RawCIRep at hraw
  rw [hinfo] at hraw
  obtain ⟨-, lcB, cb', ms', rc', blobs, hgetB, -, -, hexB, -, hcb', hms', -, raw⟩ := hraw
  obtain ⟨hhB, haB⟩ := hload_ld.1 _ lcB hgetB
  have hcb_eq : cb' = c := hS.record_eq hrecA' (Core.hashed_mono hsub_ld hhB) haB hexB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
  subst ms'
  obtain ⟨-, -, -, -, -, -, tyPtr, rulesPtr, blkPtr, b0, hb0_eq, hbp_m, hv_eq, -⟩ := raw
  subst hv_eq
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
  | .Axiom_other_other (hv37 := hv) ..
  | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
  | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
  | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
  | .Induct_other_other (hv1240 := hv) ..
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. =>
    injection hv with _ htag _; exact absurd htag (by decide)
  | .Rec_n0 (m2789 := m2789) (m2857 := m2857) (hv2727 := hv)
      (ev14 := e1) (ev2801 := e2) (hm2865 := hm) (ev2838 := e3) (ev2882 := e4)
      (ev2912 := e5) (ev2942 := ev_cbk) (ev2964 := ev_rfb) (ev2986 := ev_bm)
      (ev3068 := ev_crm) (hc3093 := hc) .. =>
    exfalso
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    have hx_rb : blkPtr = _ := hargs.2.2.2.2.2.2.2.2.2.1
    have e2857 : Heap.Extends m2789 m2857 := by rw [hm]; exact Heap.Extends.snoc _ _
    have ext_to_crm : Heap.Extends m_chk _ :=
      e1.heap_extends.trans (e2.heap_extends.trans (e2857.trans
        (e3.heap_extends.trans (e4.heap_extends.trans (e5.heap_extends.trans
          (ev_cbk.heap_extends.trans (ev_rfb.heap_extends.trans ev_bm.heap_extends)))))))
    match Obs.«KernelCheck::check_recursor_member».obs ev_crm with
    | .run (cs140 := cs_p) (hv15 := hv_crm) (ev85 := ev_r2p) (ev142 := ev_ci_p) (ld136 := ld_p)
        (ev233 := ev_bm_p) (ev278 := ev_m1) (ev292 := ev_m2) (op272 := op_mul1)
        (ev314 := ev_aeq) (op308 := op_sub) (op264 := op_mul2) (heq357 := h0)
        (hc898 := hc_crm) .. =>
      injection hv_crm with _ _ hargs'
      simp only [List.cons.injEq, and_true] at hargs'
      have hx_rb' : blkPtr = _ := hargs'.2.2.2.2.2.2.2.2.2.1
      have hsub_ci_p : ∀ cl ∈ cs_p, cl ∈ calls := fun cl hcl =>
        hsub_chk cl (by rw [hc]; simp [hc_crm, hcl])
      obtain ⟨b_p, _, _, ip_p, cp, msp, indp, hbp_rep, -, -, -, -, -, hbl_p, hmj⟩ :=
        Claim.get_ci_induct_head ev_ci_p ld_p
      obtain ⟨hcp, hmsp⟩ := (hbl_p.mono hsub_ci_p).stored hH
      have ext_m1 := ext_to_crm.trans (ev_r2p.heap_extends.trans
        (ev_ci_p.heap_extends.trans ev_bm_p.heap_extends))
      have ha_m1 : Aiur.Library.Bytes.RepAddressRef Core.addrTy _ b0 _ :=
        hx_rb' ▸ Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_m1 hbp_m
      obtain ⟨ext_m1', hm1_eq⟩ :=
        is_muts_block_of_muts_pt hS ⟨b0, ha_m1, hb0_eq⟩ hrecA hmuts ev_m1
          (fun cl hcl => hsub_chk cl (by rw [hc]; simp [hc_crm, hcl]))
      have hp_m2 := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy
        (ev_bm_p.heap_extends.trans ext_m1') hbp_rep
      obtain ⟨ext_m2', hm2_eq⟩ :=
        is_muts_block_of_muts_pt hS ⟨b_p, hp_m2, rfl⟩ hcp hmsp ev_m2
          (fun cl hcl => hsub_chk cl (by rw [hc]; simp [hc_crm, hcl]))
      obtain ⟨haeq, -⟩ := IxVM.Refinement.Lib.address_eq_spec ev_aeq
        (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy (ext_m1'.trans ext_m2') ha_m1)
        (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_m2' hp_m2)
      have hb0_bp : b0 = b_p := by
        by_cases he : b0 = b_p
        · exact he
        · rw [ite_eq_right he] at haeq
          rw [hm1_eq, hm2_eq] at op_mul1
          simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op_mul1
          subst op_mul1
          rw [haeq] at op_sub
          simp only [Aiur.evalBinOp, sub_zero, Except.ok.injEq] at op_sub
          subst op_sub
          simp only [Aiur.evalBinOp, mul_one, Except.ok.injEq] at op_mul2
          exact absurd (Aiur.Value.field.inj (op_mul2.trans h0)) (by decide)
      subst hb0_bp
      rw [hb0_eq] at hcp
      have hcp_eq : cp = c := Option.some.inj (hcp.symm.trans hrecA)
      subst cp
      have hmsp_eq : msp = ms := Ixon.ConstantInfo.muts.inj (hmsp.symm.trans hmuts)
      subst msp
      have hmem_ind : .indc indp ∈ ms.toList := List.mem_of_getElem? hmj
      obtain ⟨r', hr'⟩ := hallRec (.indc indp) hmem_ind
      cases hr'
  | .Rec_other (m2789 := m2789) (m2857 := m2857) (cs2962 := cs_rfb) (cs3155 := cs_fam)
      (hv2727 := hv) (ev14 := e1) (ev2801 := e2) (hm2865 := hm) (ev2838 := e3)
      (ev2882 := e4) (ev2912 := e5) (ev2942 := ev_cbk) (ev2964 := ev_rfb)
      (ev2986 := ev_bm) (ev3157 := ev_cf) (hc3182 := hc) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    have hx_rb : blkPtr = _ := hargs.2.2.2.2.2.2.2.2.2.1
    have e2857 : Heap.Extends m2789 m2857 := by rw [hm]; exact Heap.Extends.snoc _ _
    have ext_to_cf : Heap.Extends m_chk _ :=
      e1.heap_extends.trans (e2.heap_extends.trans (e2857.trans
        (e3.heap_extends.trans (e4.heap_extends.trans (e5.heap_extends.trans
          (ev_cbk.heap_extends.trans (ev_rfb.heap_extends.trans ev_bm.heap_extends)))))))
    have hsubF : ∀ cl ∈ cs_rfb, cl ∈ calls := fun cl hcl => hsub_chk cl (by rw [hc]; simp [hcl])
    have hsubCF : ∀ cl ∈ cs_fam, cl ∈ calls := fun cl hcl => hsub_chk cl (by rw [hc]; simp [hcl])
    match Obs.«KernelModeled::rec_family_block».obs ev_rfb with
    | .run (cs266 := headCalls) (ev268 := headLoad) (ld262 := headInfo) (he331 := hfb)
        (he332 := hheap) (hc333 := famEq) .. =>
      subst hfb hheap
      have hsubH : ∀ cl ∈ headCalls, cl ∈ calls := fun cl hcl => hsubF cl (by rw [famEq]; simp [hcl])
      obtain ⟨bB, -, -, -, cbB, msB, -, hbrep, -, -, -, -, -, hblB, -⟩ :=
        Claim.get_ci_induct_head headLoad headInfo
      have hbrep_cf := Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ev_bm.heap_extends hbrep
      have horig := originalRows hbound hsubCF hbrep_cf ev_cf
      obtain ⟨bytesB, cB, msB', -, -, -, -, -, -, -, -, -, hhashB, hblB', hdeB, hmutsB', hposB',
        -, hallInd', -⟩ := horig
      have hrecB : recordOf E₀ (ixAddr bB) = some cB := by
        obtain ⟨hrecB', _⟩ := (hblB.mono hsubH).stored hH
        have hcc : cB = cbB := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecB')
          hhashB (by simpa using hblB') hdeB
        rw [hcc]; exact hrecB'
      refine ⟨ixAddr bB, ⟨cB, msB', hrecB, hmutsB', hposB', hallInd'⟩,
        rc, _, _, _, _, _, cs_fam, bB, b0, c, hrc_m.mono ext_to_cf, hbrep_cf, rfl,
        hx_rb ▸ Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy ext_to_cf hbp_m,
        hb0_eq, hsub_chk _ (by rw [hc]; simp), ev_cf, hsubCF, hrecA⟩

/-- **Unconditional discharge of `PlainKindSteps.{u}`** for `fam = ordinaryFam ...` and
`twin = ordinaryTwin ...`: discharges `CanonicalHashCoverage`, `RecMajorFreshNotBasis`,
`nativeOneInd`, `otherBlock` refusal (both multi-inductive and non-empty recursor blocks),
and all 6 plain unit kinds directly from `Decl.UniformPrefixInv`. -/
theorem ordinaryPlainKindSteps_of_ordinaryFamTwin {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {R : Ixon.Env} {envT : Env .anon}
    {IsTwinOf : _root_.Address → _root_.Address → Prop}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hS : TableShape.{u} t (fun _ => True) R envT)
    (hTwinOf : ∀ B rb', OrdinaryIndBlock E₀ B → PlainCheckFamilyCallAt calls b t E₀ lim B rb' →
      IsTwinOf B rb')
    (hCtx : ∃ E : Ixon.Env,
      StepCtx.{u} calls t R envT E₀ E ∧
      (∀ env : Env .anon,
        (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
        Decl.UniformPrefixInv.{u} E t lim env ∧ HashKeyed t env) ∧
      (∀ (env : Env .anon) (Reg : NativeFam .anon → Prop),
        (∀ ci ∈ envT.consts, ci ∈ env.consts) →
        UniformEnvInvReg.{u} t Reg env → NativeCapsRegComplete env Reg →
        UniformNativeReg t E env Reg)) :
    PlainKindSteps.{u} t envT E₀ Top
      (ordinaryFam calls b t envT E₀ lim Top)
      (ordinaryTwin E₀ Top (ordinaryFam calls b t envT E₀ lim Top) IsTwinOf) := by
  let fam := ordinaryFam calls b t envT E₀ lim Top
  let twin := ordinaryTwin E₀ Top fam IsTwinOf
  have hW := hOrd.1
  have ht : t.check = .ok () := hW.check_ok
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hWalk : Claim.TopWalk calls t seeds E₀ lim Top rank := ⟨b, hW, hG⟩
  obtain ⟨E, hStepCtx, hUpFn, hRegFn⟩ := hCtx
  have hst : StepStore calls t E₀ E := hStepCtx.toStepStore
  have hbound : Bounded calls := (hst.good Env.empty none).2
  have hP : HashedBlockProjectionsHeld E := hashedBlockProjectionsHeld_of_decoded hst.decoded
  have hcanon₀ : Ingress.CanonicalHashCoverage E₀ calls := by
    intro bytes value hashed size exactRead
    obtain ⟨entry, stored, bytesEq, cached⟩ := hW.hashedStored bytes value hashed size
      (Ingress.deConstant_of_deConstantExact exactRead) exactRead
    refine ⟨⟨entry, value, stored, cached, ?_⟩, rfl⟩
    rw [bytesEq]; exact exactRead
  have hcanonCov : Ingress.CanonicalHashCoverage E calls :=
    Assembly.canonicalHashCoverage_frame hcanon₀ hStepCtx.recordsFor.1
      (fun a v h => hStepCtx.runRecord a v ((hW.runStore.recordOf_eq_recordAt a).trans h))
  have hns_of_fresh : ∀ A c (env : Env .anon), (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∀ x, ConstAddrOf A c x → ¬ StoredAt t envT x := by
    intro A c env hext hfresh x hx hst'
    obtain ⟨ci, hci, hname⟩ := hst'
    have hs := find_isSome_of_storedAt (t := t) (env := env) (x := x) ⟨ci, hext ci hci, hname⟩
    rw [hfresh x hx] at hs; cases hs
  have hval_common : ∀ A c d, Top A → recordOf E₀ A = some c → InLogic c → c.info = .defn d →
      ∀ env : Env .anon,
        (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
        (∀ x, UsedRef E₀ A x →
          (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
        env.find? (keyOf t A) = none →
        ∃ (cn ci₀ : ConstantInfo .anon) (decl : Declaration .anon),
          cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
          Decl.DeclNonAux decl ∧
          DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩ := by
    intro A c d hT hc hlog hinfo env hext hinv hrefs hfreshA
    have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
      intro x hx
      rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
      · exact hfreshA
      · exact (standalone_not_block (Or.inl ⟨d, hinfo⟩) ⟨ms, hms⟩).elim
    have hneed := Claim.TopWalk.need hWalk hT hc (Or.inl ⟨d, hinfo⟩) hlog
    have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfreshAll⟩
    have hstored : Decl.UsedRefsStored t env c :=
      usedRefsStored_of_cover hcov (hW.inertClause hT hc)
    have hchk : Claim.CheckedLimAt calls b t A lim := by
      obtain ⟨c', hc', hchk⟩ := hW.checked A hT
      rw [Option.some.inj (hc'.symm.trans hc)] at hchk
      rcases hchk with ⟨ms, hms, _⟩ | h
      · exact nomatch (hinfo.symm.trans hms)
      · exact h
    have hown : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inl ⟨d, hinfo⟩⟩
    have hkeyA : Decl.KeyFree (keyOf t A) :=
      keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfreshAll A hown)
    obtain ⟨hUp, _⟩ := hUpFn env hext hinv
    obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, _⟩ :=
      valueInstall_uniform ht hW.runStore hst hc hinfo hlog hchk hkeyA
        hUp.scopedCoreFacts hstored hfreshA
    obtain ⟨decl, hna, hrun⟩ :=
      valueConst_declRunJ_to_blockRoute_pt hname hfreshA hval hreads hsto
        (hrunAll (IndRoutesJ rulesJ env))
    exact ⟨cn, ci₀, decl, hname, hreads, hsto, hna, hrun⟩
  have hnative_of_fresh : ∀ A c ind, Top A → recordOf E₀ A = some c → InLogic c →
      c.info = .muts #[.indc ind] → fam A = none →
      ∀ env : Env .anon, (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      BlockUnitRecord E₀ A c ind ∧ NativeRouteAt calls A := by
    intro A c ind hT hc hlog hmuts hfa env hext hfresh
    have hmem := hG.members A c #[.indc ind] hT hc hmuts 0 (.indc ind) rfl
    have hrec : BlockUnitRecord E₀ A c ind :=
      ⟨hc, hmuts, hlog, hmem.1, fun j hj => hmem.2 ind j rfl hj⟩
    refine ⟨hrec, ?_⟩
    by_contra hnn
    obtain ⟨c', hc', hchk⟩ := hW.checked A hT
    rw [Option.some.inj (hc'.symm.trans hc)] at hchk
    have hmod : ModeledRouteAt calls A :=
      (Typing.modeled_of_offNativeRoute hW.runStore hst hcanonCov hrec hchk hnn).1
    have hchk0 : Claim.MemberCheckedLimAt calls b t A #[.indc ind] 0 lim :=
      memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by simp)
    obtain ⟨rb, hcall⟩ := modeledCallAt_of_memberInd_lim hOrd hbound hc hmuts hlog rfl hmem.1
      hchk0 hmod
    have hx0 : ConstAddrOf A c (memberAddr A 0 (.indc ind)) :=
      Or.inr ⟨#[.indc ind], 0, .indc ind, hmuts, rfl, Or.inl rfl⟩
    have hns0 : ¬ StoredAt t envT (memberAddr A 0 (.indc ind)) :=
      hns_of_fresh A c env hext hfresh _ hx0
    have hMod : IsModeledUnit calls b t envT E₀ lim Top A :=
      ⟨hT, ⟨c, #[.indc ind], hc, hmuts, by simp, fun m hm => ⟨ind, by simpa using hm⟩⟩,
        ⟨c, hc, hlog, _, hx0, hns0⟩, ⟨rb, hcall⟩⟩
    have hsome : fam A = some (Classical.choose hMod.2.2.2) := by
      dsimp only [fam, ordinaryFam]; exact dite_eq_left hMod
    exact nomatch hfa.symm.trans hsome
  refine
    { standaloneDefinition := fun A c d hT _ hc hlog hinfo _ _ _ =>
        hval_common A c d hT hc hlog hinfo
      standaloneTheoremOrOpaque := fun A c d hT _ hc hlog hinfo _ _ _ =>
        hval_common A c d hT hc hlog hinfo
      standaloneRecursor := fun A c rc hT _ hc hlog hinfo _ _ env Reg hext hinvReg hComp
          hrefs hfreshA => by
        have hinv : UniformEnvInv.{u} t env := UniformEnvInv.ofReg hinvReg hComp
        have hfreshAll : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none := by
          intro x hx
          rcases hx with ⟨rfl, _⟩ | ⟨ms, _, _, hms, _, _⟩
          · exact hfreshA
          · exact (standalone_not_block (Or.inr (Or.inl ⟨rc, hinfo⟩)) ⟨ms, hms⟩).elim
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inl ⟨rc, hinfo⟩)) hlog
        have hcover : ∀ env', HandedRefs t envT E₀ A c env' → CoverAt t env' c :=
          coverAt_of_graph hG hS htwf hT hc hneed
        have hown : ConstAddrOf A c A := Or.inl ⟨rfl, Or.inr (Or.inl ⟨rc, hinfo⟩)⟩
        have hnsA : ¬ StoredAt t envT A := hns_of_fresh A c env hext hfreshAll A hown
        have hkeyA : Decl.KeyFree (keyOf t A) := keyFree_of_not_stored hS ht hnsA
        obtain ⟨hUp, _⟩ := hUpFn env hext hinv
        have hreg := hRegFn env Reg hext hinvReg hComp
        have hres : RecMajorFreshNotBasis.{u} t envT E₀ E lim A c rc :=
          recMajorFreshNotBasis_of_walk hW hStepCtx hT hc hinfo ht hW.runStore hst
            (hW.inertClause hT hc) hcover hnsA
        obtain ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hsto, hfamReg, harRes, hlps,
          hnaR, hrun, _⟩ :=
          recLate_uniform hW hT hc hlog hinfo ht hW.runStore hW.hashedStored hst
            (hW.inertClause hT hc) hcover hkeyA hres hext hinvReg.nodup hUp.scopedCoreFacts
            hinvReg.lvClauses hreg hrefs hfreshA
        exact ⟨cn, ci₀, nfam, cvR, mI, rP, rules, hname, hreads, hsto, hfamReg, harRes, hlps,
          hnaR, hrun⟩
      definitionBlock := fun A c ms hT _ hc hlog hmuts hdefs _ _ env hext hinv hrefs hfresh => by
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨ms, hmuts⟩)) hlog
        have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
        have hstored : Decl.UsedRefsStored t env c :=
          usedRefsStored_of_cover hcov (hW.inertClause hT hc)
        have hchk : ∀ k, k < ms.size → Claim.MemberCheckedLimAt calls b t A ms k lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk
        have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
          fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfresh x hx)
        obtain ⟨hUp, _⟩ := hUpFn env hext hinv
        exact defnBlock_declsRun_of_memberInstall_uniform ht hW.runStore hW.hashedStored hst
          hc hmuts hlog hdefs hchk hkeys hUp hstored hfresh
      nativeIndBlockTele := fun A c ind hT _ hc hlog hmuts htele hfa _ env hext hinv hrefs
          hfresh => by
        obtain ⟨hrec, hnat⟩ := hnative_of_fresh A c ind hT hc hlog hmuts hfa env hext hfresh
        have hchk : Claim.MemberCheckedLimAt calls b t A #[.indc ind] 0 lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by simp)
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨#[.indc ind], hmuts⟩)) hlog
        have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
        have hstored : Decl.UsedRefsStored t env c :=
          usedRefsStored_of_cover hcov (hW.inertClause hT hc)
        have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
          fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfresh x hx)
        obtain ⟨hUp, hHashKeyed⟩ := hUpFn env hext hinv
        obtain ⟨ty₀, bs, s, hty₀, hpb⟩ := htele
        have hfreshT : env.find? (Core.keyOf t (Core.iprjAddr A 0)) = none :=
          hfresh _ (Or.inr ⟨_, 0, .indc ind, hmuts, rfl, Or.inl rfl⟩)
        have hlen := formerTele_length_core ht hst hUp.scopedCoreFacts hrec hchk hnat hstored
          hfreshT hty₀ hpb
        have hfat : FormerAtTele t E₀ A c ind := fun ty₀' hty₀' => by
          cases Except.ok.inj (hty₀.symm.trans hty₀')
          exact ⟨bs, s, hlen ▸ Decl.stripPis_of_piBinders_sort ty₀ hpb⟩
        obtain ⟨ty₀r, csr, -, -, -, hall⟩ := blockReads_of_member_lim ht hbound hW.runStore hrec hchk
        obtain ⟨hblk, -, -⟩ := hall {}
        obtain ⟨p₀, hp₀, -⟩ := nativeParts_of_member_lim ht hbound hW.runStore hrec hchk hfat hblk hkeys
        obtain ⟨new, p₀', hp₀', hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
          nativeBlockNoRec_of_member_uniform ht hW.runStore hst hrec hchk hnat hfat hblk hp₀
            hUp.scopedCoreFacts hUp.etaStable hstored hP hHashKeyed hfresh hkeys hcanonCov
            hinv.auxSynced hinv.nodup
        exact ⟨_, new, ind.params.toNat, p₀.nIdx, p₀', hp₀', hna, hndNew, hfrNew, hrun,
          hreads, hnamed⟩
      nativeIndBlockAlias := fun A c ind hT _ hc hlog hmuts hnotTele hfa _ env hext hinv hrefs
          hfresh => by
        obtain ⟨hrec, hnat⟩ := hnative_of_fresh A c ind hT hc hlog hmuts hfa env hext hfresh
        have hchk : Claim.MemberCheckedLimAt calls b t A #[.indc ind] 0 lim := by
          obtain ⟨c', hc', hchk⟩ := hW.checked A hT
          rw [Option.some.inj (hc'.symm.trans hc)] at hchk
          exact memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by simp)
        have hneed := Claim.TopWalk.need hWalk hT hc (Or.inr (Or.inr ⟨#[.indc ind], hmuts⟩)) hlog
        have hcov := coverAt_of_graph hG hS htwf hT hc hneed env ⟨hext, hrefs, hfresh⟩
        have hstored : Decl.UsedRefsStored t env c :=
          usedRefsStored_of_cover hcov (hW.inertClause hT hc)
        have hkeys : ∀ x, ConstAddrOf A c x → Decl.KeyFree (keyOf t x) :=
          fun x hx => keyFree_of_not_stored hS ht (hns_of_fresh A c env hext hfresh x hx)
        obtain ⟨hUp, hHashKeyed⟩ := hUpFn env hext hinv
        have halias : FormerAtAlias t E₀ A c ind := fun ty₀ hty₀ bs s hpb =>
          hnotTele ⟨ty₀, bs, s, hty₀, hpb⟩
        have hliterals := alias_literal_keys_distinct (address := memberAddr A 0 (.indc ind))
          htwf hStepCtx.shape hext hinv.nodup
          (hfresh _ (Or.inr ⟨_, 0, .indc ind, hmuts, rfl, Or.inl rfl⟩))
        obtain ⟨blk, new, p₀, hp₀, hna, hndNew, hfrNew, hrun, hreads, hnamed⟩ :=
          aliasInstall_uniform ht hW.runStore hst hrec hchk hnat halias hliterals hinv.nodup
            hUp.scopedCoreFacts hUp.etaStable hstored hHashKeyed hfresh hkeys hcanonCov
            hinv.auxSynced
        exact ⟨blk, new, ind.params.toNat, ind.indices.toNat, p₀, hp₀, hna, hndNew, hfrNew,
          hrun, hreads, hnamed⟩
      otherBlock := fun A c ms hT hU hc hlog hmuts hnd hone hfa htw env hext _ _ hfresh => by
        exfalso
        obtain ⟨c', hc', hchk⟩ := hW.checked A hT
        rw [Option.some.inj (hc'.symm.trans hc)] at hchk
        rcases hW.otherBlock_cases hT hc hmuts hnd hone with ⟨hsize, hallInd⟩ | ⟨hpos, hallRec⟩
        · have hmod : ModeledRouteAt calls A :=
            (modeledRouteAt_of_multi ht hst hc hmuts hsize hallInd).1
          obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 := ⟨ms[0], Array.getElem?_eq_getElem (by omega)⟩
          obtain ⟨ind0, rfl⟩ := hallInd m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
          have hmem0 := hG.members A c ms hT hc hmuts 0 (.indc ind0) hm0
          have hchk0 : Claim.MemberCheckedLimAt calls b t A ms 0 lim :=
            memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 (by omega)
          obtain ⟨rb, hcall⟩ := modeledCallAt_of_memberInd_lim hOrd hbound hc hmuts hlog hm0 hmem0.1
            hchk0 hmod
          have hx0 : ConstAddrOf A c (memberAddr A 0 (.indc ind0)) :=
            Or.inr ⟨ms, 0, .indc ind0, hmuts, hm0, Or.inl rfl⟩
          have hns0 : ¬ StoredAt t envT (memberAddr A 0 (.indc ind0)) :=
            hns_of_fresh A c env hext hfresh _ hx0
          have hMod : IsModeledUnit calls b t envT E₀ lim Top A :=
            ⟨hT, ⟨c, ms, hc, hmuts, by omega, hallInd⟩, ⟨c, hc, hlog, _, hx0, hns0⟩, ⟨rb, hcall⟩⟩
          have hsome : fam A = some (Classical.choose hMod.2.2.2) := by
            dsimp only [fam, ordinaryFam]; exact dite_eq_left hMod
          exact nomatch hfa.symm.trans hsome
        · have hchk0 : Claim.MemberCheckedLimAt calls b t A ms 0 lim :=
            memberChecked_of_walked_block hW.runStore hc hmuts hchk 0 hpos
          obtain ⟨B, hIndB, hcf⟩ := recBlock_checkFamilyObs_of_member hW hbound hc hmuts hpos
            hallRec hchk0
          have hRecR : OrdinaryFamRecRecord E₀ A c ms :=
            ⟨hc, hmuts, hallRec, fun i m hm => (hG.members A c ms hT hc hmuts i m hm).1⟩
          have hTwP : Top A ∧ Unclaimed fam A ∧
              (∃ crb' rs', OrdinaryFamRecRecord E₀ A crb' rs' ∧ rs'.size ≠ 0) ∧
              (∃ B, IsTwinOf B A) :=
            ⟨hT, hU, ⟨c, ms, hRecR, by omega⟩, ⟨B, hTwinOf B A hIndB hcf⟩⟩
          have hsome : twin A = some (Classical.choose hTwP.2.2.2) := by
            dsimp only [twin, ordinaryTwin]; exact dite_eq_left hTwP
          exact nomatch htw.symm.trans hsome }

/-! ## Section 4: `Decl.UniformPrefixInv` preservation across every plain typing step -/

/-- Preserves `Decl.UniformPrefixInv` across a standalone value installation (definition,
theorem, or opaque) via `ValueUnitStep.valueInstall_uniform` and
`Decl.UniformPrefixInv.cons_value`. -/
theorem uniformPrefixInv_of_valueInstall {calls : List (Call F)} {bAddr A : _root_.Address}
    {t : RoleTable} {E₀ Ec : Ixon.Env} {lim : Option Nat}
    {c : Ixon.Constant} {d : Ixon.Definition} {env : Env .anon}
    (ht : t.check = .ok ()) (hS : LoadedReads.RunStore calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hc : recordOf E₀ A = some c) (hinfo : c.info = .defn d) (hlog : InLogic c)
    (hchk : Claim.CheckedLimAt calls bAddr t A lim)
    (hkeyA : Decl.KeyFree (keyOf t A))
    (hUp : Decl.UniformPrefixInv.{u} Ec t lim env)
    (hstored : Decl.UsedRefsStored t env c)
    (hfreshA : env.find? (keyOf t A) = none) :
    ∃ (cn ci₀ : ConstantInfo .anon) (decl : Declaration .anon),
      cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
      Decl.DeclNonAux decl ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩ ∧
      Decl.UniformPrefixInv.{u} Ec t lim ⟨cn :: env.consts⟩ := by
  obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrunAll, hreload⟩ :=
    valueInstall_uniform ht hS hst hc hinfo hlog hchk hkeyA
      hUp.scopedCoreFacts hstored hfreshA
  obtain ⟨decl, hna, hrun⟩ :=
    valueConst_declRunJ_to_blockRoute_pt hname hfreshA hval hreads hsto
      (hrunAll (IndRoutesJ rulesJ env))
  have hnt : ∀ T : KKey, cn.name ≠ Ix.Kernel.projTableName T := fun T => by
    rw [hname]
    exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t _)
  have hind : ∀ cv caps, cn ≠ .indInfo cv caps := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ h <;> cases h
  have hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ h <;> cases h
  have hrecC : ∀ cv mI rP rls, cn ≠ .recInfo cv mI rP rls := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ _ _ h <;> cases h
  have hprojC : ∀ tbl, cn ≠ .projInfo tbl := by
    rcases hval with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ h <;> cases h
  have hUp' : Decl.UniformPrefixInv.{u} Ec t lim ⟨cn :: env.consts⟩ :=
    hUp.cons_value (a₀ := A)
      (hname.trans (LoadedReads.keyOf_eq t _).symm)
      (by rw [hname]; exact hfreshA) hnt hind hctor hrecC hprojC hna hrun
      (hreload Ec (hst.held hc) hst.runBlob)
  exact ⟨cn, ci₀, decl, hname, hreads, hsto, hna, hrun, hUp'⟩

/-- Preserves `Decl.UniformPrefixInv` across a standalone late recursor installation
(`DeclNativeRecLateRunJ`) via `uniformEnvInv_of_recLate`, `UniformCoreCompanions.of_nativeRecLate`,
and `Decl.storedLoads_cons_value`. -/
theorem uniformPrefixInv_of_recLate {Ec : Ixon.Env} {t : RoleTable} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop} {A P : _root_.Address}
    {ip : Ixon.InductiveProj} {cm : Ixon.Constant}
    {nfam : NativeFam .anon} {cvR : ConstantVal .anon} {mI rP : Nat}
    {rules : List (RecRule .anon)} {cn : ConstantInfo .anon}
    (hUp : Decl.UniformPrefixInv.{u} Ec t lim env)
    (hinvReg : UniformEnvInvReg.{u} t Reg env)
    (hComp : NativeCapsRegComplete env Reg)
    (hfamReg : Reg nfam) (harRes : ArRes env nfam.cvTa.type)
    (hlps : nfam.cvS.levelParams = nfam.p.cvT.levelParams)
    (hnaR : Decl.NonAuxKey cvR.name)
    (hm : MatchedAt t Ec env P ip nfam)
    (hcm : Ix.Cert.recordAt Ec P = some cm) (hcmi : cm.info = .iPrj ip)
    (hname : cn.name = keyOf t A)
    (hrun : DeclNativeRecLateRunJ rulesJ env nfam cvR mI rP rules ⟨cn :: env.consts⟩)
    (hreload : Decl.ReloadsAs Ec t ⟨cn :: env.consts⟩ cn) :
    Decl.UniformPrefixInv.{u} Ec t lim ⟨cn :: env.consts⟩ := by
  have htwf : t.wf = true := hUp.envInv.tableWf
  obtain ⟨hfreshCn, hntCn, hcnR, cvA, mIA, rPA, rulesA, hcnEq⟩ := late_head hrun
  have hfreshA : env.find? (keyOf t A) = none := hname ▸ hfreshCn
  have hinv' : UniformEnvInv.{u} t ⟨cn :: env.consts⟩ :=
    UniformEnvInv.ofReg
      (uniformEnvInvReg_of_nativeRecLate hinvReg hfamReg harRes hlps hnaR hrun)
      (hComp.of_nativeRecLate hrun)
  have hunres' : (⟨cn :: env.consts⟩ : Env .anon).find? Core.unresolvedKey = none := by
    have hne : cn.name ≠ Core.unresolvedKey := by
      rw [hname.trans (LoadedReads.keyOf_eq t A).symm]
      exact Core.Resolved.ne
    rw [Env.find?_cons, ite_eq_right hne]
    exact hUp.unresolved
  -- Companion preservation for the single newly installed recursor
  have hcomp' : Decl.UniformCoreCompanions ⟨Ec, ⟨cn :: env.consts⟩, t, lim⟩ := by
    obtain ⟨hat, hTP, _, _, _, -, -, -, -, -, -, hnames⟩ := hm
    have hrun0 := hrun
    obtain ⟨elim, large, pR, cvRa, rhss, hpR, -, -, -, -, hstN, -, -, hRec, henv⟩ := hrun0
    obtain ⟨hfT, -, hlenA, hk⟩ := hstN.atRec hpR
    injection henv with h1
    injection h1 with hcnRa _
    have hcnEq' : cn = .recInfo cvRa pR.majorIdx pR.rulePrefix
        (Ix.Kernel.sumRules env.find? cvRa.name pR.nP pR.majorIdx pR.rulePrefix
          cvRa.type nfam.ctorsA rhss) := hcnRa
    obtain ⟨bs, B, m, hmaj⟩ := hRec.majorOf ⟨nfam.cvS, _, hfT⟩ hk hlenA
    have hdom : Core.piDomAt pR.majorIdx cvRa.type = some (Ix.Kernel.structFamI pR.cvT.name
        pR.cvT.levelParams pR.nP pR.nIdx (pR.ctors.length + 1) 0) :=
      (Decl.piDomAt_eq_some_iff _ _ _).mpr ⟨bs, B, m, hmaj⟩
    have hT : pR.cvT.name = Core.keyOf t P := by
      rw [hpR]
      exact hTP.trans (LoadedReads.keyOf_eq t P).symm
    have hhead : ∀ (T : KKey) (us : List KLevel),
        (Core.piDomAt pR.majorIdx cvRa.type).map (·.getAppFn) = some (.const T us) →
        T = pR.cvT.name := by
      intro T us h
      rw [hdom] at h
      have h2 : (Ix.Kernel.structFamI pR.cvT.name pR.cvT.levelParams pR.nP pR.nIdx
          (pR.ctors.length + 1) 0).getAppFn = .const T us := Option.some.inj h
      rw [Ix.Kernel.Semantics.structFamI_getAppFn] at h2
      injection h2 with hT' _
      exact hT'.symm
    have hparent : ∀ (p : _root_.Address) (us : List KLevel),
        (Core.piDomAt pR.majorIdx cvRa.type).map (·.getAppFn) =
          some (.const (Core.keyOf t p) us) → p = P :=
      fun p us h => Core.keyOf_inj htwf ((hhead _ us h).trans hT)
    refine hUp.companions.of_nativeRecLate hrun ?_ ?_
    · intro k cv' mI' rP' rls' p us hf hnone _ hdom'
      rw [hcnEq', Env.find?_cons] at hf
      split at hf
      · injection hf with hf'
        injection hf' with e1 e2 _ _
        subst e1 e2
        rw [hparent p us hdom']
        exact ⟨cm, hcm⟩
      · rw [hnone] at hf; cases hf
    · intro k cv' mI' rP' rls' hf hnone
      rw [hcnEq', Env.find?_cons] at hf
      split at hf
      · injection hf with hf'
        injection hf' with e1 e2 e3 e4
        subst e1 e2 e3 e4
        refine ⟨List.Nodup.sublist sumRules_ctors_sublist hat.nodup, ?_⟩
        intro p cm' ip' us hdom' hcm' hcmi' j rl hrl
        have hpP : p = P := hparent p us hdom'
        rw [hpP, hcm] at hcm'
        have hcc : cm' = cm := (Option.some.inj hcm').symm
        rw [hcc, hcmi] at hcmi'
        have hii : ip' = ip := (Ixon.ConstantInfo.iPrj.inj hcmi').symm
        subst hii
        obtain ⟨cA, hcA, hrc⟩ := sumRules_ctor_getElem? hrl
        rw [hrc, hnames j cA hcA]
        exact (LoadedReads.keyOf_eq t _).symm
      · rw [hnone] at hf; cases hf
  have hind : ∀ cv caps, cn ≠ .indInfo cv caps := by rw [hcnEq]; intro _ _ h; cases h
  have hctor : ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := by rw [hcnEq]; intro _ _ _ h; cases h
  have hproj : ∀ tbl, cn ≠ .projInfo tbl := by rw [hcnEq]; intro _ h; cases h
  have hloads' := Decl.storedLoads_cons_value (c := ⟨Ec, env, t, lim⟩) hUp.loads
    (hname.trans (LoadedReads.keyOf_eq t A).symm) hfreshCn hntCn hind hctor hproj hUp.etaStable
    hreload
  exact ⟨hinv', hunres', hcomp', hloads'⟩

/-- Preserves `Decl.UniformPrefixInv` across a Route-1 (`DeclNativeBlockNoRecRunJ`) native
inductive block installation given its `BlockInstall`, `BlockTable`, and `BlockEta` load
witnesses. -/
theorem uniformPrefixInv_of_nativeBlockNoRec_loads {Ec : Ixon.Env} {t : RoleTable}
    {lim : Option Nat} {env : Env .anon} {B : _root_.Address} {cb : Ixon.Constant}
    {ind : Ixon.Inductive} {caps : IndCaps .anon} {blk new : List (ConstantInfo .anon)}
    {nP nIdx : Nat} {p₀ : NativeParts .anon}
    (hUp : Decl.UniformPrefixInv.{u} Ec t lim env)
    (hdp : nativePartsAt? nP nIdx blk = some p₀)
    (hnames : ∀ ci ∈ blk, Decl.NonAuxKey ci.name)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩)
    (hI : BlockInstall ⟨Ec, env, t, lim⟩ new B cb ind caps)
    (hT : BlockTable ⟨Ec, env, t, lim⟩ new B ind)
    (hE : BlockEta ⟨Ec, env, t, lim⟩ new)
    (htblName : ∀ tbl, ConstantInfo.projInfo tbl ∈ new →
      tbl.structName = Core.keyOf t (Core.iprjAddr B 0)) :
    Decl.UniformPrefixInv.{u} Ec t lim ⟨new ++ env.consts⟩ := by
  have hnres : ∀ cn ∈ new, cn.name ≠ Core.unresolvedKey := by
    intro cn hcn
    rcases hI.newName cn hcn with h | ⟨_, -, h⟩ | ⟨tbl, rfl⟩
    · rw [h]; exact Core.Resolved.ne
    · rw [h]; exact Core.Resolved.ne
    · show Ix.Kernel.projTableName tbl.structName ≠ Core.unresolvedKey
      rw [htblName tbl hcn]
      exact projTableName_keyOf_ne_unresolvedKey t _
  have hunres' : (⟨new ++ env.consts⟩ : Env .anon).find? Core.unresolvedKey = none := by
    cases hf : (⟨new ++ env.consts⟩ : Env .anon).find? Core.unresolvedKey with
    | none => rfl
    | some ci =>
      exfalso
      rcases find?_append_cases (env := env) new hf with hm | hold
      · exact hnres ci hm (Env.find?_name hf)
      · rw [hUp.unresolved] at hold; cases hold
  exact
    { envInv := uniformEnvInv_of_nativeBlockNoRec hUp.envInv hdp hnames hrun
      unresolved := hunres'
      companions := hUp.companions.of_nativeBlockNoRec hrun
      loads := Typing.storedLoads_append (c := ⟨Ec, env, t, lim⟩) hUp.loads
        (declNativeBlockNoRecRunJ_envExt hrun) hnres hUp.etaStable (hI.newLoads hT hE) }

/-- Preserves `Decl.UniformPrefixInv` across a Route-2 (`DeclNativeNoRecRunJ`) alias-former
native inductive block installation given its `BlockInstall`, `BlockTable`, and `BlockEta` load
witnesses. -/
theorem uniformPrefixInv_of_nativeNoRecAlias_loads {Ec : Ixon.Env} {t : RoleTable}
    {lim : Option Nat} {env : Env .anon} {B : _root_.Address} {cb : Ixon.Constant}
    {ind : Ixon.Inductive} {caps : IndCaps .anon} {blk new : List (ConstantInfo .anon)}
    {nP nIdx : Nat} {p₀ : NativeParts .anon}
    (hUp : Decl.UniformPrefixInv.{u} Ec t lim env)
    (hdp : nativePartsAt? nP nIdx blk = some p₀)
    (hnames : ∀ ci ∈ blk, Decl.NonAuxKey ci.name)
    (hrun : DeclNativeNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩)
    (hns : ∀ cv caps', (⟨new ++ env.consts⟩ : Env .anon).find? p₀.cvT.name =
      some (.indInfo cv caps') → ¬ cv.HasInstSort)
    (hI : BlockInstall ⟨Ec, env, t, lim⟩ new B cb ind caps)
    (hT : BlockTable ⟨Ec, env, t, lim⟩ new B ind)
    (hE : BlockEta ⟨Ec, env, t, lim⟩ new)
    (hnoTbl : ∀ tbl, ConstantInfo.projInfo tbl ∉ new) :
    Decl.UniformPrefixInv.{u} Ec t lim ⟨new ++ env.consts⟩ := by
  have hnres : ∀ cn ∈ new, cn.name ≠ Core.unresolvedKey := by
    intro cn hcn
    rcases hI.newName cn hcn with h | ⟨_, -, h⟩ | ⟨tbl, rfl⟩
    · rw [h]; exact Core.Resolved.ne
    · rw [h]; exact Core.Resolved.ne
    · exact absurd hcn (hnoTbl tbl)
  have hunres' : (⟨new ++ env.consts⟩ : Env .anon).find? Core.unresolvedKey = none := by
    cases hf : (⟨new ++ env.consts⟩ : Env .anon).find? Core.unresolvedKey with
    | none => rfl
    | some ci =>
      exfalso
      rcases find?_append_cases (env := env) new hf with hm | hold
      · exact hnres ci hm (Env.find?_name hf)
      · rw [hUp.unresolved] at hold; cases hold
  exact
    { envInv := uniformEnvInv_of_nativeNoRecAlias hUp.envInv hdp hnames hrun hns
      unresolved := hunres'
      companions := hUp.companions.of_nativeNoRec hrun
      loads := Typing.storedLoads_append (c := ⟨Ec, env, t, lim⟩) hUp.loads
        (declNativeNoRecRunJ_envExt hrun) hnres hUp.etaStable (hI.newLoads hT hE) }

/-- Concrete `Decl.UniformPrefixInv` preservation for an indexed (`AliasInstallOut`) alias-former
native inductive block (Route 2) using `blockTable_of_indexed_core` and `blockEta_of_indexed`. -/
theorem uniformPrefixInv_of_aliasInstallOut {E₀ Ec : Ixon.Env} {t : RoleTable} {lim : Option Nat}
    {env : Env .anon} {B : _root_.Address} {cb : Ixon.Constant} {ind : Ixon.Inductive}
    {blk new : List (ConstantInfo .anon)} {p₀ : NativeParts .anon}
    {fam : NativeFam .anon} {caps : IndCaps .anon}
    (hUp : Decl.UniformPrefixInv.{u} Ec t lim env)
    (hHolds : HoldsBlock E₀ Ec B cb ind)
    (hO : AliasInstallOut t E₀ env B cb ind blk p₀ new fam caps)
    (hns : ∀ cv caps', (⟨new ++ env.consts⟩ : Env .anon).find? p₀.cvT.name =
      some (.indInfo cv caps') → ¬ cv.HasInstSort) :
    Decl.UniformPrefixInv.{u} Ec t lim ⟨new ++ env.consts⟩ := by
  have hI : BlockInstall ⟨Ec, env, t, lim⟩ new B cb ind caps := hO.install Ec lim hHolds
  have hE : BlockEta ⟨Ec, env, t, lim⟩ new := blockEta_of_indexed hI hO.indexed
  have hnoTbl : ∀ tbl : Ix.Kernel.ProjTable .anon, ConstantInfo.projInfo tbl ∉ new := by
    intro tbl hmem
    obtain ⟨x, -, hnm, -⟩ := hO.named _ hmem
    exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t x) hnm.symm
  have hfreshT : env.find? (Core.keyOf t (Core.iprjAddr B 0)) = none := by
    obtain ⟨ci, hci, -, hnm, -⟩ := hO.reads (Core.iprjAddr B 0)
      (Or.inr ⟨_, 0, .indc ind, hI.muts, rfl, Or.inl rfl⟩)
    have h := hO.fresh ci hci
    rw [hnm] at h
    exact h
  have hbaseT : (Core.keyOf t (Core.iprjAddr B 0)).base = Core.keyOf t (Core.iprjAddr B 0) :=
    Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
  have hfreshTbl : env.find? (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B 0))) = none :=
    hUp.envInv.auxSynced.fresh_of_base_none
      (by show env.find? (Core.keyOf t (Core.iprjAddr B 0)).base = none; rw [hbaseT]; exact hfreshT)
  have hT : BlockTable ⟨Ec, env, t, lim⟩ new B ind :=
    blockTable_of_indexed_core hI hUp.unresolved (fun hb hf => hUp.ctor_ind_stored hb hf)
      hO.facts hO.indexed hO.lenA hO.ctorNames hnoTbl hfreshT hfreshTbl
  have hdp : nativePartsAt? ind.params.toNat ind.indices.toNat blk = some p₀ := hO.facts.1
  have hnaBlk : ∀ ci ∈ blk, Decl.NonAuxKey ci.name := fun ci hci =>
    (hO.nonAux.1 ci (by simpa [IxVM.Consistency.installs, hO.pin] using hci)).1
  have hrun : DeclNativeNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ := by
    obtain ⟨-, hnd', isRec, cvS', cvTa', caps', p₁', p', ctorsA', sortss', kinds', tfvs', trest',
      isorts', -, hInd, hp', hCtors, hK, hcaps, hop, his, hnf, hfr', hTbl⟩ := hO.facts
    exact ⟨hnd', isRec, _, cvTa', p₁', p', ctorsA', sortss', kinds', tfvs', trest', isorts',
      hInd, hp', hCtors, hK, hcaps, hop, his, hnf, hTbl, hfr'⟩
  exact uniformPrefixInv_of_nativeNoRecAlias_loads hUp hdp hnaBlk hrun hns hI hT hE hnoTbl

#guard_kernel_axioms IxVM_A.Ordinary.valueConst_declRunJ_to_blockRoute_pt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryPlainUnitStep_walked_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryPlainKindSteps_typing_walked [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.modeledCallAt_of_memberInd_lim [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recBlock_checkFamilyObs_of_member [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryPlainKindSteps_of_ordinaryFamTwin [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_valueInstall [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.defnBlock_uniformPrefix_of_memberInstall [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_recLate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_nativeBlockNoRec_loads [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_nativeNoRecAlias_loads [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_aliasInstallOut [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
