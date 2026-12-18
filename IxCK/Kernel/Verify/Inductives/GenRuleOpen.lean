module

public import IxCK.Kernel.Verify.Inductives.ClassGenAnnot
public import IxCK.Kernel.Inductives.GenRec
public import IxCK.Kernel.Rules.Inversion
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Verify.InferProjSlots
public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.ClassGenScope
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Inductives.NestCallSyn
import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.BetaGate
import IxCK.Kernel.Verify.Extend.Inversions

public section

/-!
# A generated rule, typed opened

`classRuleOk` (`Inductives/GenRec.lean`) does not infer a generated rule
closed: it opens the rule's leading λs at variables (`openLamsAtFvars`),
every λ at the stage (the recursor's prefix, then the constructor's
fields), infers the opened body at that depth, and validates the
innermost opened λ's datum (`classRuleDatumOk`).  The prefix domains are
the generated recursor type's first Π-domains (both close the
generator's `ClassGen.pre`), and the fields' are the first Π-domains of
the constructor's minor premise, itself a prefix domain: that type's
inference is a derivation of every one of them.  This file puts the
pieces back together:

* **the shared prefix** (`LamPiDoms`): a λ-telescope and a ∀-telescope
  with the same first `n` domains keep them through `abstract1`,
  `instantiate1` and re-typing, and `closeLams`/`closeTelescope` over the
  same prefix have them (`LamPiDoms.close_append`);
* **re-typing** (`Expr.retype1`): closing a variable and opening it again
  at its index re-types it, and opening a closed telescope re-types its
  remaining pieces (`closeLams_open_step`, `closeTelescope_open_step`);
* **the opened domains, derived** (`LamDomsOk`): the prefix's from the
  ∀-telescope's derivation (`LamDomsOk.of_pi`), the fields' from the minor
  premise's derivation at its slot, lifted to the fields' depth
  (`lamDomsOk_pre`, `lamDomsOk_post`);
* **the prefix data** (`LamsPw`), read off `stripLams`;
* **the closed derivation** (`infer_openLams`, at any number of opened
  λs whose domains are derived): the domains' derivations, the opened
  body's and the datum give a derivation of the closed rule
  (`Rules.Infer.lam` at each opened λ, `Rules.Infer.lamPW` at an innermost
  one whose body is no λ and whose type reads the datum);
* **no projection at an empty slot** from a derivation
  (`Rules.Infer.noProjAt`, the twin of `inferTypeCore_noProjAt`);
* the rule-less recursors' environment extends the constructors'
  (`envExt_consBlockRecsBare`), so the type's derivation moves up to it;
* **at a rule's run** (`ClassRuleRun.infer_closed`,
  `ClassRuleRun.infer_closed_of_doms`), at any operations whose accepted
  inferences are derivations.
-/

namespace Ix.Kernel

variable {md : Mode}

open Expr

/-! ## The shared prefix -/

/-- The first `n` binders of a λ-telescope and a ∀-telescope have the same
domains (the binder data may differ). -/
@[expose] def LamPiDoms : Nat → (Expr md) → (Expr md) → Prop
  | 0, _, _ => True
  | n + 1, .lam A b _, .forallE A' b' _ => A = A' ∧ LamPiDoms n b b'
  | _ + 1, _, _ => False

theorem LamPiDoms.abstract1 {d : Nat} :
    ∀ (n : Nat) {e₁ e₂ : (Expr md)} (k : Nat), LamPiDoms n e₁ e₂ →
      LamPiDoms n (e₁.abstract1 d k) (e₂.abstract1 d k)
  | 0, _, _, _, _ => trivial
  | n + 1, .lam A b m, .forallE A' b' m', k, h => by
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, LamPiDoms.abstract1 n (k + 1) h⟩

theorem LamPiDoms.instantiate1 {v : (Expr md)} :
    ∀ (n : Nat) {e₁ e₂ : (Expr md)} (k : Nat), LamPiDoms n e₁ e₂ →
      LamPiDoms n (e₁.instantiate1 v k) (e₂.instantiate1 v k)
  | 0, _, _, _, _ => trivial
  | n + 1, .lam A b m, .forallE A' b' m', k, h => by
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, LamPiDoms.instantiate1 n (k + 1) h⟩

/-- A λ-telescope and a ∀-telescope over the same prefix have the same
first domains. -/
theorem LamPiDoms.close_append :
    ∀ (P : List ((Expr md) × BinderMeta)) (X₁ X₂ : List ((Expr md) × BinderMeta)) (i : Nat)
      (B₁ B₂ : (Expr md)),
      LamPiDoms P.length (closeLams (P ++ X₁) i B₁) (closeTelescope (P ++ X₂) i B₂)
  | [], _, _, _, _, _ => trivial
  | (dom, bm) :: P, X₁, X₂, i, B₁, B₂ => by
    simp only [List.cons_append, closeLams, closeTelescope, List.length_cons]
    exact ⟨rfl, LamPiDoms.abstract1 _ 0 (LamPiDoms.close_append P X₁ X₂ (i + 1) B₁ B₂)⟩

/-! ## Re-typing a variable -/

/-- Variable `j`'s occurrences re-annotated with `A`, the stored annotations
of the other variables untouched (as `abstract1` leaves them): closing a
variable and opening it again at the same index re-types it
(`Expr.abstract1_instantiate1_fvar`). -/
@[expose] def Expr.retype1 : Expr md → Nat → Expr md → Expr md
  | .fvar i ty, j, A => if i = j then .fvar j A else .fvar i ty
  | .app f a, j, A => .app (f.retype1 j A) (a.retype1 j A)
  | .lam ty b m, j, A => .lam (ty.retype1 j A) (b.retype1 j A) m
  | .forallE ty b m, j, A => .forallE (ty.retype1 j A) (b.retype1 j A) m
  | .letE ty v b m, j, A => .letE (ty.retype1 j A) (v.retype1 j A) (b.retype1 j A) m
  | .proj s i e, j, A => .proj s i (e.retype1 j A)
  | .bvar i, _, _ => .bvar i
  | .sort u, _, _ => .sort u
  | .const n us, _, _ => .const n us
  | .lit l, _, _ => .lit l

/-- **Closing and opening a variable re-types it**, on a term with no loose
bound variable at or above the cut. -/
theorem Expr.abstract1_instantiate1_fvar {j : Nat} {A : Expr md} :
    ∀ (e : Expr md) (k : Nat), e.looseBVarsBounded k = true →
      (e.abstract1 j k).instantiate1 (.fvar j A) k = e.retype1 j A
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.retype1]
    rw [if_neg (by omega), if_neg (by omega)]
  | .fvar i ty, k, _ => by
    by_cases hij : i = j
    · subst hij; simp [Expr.abstract1, Expr.retype1]
    · simp [Expr.abstract1, Expr.retype1, hij]
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.retype1,
      Expr.abstract1_instantiate1_fvar f k h.1, Expr.abstract1_instantiate1_fvar a k h.2]
  | .lam ty b m, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.retype1,
      Expr.abstract1_instantiate1_fvar ty k h.1, Expr.abstract1_instantiate1_fvar b (k + 1) h.2]
  | .forallE ty b m, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.retype1,
      Expr.abstract1_instantiate1_fvar ty k h.1, Expr.abstract1_instantiate1_fvar b (k + 1) h.2]
  | .letE ty v b m, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.retype1,
      Expr.abstract1_instantiate1_fvar ty k h.1.1, Expr.abstract1_instantiate1_fvar v k h.1.2,
      Expr.abstract1_instantiate1_fvar b (k + 1) h.2]
  | .proj s i e, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.retype1,
      Expr.abstract1_instantiate1_fvar e k h]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl

/-- Re-typing one variable commutes with closing another. -/
theorem Expr.retype1_abstract1 {i j : Nat} {A : Expr md} (hij : j ≠ i) :
    ∀ (e : Expr md) (k : Nat), (e.abstract1 i k).retype1 j A = (e.retype1 j A).abstract1 i k
  | .fvar x ty, k => by
    by_cases hxi : x = i
    · subst hxi; simp [Expr.abstract1, Expr.retype1, Ne.symm hij]
    · by_cases hxj : x = j
      · subst hxj; simp [Expr.abstract1, Expr.retype1, hxi]
      · simp [Expr.abstract1, Expr.retype1, hxi, hxj]
  | .app f a, k => by
    simp only [Expr.abstract1, Expr.retype1, Expr.retype1_abstract1 hij f k,
      Expr.retype1_abstract1 hij a k]
  | .lam ty b m, k => by
    simp only [Expr.abstract1, Expr.retype1, Expr.retype1_abstract1 hij ty k,
      Expr.retype1_abstract1 hij b (k + 1)]
  | .forallE ty b m, k => by
    simp only [Expr.abstract1, Expr.retype1, Expr.retype1_abstract1 hij ty k,
      Expr.retype1_abstract1 hij b (k + 1)]
  | .letE ty v b m, k => by
    simp only [Expr.abstract1, Expr.retype1, Expr.retype1_abstract1 hij ty k,
      Expr.retype1_abstract1 hij v k, Expr.retype1_abstract1 hij b (k + 1)]
  | .proj s x e, k => by
    simp only [Expr.abstract1, Expr.retype1, Expr.retype1_abstract1 hij e k]
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl

/-- Re-typing keeps a bound on the loose bound variables. -/
theorem Expr.retype1_looseBVarsBounded {j : Nat} {A : Expr md} :
    ∀ (e : Expr md) (k : Nat), e.looseBVarsBounded k = true →
      (e.retype1 j A).looseBVarsBounded k = true
  | .fvar x ty, k, _ => by
    simp only [Expr.retype1]; split <;> rfl
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.retype1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨Expr.retype1_looseBVarsBounded f k h.1, Expr.retype1_looseBVarsBounded a k h.2⟩
  | .lam ty b m, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.retype1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨Expr.retype1_looseBVarsBounded ty k h.1, Expr.retype1_looseBVarsBounded b (k + 1) h.2⟩
  | .forallE ty b m, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.retype1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨Expr.retype1_looseBVarsBounded ty k h.1, Expr.retype1_looseBVarsBounded b (k + 1) h.2⟩
  | .letE ty v b m, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.retype1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨Expr.retype1_looseBVarsBounded ty k h.1.1, Expr.retype1_looseBVarsBounded v k h.1.2⟩,
      Expr.retype1_looseBVarsBounded b (k + 1) h.2⟩
  | .proj s x e, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.retype1, Expr.looseBVarsBounded]
    exact Expr.retype1_looseBVarsBounded e k h
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h

/-- Re-typing a variable at or above a term's scope leaves it. -/
theorem Expr.retype1_of_wscoped {j : Nat} {A : Expr md} :
    ∀ (e : Expr md) {d : Nat}, WScoped d e → d ≤ j → e.retype1 j A = e
  | .fvar x ty, d, h, hd => by
    simp only [WScoped] at h
    simp [Expr.retype1, show x ≠ j by omega]
  | .app f a, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, Expr.retype1_of_wscoped f h.1 hd, Expr.retype1_of_wscoped a h.2 hd]
  | .lam ty b m, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, Expr.retype1_of_wscoped ty h.1 hd, Expr.retype1_of_wscoped b h.2 hd]
  | .forallE ty b m, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, Expr.retype1_of_wscoped ty h.1 hd, Expr.retype1_of_wscoped b h.2 hd]
  | .letE ty v b m, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, Expr.retype1_of_wscoped ty h.1 hd, Expr.retype1_of_wscoped v h.2.1 hd,
      Expr.retype1_of_wscoped b h.2.2 hd]
  | .proj s x e, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, Expr.retype1_of_wscoped e h hd]
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl

/-- Re-typing a variable below a term's scope at a type scoped below it
keeps the scope. -/
theorem Expr.retype1_wscoped {j : Nat} {A : Expr md} (hA : WScoped j A) :
    ∀ (e : Expr md) {d : Nat}, WScoped d e → j < d → WScoped d (e.retype1 j A)
  | .fvar x ty, d, h, hd => by
    simp only [Expr.retype1]
    split
    · simp only [WScoped]; exact ⟨hd, hA⟩
    · exact h
  | .app f a, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, WScoped]
    exact ⟨Expr.retype1_wscoped hA f h.1 hd, Expr.retype1_wscoped hA a h.2 hd⟩
  | .lam ty b m, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, WScoped]
    exact ⟨Expr.retype1_wscoped hA ty h.1 hd, Expr.retype1_wscoped hA b h.2 hd⟩
  | .forallE ty b m, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, WScoped]
    exact ⟨Expr.retype1_wscoped hA ty h.1 hd, Expr.retype1_wscoped hA b h.2 hd⟩
  | .letE ty v b m, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, WScoped]
    exact ⟨Expr.retype1_wscoped hA ty h.1 hd, Expr.retype1_wscoped hA v h.2.1 hd,
      Expr.retype1_wscoped hA b h.2.2 hd⟩
  | .proj s x e, d, h, hd => by
    simp only [WScoped] at h
    simp only [Expr.retype1, WScoped]
    exact Expr.retype1_wscoped hA e h hd
  | .bvar _, _, h, _ | .sort _, _, h, _ | .const _ _, _, h, _ | .lit _, _, h, _ => h

/-- A binder list re-typed at `j`. -/
@[expose] def retypeBinders (j : Nat) (A : Expr md) (bs : List ((Expr md) × BinderMeta)) :
    List ((Expr md) × BinderMeta) :=
  bs.map fun b => (b.1.retype1 j A, b.2)

/-- Re-typing a variable below a λ-telescope's closing depth re-types its
pieces. -/
theorem closeLams_retype1 {j : Nat} {A : Expr md} :
    ∀ (bs : List ((Expr md) × BinderMeta)) (i : Nat) (B : Expr md), j < i →
      (closeLams bs i B).retype1 j A = closeLams (retypeBinders j A bs) i (B.retype1 j A)
  | [], _, _, _ => rfl
  | (dom, bm) :: bs, i, B, hj => by
    simp only [closeLams, retypeBinders, List.map_cons, Expr.retype1]
    rw [Expr.retype1_abstract1 (by omega), closeLams_retype1 bs (i + 1) B (by omega)]
    rfl

/-- Re-typing a variable below a ∀-telescope's closing depth re-types its
pieces. -/
theorem closeTelescope_retype1 {j : Nat} {A : Expr md} :
    ∀ (bs : List ((Expr md) × BinderMeta)) (i : Nat) (B : Expr md), j < i →
      (closeTelescope bs i B).retype1 j A = closeTelescope (retypeBinders j A bs) i (B.retype1 j A)
  | [], _, _, _ => rfl
  | (dom, bm) :: bs, i, B, hj => by
    simp only [closeTelescope, retypeBinders, List.map_cons, Expr.retype1]
    rw [Expr.retype1_abstract1 (by omega), closeTelescope_retype1 bs (i + 1) B (by omega)]
    rfl

/-- A closed λ-telescope has no loose bound variable, when its domains and
body have none. -/
theorem closeLams_looseBVarsBounded :
    ∀ (bs : List ((Expr md) × BinderMeta)) (i : Nat) (B : Expr md),
      (∀ b ∈ bs, b.1.looseBVarsBounded 0 = true) → B.looseBVarsBounded 0 = true →
      (closeLams bs i B).looseBVarsBounded 0 = true
  | [], _, _, _, hB => hB
  | (dom, bm) :: bs, i, B, hb, hB => by
    simp only [closeLams, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hb _ List.mem_cons_self, looseBVarsBounded_abstract1 _ 0
      (closeLams_looseBVarsBounded bs (i + 1) B (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hB)⟩

theorem retypeBinders_bounded {j : Nat} {A : Expr md} {bs : List ((Expr md) × BinderMeta)}
    (h : ∀ b ∈ bs, b.1.looseBVarsBounded 0 = true) :
    ∀ b ∈ retypeBinders j A bs, b.1.looseBVarsBounded 0 = true := by
  intro b hb
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  exact Expr.retype1_looseBVarsBounded _ 0 (h b' hb')

theorem LamPiDoms.retype1 {j : Nat} {A : Expr md} :
    ∀ (n : Nat) {e₁ e₂ : (Expr md)}, LamPiDoms n e₁ e₂ →
      LamPiDoms n (e₁.retype1 j A) (e₂.retype1 j A)
  | 0, _, _, _ => trivial
  | n + 1, .lam A₁ b m, .forallE A' b' m', h => by
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, LamPiDoms.retype1 n h⟩

/-! ## The prefix data -/

/-- Each of the first `n` λs carries the datum `pw`. -/
@[expose] def LamsPw (pw : PropWhen) : Nat → (Expr md) → Prop
  | 0, _ => True
  | n + 1, .lam _ b m => m.pw = pw ∧ LamsPw pw n b
  | _ + 1, _ => False

theorem LamsPw.instantiate1 {v : (Expr md)} {pw : PropWhen} :
    ∀ (n : Nat) {e : (Expr md)} (k : Nat), LamsPw pw n e → LamsPw pw n (e.instantiate1 v k)
  | 0, _, _, _ => trivial
  | n + 1, .lam _ _ _, k, h => ⟨h.1, LamsPw.instantiate1 n (k + 1) h.2⟩

/-- The λs `stripLams` strips carry the data it returns. -/
theorem LamsPw.of_stripLams {pw : PropWhen} :
    ∀ (n k : Nat) {e : (Expr md)} {rbs : List ((Expr md) × BinderMeta)} {body : (Expr md)},
      e.stripLams n = some (rbs, body) → (∀ b ∈ rbs, b.2.pw = pw) → k ≤ n → LamsPw pw k e
  | _, 0, _, _, _, _, _, _ => trivial
  | 0, _ + 1, _, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, k + 1, e, rbs, body, h, hpw, hk => by
    cases e with
    | lam A b m =>
      simp only [Expr.stripLams] at h
      cases hs : b.stripLams n with
      | none => rw [hs] at h; exact nomatch h
      | some o =>
        rw [hs] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hpw _ List.mem_cons_self,
          LamsPw.of_stripLams n k (e := b) (rbs := o.1) (body := o.2) hs
            (fun x hx => hpw x (List.mem_cons_of_mem _ hx)) (by omega)⟩
    | _ => simp [Expr.stripLams] at h

/-- Instantiating at a variable keeps a term's λ datum. -/
theorem lamPw_instantiate1_fvar {i : Nat} {A : (Expr md)} :
    ∀ (e : (Expr md)) (k : Nat), (e.instantiate1 (.fvar i A) k).lamPw = e.lamPw
  | .bvar j, k => by
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

/-! ## The closed derivation -/

open Rules in
/-- **The innermost opened λ's datum**, as `classRuleDatumOk` validates it:
no λ opened, or the opened body `rest` is a λ carrying `pw`, or the body's
type `ty` reads `pw` syntactically (`typeSortPW`, the core's λ case), or the
sort of `ty` (at depth `D`) has `pw`'s zero-ness. -/
@[expose] def RuleDatum (env : Env md) (pw : PropWhen) (D k : Nat) (rest ty : (Expr md)) : Prop :=
  k = 0 ∨ rest.lamPw = some pw ∨
    (rest.lamPw = none ∧ (typeSortPW env.find? ty = some pw ∨
      ∃ tt v, Infer env .io D ty tt ∧ Red env D tt (.sort v) ∧ Level.zeronessOf v = pw))

/-- A type-former head's datum read with no constants is read the same with
any. -/
theorem headTypePW_of_noConsts {find? : Key md → Option (ConstantInfo md)} {p : PropWhen} :
    ∀ (e : Expr md) (n : Nat), headTypePW (fun _ => none) e n = some p → headTypePW find? e n = some p
  | .fvar _ _, _, h => by simpa [headTypePW] using h
  | .const _ _, _, h => by simp [headTypePW] at h
  | .bvar _, _, h | .sort _, _, h | .app _ _, _, h | .lam _ _ _, _, h | .forallE _ _ _, _, h
  | .letE _ _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => by simp [headTypePW] at h

/-- **A type's datum read with no constants is read the same with any**: the
read takes no constant, so it holds in every environment. -/
theorem typeSortPW_of_noConsts {find? : Key md → Option (ConstantInfo md)} {T : Expr md}
    {p : PropWhen} (h : typeSortPW (fun _ => none) T = some p) : typeSortPW find? T = some p := by
  cases T with
  | forallE _ _ _ => simpa [typeSortPW] using h
  | sort _ => simpa [typeSortPW] using h
  | _ => simp only [typeSortPW] at h ⊢; exact headTypePW_of_noConsts _ _ h

open Rules in
/-- **A derivation at the full grade is one at the io grade**: every rule
of the full grade is one of the io grade, the λ's domain premises vacuous
there. -/
theorem _root_.Ix.Kernel.Rules.Infer.toIO {env : Env md} :
    ∀ {g : Grade} {d : Nat} {e t : (Expr md)}, Infer env g d e t → Infer env .io d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const hf ht hus => .const hf ht hus
  | _, _, _, _, .natLit h => .natLit h
  | _, _, _, _, .strLit h => .strLit h
  | _, _, _, _, .forallE hs hu hbs hv hz => .forallE (Infer.toIO hs) hu (Infer.toIO hbs) hv hz
  | _, _, _, _, .lam (s := s) (u := u) _ _ hbt hc hio hred hz =>
    .lam (s := s) (u := u) (fun h => nomatch h) (fun h => nomatch h) (Infer.toIO hbt) hc hio
      hred hz
  | _, _, _, _, .lamPW (s := s) (u := u) _ _ hbt hn hts =>
    .lamPW (s := s) (u := u) (fun h => nomatch h) (fun h => nomatch h) (Infer.toIO hbt) hn hts
  | _, _, _, _, .app hf hr ha hd => .app (Infer.toIO hf) hr (Infer.toIO ha) hd
  | _, _, _, _, .appSkip hf hr hn => .appSkip hf hr hn
  | _, _, _, _, .proj h1 hr hfn hent hn hus hf => .proj (Infer.toIO h1) hr hfn hent hn hus hf

open Rules in
/-- **The opened λs' domains, derived**: the first `k` λs of `e`, opened at
the variables `d, d+1, …` (as `openLamsAtFvars` opens them), have domains
derived at their depths, each reducing to a sort. -/
@[expose] def LamDomsOk (env : Env md) : Nat → Nat → (Expr md) → Prop
  | 0, _, _ => True
  | k + 1, d, .lam A b _ =>
    (∃ s u, Infer env .full d A s ∧ Red env d s (.sort u)) ∧
      LamDomsOk env k (d + 1) (b.instantiate1 (.fvar d A))
  | _ + 1, _, _ => False

open Rules in
/-- The first `k` domains of a derived ∀-telescope, shared by a λ-telescope,
are derived. -/
theorem LamDomsOk.of_pi {env : Env md} :
    ∀ (k d : Nat) {eL eP tP : (Expr md)}, LamPiDoms k eL eP → Infer env .full d eP tP →
      LamDomsOk env k d eL
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, d, .lam A bL m, .forallE A' bP m', _, hdoms, hP => by
    obtain ⟨rfl, hdoms⟩ := hdoms
    obtain ⟨s, u, bs, -, hs, hu, hbs, -, -, -⟩ := Infer.forallE_inv hP
    exact ⟨⟨s, u, hs, hu⟩, LamDomsOk.of_pi k (d + 1) (LamPiDoms.instantiate1 k 0 hdoms) hbs⟩

open Rules in
theorem LamDomsOk.weaken {env env' : Env md} (hx : EnvExt env env') :
    ∀ (k d : Nat) {e : (Expr md)}, LamDomsOk env k d e → LamDomsOk env' k d e
  | 0, _, _, _ => trivial
  | k + 1, d, .lam _ _ _, ⟨⟨s, u, hs, hu⟩, h⟩ =>
    ⟨⟨s, u, Infer.weaken hx hs, Red.weaken hx hu⟩, LamDomsOk.weaken hx k (d + 1) h⟩

/-- One opening step of a closed λ-telescope re-types its remaining pieces. -/
theorem closeLams_open_step {dom B : Expr md} {i : Nat}
    {bs : List ((Expr md) × BinderMeta)} (hb : ∀ b ∈ bs, b.1.looseBVarsBounded 0 = true)
    (hB : B.looseBVarsBounded 0 = true) :
    ((closeLams bs (i + 1) B).abstract1 i 0).instantiate1 (.fvar i dom) =
      closeLams (retypeBinders i dom bs) (i + 1) (B.retype1 i dom) := by
  rw [Expr.abstract1_instantiate1_fvar _ 0 (closeLams_looseBVarsBounded bs (i + 1) B hb hB),
    closeLams_retype1 bs (i + 1) B (by omega)]

/-- One opening step of a closed ∀-telescope re-types its remaining pieces. -/
theorem closeTelescope_open_step {dom C : Expr md} {i : Nat}
    {bs : List ((Expr md) × BinderMeta)} (hb : ∀ b ∈ bs, b.1.looseBVarsBounded 0 = true)
    (hC : C.looseBVarsBounded 0 = true) :
    ((closeTelescope bs (i + 1) C).abstract1 i 0).instantiate1 (.fvar i dom) =
      closeTelescope (retypeBinders i dom bs) (i + 1) (C.retype1 i dom) := by
  rw [Expr.abstract1_instantiate1_fvar _ 0 (closeTelescope_bounded bs (i + 1) C hb hC),
    closeTelescope_retype1 bs (i + 1) C (by omega)]

theorem retypeBinders_append (j : Nat) (A : Expr md) (P X : List ((Expr md) × BinderMeta)) :
    retypeBinders j A (P ++ X) = retypeBinders j A P ++ retypeBinders j A X := by
  simp [retypeBinders]

theorem retypeBinders_length (j : Nat) (A : Expr md) (P : List ((Expr md) × BinderMeta)) :
    (retypeBinders j A P).length = P.length := by
  simp [retypeBinders]

theorem bounded_append {P X : List ((Expr md) × BinderMeta)}
    (hP : ∀ b ∈ P, b.1.looseBVarsBounded 0 = true) (hX : ∀ b ∈ X, b.1.looseBVarsBounded 0 = true) :
    ∀ b ∈ P ++ X, b.1.looseBVarsBounded 0 = true := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hP b h
  · exact hX b h

open Rules in
/-- **The fields' opened domains, past the minor premise**: a λ-telescope
`closeLams (P ++ X) i B` whose first `|P|` opened domains are derived, the
domains `X` after them being the first `nF` domains of a ∀-telescope `Mf`
derived at the depth where `X` starts and scoped below `i` (so the
openings of `P` leave it): every domain it opens, `P`'s then `X`'s, is
derived. -/
theorem lamDomsOk_post {env : Env md} {nF : Nat} {Mf s : Expr md} :
    ∀ (n : Nat) (P : List ((Expr md) × BinderMeta)), P.length = n →
      ∀ (i : Nat) (X : List ((Expr md) × BinderMeta)) (B : Expr md),
      (∀ b ∈ P, b.1.looseBVarsBounded 0 = true) → (∀ b ∈ X, b.1.looseBVarsBounded 0 = true) →
      B.looseBVarsBounded 0 = true →
      LamDomsOk env P.length i (closeLams (P ++ X) i B) →
      Infer env .full (i + P.length) Mf s → WScoped i Mf →
      LamPiDoms nF (closeLams X (i + P.length) B) Mf →
      LamDomsOk env (P.length + nF) i (closeLams (P ++ X) i B)
  | _, [], _, i, X, B, _, _, _, _, hMf, _, hLP => by
    simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.add_zero] at hMf hLP ⊢
    exact LamDomsOk.of_pi nF i hLP hMf
  | 0, _ :: _, hn, _, _, _, _, _, _, _, _, _, _ => by simp at hn
  | n + 1, (dom, bm) :: P, hn, i, X, B, hP, hX, hB, hpre, hMf, hWf, hLP => by
    have hP' : ∀ b ∈ P, b.1.looseBVarsBounded 0 = true :=
      fun b hb => hP b (List.mem_cons_of_mem _ hb)
    simp only [List.length_cons, List.cons_append, closeLams] at hpre
    obtain ⟨⟨s', u, hs, hu⟩, hrest⟩ := hpre
    rw [closeLams_open_step (bounded_append hP' hX) hB, retypeBinders_append] at hrest
    have hWf' : WScoped (i + 1) Mf := WScoped.mono (by omega) hWf
    have hMfR : Mf.retype1 i dom = Mf := Expr.retype1_of_wscoped Mf hWf (Nat.le_refl i)
    have hLP' : LamPiDoms nF (closeLams (retypeBinders i dom X) (i + 1 + (retypeBinders i dom P).length)
        (B.retype1 i dom)) Mf := by
      have h := LamPiDoms.retype1 (j := i) (A := dom) nF hLP
      rw [closeLams_retype1 X _ B (by simp), hMfR] at h
      rw [retypeBinders_length]
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    have ih := lamDomsOk_post n (retypeBinders i dom P)
      (by rw [retypeBinders_length]; simpa using hn) (i + 1) (retypeBinders i dom X)
      (B.retype1 i dom) (retypeBinders_bounded hP') (retypeBinders_bounded hX)
      (Expr.retype1_looseBVarsBounded B 0 hB) (by rw [retypeBinders_length]; exact hrest)
      (by rw [retypeBinders_length]; simpa [Nat.add_assoc, Nat.add_comm 1] using hMf) hWf' hLP'
    rw [retypeBinders_length, ← retypeBinders_append] at ih
    simp only [List.length_cons, List.cons_append, closeLams]
    rw [show P.length + 1 + nF = (P.length + nF) + 1 by omega]
    refine ⟨⟨s', u, hs, hu⟩, ?_⟩
    rw [closeLams_open_step (bounded_append hP' hX) hB]
    exact ih

open Rules in
/-- **The fields' opened domains, from the minor premise**: as
`lamDomsOk_post`, the domains `X` after `P` being the first `nF` domains of
`P`'s own entry at `q` (a ∀-telescope scoped at its position), whose
derivation at its depth the λ-telescope's opened domains give, lifted
(`Infer.lift`) to the depth where `X` starts. -/
theorem lamDomsOk_pre {env : Env md} (hSC : StoreClosed env) {nF : Nat} :
    ∀ (q : Nat) (P : List ((Expr md) × BinderMeta)) (i : Nat)
      (X : List ((Expr md) × BinderMeta)) (B : Expr md) {Mg : Expr md},
      (∀ (k : Nat) (b : (Expr md) × BinderMeta), P[k]? = some b → WScoped (i + k) b.1) →
      (∀ b ∈ P, b.1.looseBVarsBounded 0 = true) → (∀ b ∈ X, b.1.looseBVarsBounded 0 = true) →
      B.looseBVarsBounded 0 = true →
      LamDomsOk env P.length i (closeLams (P ++ X) i B) →
      (P[q]?).map (·.1) = some Mg →
      LamPiDoms nF (closeLams X (i + P.length) B) Mg →
      LamDomsOk env (P.length + nF) i (closeLams (P ++ X) i B)
  | _, [], _, _, _, _, _, _, _, _, _, hq, _ => by simp at hq
  | q, (dom, bm) :: P, i, X, B, Mg, hW, hP, hX, hB, hpre, hq, hLP => by
    have hP' : ∀ b ∈ P, b.1.looseBVarsBounded 0 = true :=
      fun b hb => hP b (List.mem_cons_of_mem _ hb)
    simp only [List.length_cons, List.cons_append, closeLams] at hpre
    obtain ⟨⟨s', u, hs, hu⟩, hrest⟩ := hpre
    rw [closeLams_open_step (bounded_append hP' hX) hB, retypeBinders_append] at hrest
    have hWd : WScoped i dom := by simpa using hW 0 (dom, bm) rfl
    have hlen := retypeBinders_length i dom P
    rw [← hlen] at hrest
    simp only [List.length_cons, List.cons_append, closeLams]
    rw [show P.length + 1 + nF = (P.length + nF) + 1 by omega]
    refine ⟨⟨s', u, hs, hu⟩, ?_⟩
    rw [closeLams_open_step (bounded_append hP' hX) hB]
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hq
      subst hq
      have hL := Infer.lift (EnvExt.refl env) hSC (p := i) (g := P.length + 1) hs
      rw [renFV_lift_of_wscoped (Nat.le_refl i) (WScoped.to_wscopedB hWd)] at hL
      have hdR : dom.retype1 i dom = dom := Expr.retype1_of_wscoped dom hWd (Nat.le_refl i)
      have hLP' : LamPiDoms nF (closeLams (retypeBinders i dom X)
          (i + 1 + (retypeBinders i dom P).length) (B.retype1 i dom)) dom := by
        have h := LamPiDoms.retype1 (j := i) (A := dom) nF hLP
        rw [closeLams_retype1 X _ B (by simp), hdR] at h
        rw [hlen]
        simpa [Nat.add_assoc, Nat.add_comm 1] using h
      have ih := lamDomsOk_post _ (retypeBinders i dom P) rfl (i + 1) (retypeBinders i dom X)
        (B.retype1 i dom) (retypeBinders_bounded hP') (retypeBinders_bounded hX)
        (Expr.retype1_looseBVarsBounded B 0 hB) hrest
        (by rw [hlen]; simpa [Nat.add_assoc, Nat.add_comm 1] using hL)
        (WScoped.mono (by omega) hWd) hLP'
      rw [hlen, ← retypeBinders_append] at ih
      exact ih
    | succ q =>
      simp only [List.getElem?_cons_succ] at hq
      have hq' : ((retypeBinders i dom P)[q]?).map (·.1) = some (Mg.retype1 i dom) := by
        simp only [retypeBinders, List.getElem?_map]
        cases hPq : P[q]? with
        | none => rw [hPq] at hq; exact nomatch hq
        | some b =>
          rw [hPq] at hq
          simp only [Option.map_some, Option.some.injEq] at hq ⊢
          rw [hq]
      have hW' : ∀ (k : Nat) (b : (Expr md) × BinderMeta), (retypeBinders i dom P)[k]? = some b →
          WScoped (i + 1 + k) b.1 := by
        intro k b hb
        simp only [retypeBinders, List.getElem?_map] at hb
        cases hPk : P[k]? with
        | none => rw [hPk] at hb; exact nomatch hb
        | some b' =>
          rw [hPk] at hb
          simp only [Option.map_some, Option.some.injEq] at hb
          subst hb
          have h := hW (k + 1) b' (by simpa using hPk)
          exact Expr.retype1_wscoped hWd _ (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)
            (by omega)
      have hLP' : LamPiDoms nF (closeLams (retypeBinders i dom X)
          (i + 1 + (retypeBinders i dom P).length) (B.retype1 i dom)) (Mg.retype1 i dom) := by
        have h := LamPiDoms.retype1 (j := i) (A := dom) nF hLP
        rw [closeLams_retype1 X _ B (by simp)] at h
        rw [hlen]
        simpa [Nat.add_assoc, Nat.add_comm 1] using h
      have ih := lamDomsOk_pre hSC q (retypeBinders i dom P) (i + 1) (retypeBinders i dom X)
        (B.retype1 i dom) hW' (retypeBinders_bounded hP') (retypeBinders_bounded hX)
        (Expr.retype1_looseBVarsBounded B 0 hB) hrest hq' hLP'
      rw [hlen, ← retypeBinders_append] at ih
      exact ih

open Rules in
/-- **The opened derivation, closed**: at `k` leading λs of `eL` whose
domains are derived (`LamDomsOk`) and carry the datum `pw`, with the body
opened at the variables `d, d+1, …` derived at depth `d + k` and its datum
(`classRuleDatumOk`), `eL` is derived at depth `d` (at type `ty` itself
when `k = 0`). -/
theorem infer_openLams {env : Env md} {pw : PropWhen} {ty : (Expr md)} :
    ∀ (k d : Nat) {eL : (Expr md)} {fvs : List (Expr md)} {rest : (Expr md)},
      LamDomsOk env k d eL → LamsPw pw k eL →
      openLamsAtFvars k eL d = some (fvs, rest) →
      Infer env .full (d + k) rest ty →
      RuleDatum env pw (d + k) k rest ty →
      ∃ t, Infer env .full d eL t ∧ (k = 0 → t = ty)
  | 0, d, eL, _, rest, _, _, hop, hrest, _ => by
    simp only [openLamsAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨-, rfl⟩ := hop
    exact ⟨ty, by simpa using hrest, fun _ => rfl⟩
  | k + 1, d, .lam A bL m, _, rest, hdom, hpw, hop, hrest, hdat => by
    obtain ⟨⟨s, u, hs, hu⟩, hdom⟩ := hdom
    obtain ⟨hm, hpw⟩ := hpw
    simp only [openLamsAtFvars] at hop
    split at hop
    · next fvs' rest' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨-, rfl⟩ := hop
      have hdat' : RuleDatum env pw (d + 1 + k) k rest' ty := by
        rw [show d + 1 + k = d + (k + 1) by omega]
        rcases hdat with h0 | h1 | h2
        · exact absurd h0 (by omega)
        · exact .inr (.inl h1)
        · exact .inr (.inr h2)
      have hM : (∀ pwI, rest'.lamPw = some pwI → pwI = pw) ∧
          (rest'.lamPw = none → typeSortPW env.find? ty = some pw ∨
            ∃ tt v, Infer env .io (d + (k + 1)) ty tt ∧
            Red env (d + (k + 1)) tt (.sort v) ∧ Level.zeronessOf v = pw) := by
        rcases hdat with h0 | h1 | h2
        · exact absurd h0 (by omega)
        · exact ⟨fun _ e => by rw [h1] at e; cases e; rfl, fun e => by rw [h1] at e; cases e⟩
        · exact ⟨fun _ e => (by rw [h2.1] at e; cases e), fun _ => h2.2⟩
      obtain ⟨t', ht', hk0⟩ := infer_openLams k (d + 1) hdom
        (LamsPw.instantiate1 k 0 hpw) hop' (by rwa [show d + 1 + k = d + (k + 1) by omega])
        hdat'
      -- the body's own datum: the next prefix λ's, or (innermost) the opened body's
      have hchain : ∀ pwI, bL.lamPw = some pwI → pwI = pw := by
        intro pwI hI
        cases k with
        | zero =>
          simp only [openLamsAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
          obtain ⟨-, rfl⟩ := hop'
          exact hM.1 pwI (by rw [lamPw_instantiate1_fvar, hI])
        | succ k' =>
          cases bL with
          | lam _ _ m'' =>
            simp only [Expr.lamPw, Option.some.injEq] at hI
            rw [← hI]; exact hpw.1
          | _ => exact hpw.elim
      have hleaf : bL.lamPw = none → typeSortPW env.find? t' = some pw ∨
          ∃ tt v, Infer env .io (d + 1) t' tt ∧
          Red env (d + 1) tt (.sort v) ∧ Level.zeronessOf v = pw := by
        intro hN
        cases k with
        | zero =>
          simp only [openLamsAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
          obtain ⟨-, rfl⟩ := hop'
          rw [hk0 rfl]
          exact hM.2 (by rw [lamPw_instantiate1_fvar, hN])
        | succ k' =>
          cases bL with
          | lam _ _ _ => simp [Expr.lamPw] at hN
          | _ => exact hpw.elim
      cases hL : bL.lamPw with
      | some pwI =>
        exact ⟨_, Infer.lam (btt := t') (v := .zero) (fun _ => hs) (fun _ => hu) ht'
          (fun pwI' h => by rw [hL] at h; cases h; rw [hm, hchain pwI hL])
          (fun h => by rw [hL] at h; exact nomatch h) (fun h => by rw [hL] at h; exact nomatch h)
          (fun h => by rw [hL] at h; exact nomatch h), fun h => absurd h (by omega)⟩
      | none =>
        rcases hleaf hL with hT | ⟨tt, v, htt, hv, hz⟩
        · exact ⟨_, Infer.lamPW (fun _ => hs) (fun _ => hu) ht' hL (by rw [hT, hm]),
            fun h => absurd h (by omega)⟩
        · exact ⟨_, Infer.lam (fun _ => hs) (fun _ => hu) ht'
            (fun pwI' h => by rw [hL] at h; exact nomatch h) (fun _ => htt) (fun _ => hv)
            (fun _ => by rw [hz, hm]), fun h => absurd h (by omega)⟩
    · exact nomatch hop

open Rules in
/-- **A generated rule typed opened is typed closed**: the rule `out` and a
∀-telescope `eP` derived at depth `0` share their first `rP` domains, the
rule's first `n ≥ rP` λs carry `pw` (`stripLams`), and the rule's body
opened at its first `rP` λs is derived at depth `rP` with its datum. -/
theorem infer_closed_of_open {env : Env md} {pw : PropWhen} {rP n : Nat}
    {out eP tP rest ty body : (Expr md)} {pfx : List (Expr md)}
    {rbs : List ((Expr md) × BinderMeta)}
    (hdoms : LamPiDoms rP out eP) (hP : Infer env .full 0 eP tP)
    (hstrip : out.stripLams n = some (rbs, body)) (hpw : ∀ b ∈ rbs, b.2.pw = pw) (hle : rP ≤ n)
    (hopen : openLamsAtFvars rP out 0 = some (pfx, rest))
    (hrest : Infer env .full rP rest ty)
    (hdat : RuleDatum env pw rP rP rest ty) :
    ∃ t, Infer env .full 0 out t := by
  obtain ⟨t, ht, -⟩ := infer_openLams rP 0 (LamDomsOk.of_pi rP 0 hdoms hP)
    (LamsPw.of_stripLams n rP hstrip hpw hle) hopen (by simpa using hrest) (by simpa using hdat)
  exact ⟨t, ht⟩

/-! ## No projection at an empty slot, from a derivation -/

open Rules in
/-- **A full-grade derivation names only occupied slots** (the twin of
`inferTypeCore_projSlotsOk`), given slot-correct fvar annotations. -/
theorem _root_.Ix.Kernel.Rules.Infer.projSlotsOk {env : Env md} :
    ∀ {g : Grade} {d : Nat} {e t : (Expr md)}, Infer env g d e t → g = .full →
      FvarTysOk env e → ProjSlotsOk env e
  | _, _, _, _, .sort, _, _ => by simp
  | _, _, _, _, .fvar _, _, hf => projSlotsOk_fvar.mpr (fvarTysOk_fvar.mp hf)
  | _, _, _, _, .const _ _ _, _, _ => by simp
  | _, _, _, _, .natLit _, _, _ => by simp
  | _, _, _, _, .strLit _, _, _ => by simp
  | _, _, _, _, .forallE (body := body) hs _ hbs _ _, hg, hf => by
    rw [fvarTysOk_forallE] at hf
    have hty := Infer.projSlotsOk hs hg hf.1
    have hb := Infer.projSlotsOk hbs hg
      (FvarTysOk.instantiate1 (fvarTysOk_fvar.mpr hty) body 0 hf.2)
    exact projSlotsOk_forallE.mpr ⟨hty, ProjSlotsOk.of_instantiate1 body 0 hb⟩
  | _, _, _, _, .lam (body := body) hs _ hbt _ _ _ _, hg, hf => by
    rw [fvarTysOk_lam] at hf
    have hty := Infer.projSlotsOk (hs hg) rfl hf.1
    have hb := Infer.projSlotsOk hbt hg
      (FvarTysOk.instantiate1 (fvarTysOk_fvar.mpr hty) body 0 hf.2)
    exact projSlotsOk_lam.mpr ⟨hty, ProjSlotsOk.of_instantiate1 body 0 hb⟩
  | _, _, _, _, .lamPW (body := body) hs _ hbt _ _, hg, hf => by
    rw [fvarTysOk_lam] at hf
    have hty := Infer.projSlotsOk (hs hg) rfl hf.1
    have hb := Infer.projSlotsOk hbt hg
      (FvarTysOk.instantiate1 (fvarTysOk_fvar.mpr hty) body 0 hf.2)
    exact projSlotsOk_lam.mpr ⟨hty, ProjSlotsOk.of_instantiate1 body 0 hb⟩
  | _, _, _, _, .app h1 _ h2 _, hg, hf => by
    rw [fvarTysOk_app] at hf
    exact projSlotsOk_app.mpr ⟨Infer.projSlotsOk h1 hg hf.1, Infer.projSlotsOk h2 hg hf.2⟩
  | _, _, _, _, .appSkip _ _ _, hg, _ => nomatch hg
  | _, _, _, _, .proj h1 _ _ hent _ _ _, hg, hf =>
    projSlotsOk_proj.mpr ⟨⟨_, hent⟩, Infer.projSlotsOk h1 hg (fvarTysOk_proj.mp hf)⟩

open Rules in
/-- **No `.proj` node at an empty slot**, for a closed subject with a
full-grade derivation. -/
theorem _root_.Ix.Kernel.Rules.Infer.noProjAt {env : Env md} {d : Nat} {e t : (Expr md)}
    (h : Infer env .full d e t) (hfv : e.hasFvar = false)
    {T : Key md} {i : Nat} (hslot : env.findProj? T i = none) : Expr.NoProjAt T i e :=
  ProjSlotsOk.noProjAt hslot e (Infer.projSlotsOk h rfl (FvarTysOk.of_not_hasFvar e hfv))

/-! ## The rule-less recursors' environment extends the constructors' -/

/-- A cons fresh at the base, not named as a projection table, extends any
extension of the base. -/
theorem envExt_cons_base {env X : Env md} {c : ConstantInfo md} (hX : EnvExt env X)
    (hfresh : env.find? c.name = none) (hsh : c.name.isProjFnShape = false) :
    EnvExt env ⟨c :: X.consts⟩ where
  find := fun {k} {c'} h => by
    have hne : c.name ≠ k := fun e => by
      rw [e, h] at hfresh
      exact nomatch hfresh
    rw [Env.find?_cons, if_neg hne]
    exact hX.find h
  tables := fun {T} {_} {_} h => by
    have hne : c.name ≠ projTableName T := fun e => by
      have hT : (projTableName T).isProjFnShape = true := rfl
      rw [e, hT] at hsh
      exact nomatch hsh
    rw [Env.find?_cons, if_neg hne]
    exact hX.tables h

/-- **The rule-less recursors' environment extends its base**, at fresh
names that are not projection-shaped. -/
theorem envExt_consBlockRecsBare {env : Env md} (p : (BlockShape md)) :
    ∀ (m : Nat) (cvRas : List ((ConstantVal md) × Nat)) {X : Env md}, EnvExt env X →
      (∀ c ∈ cvRas, env.find? c.1.name = none ∧ c.1.name.isProjFnShape = false) →
      EnvExt env (consBlockRecsBare p m cvRas X)
  | _, [], _, hX, _ => hX
  | m, (cvRa, nIdx) :: rest, X, hX, hf => by
    simp only [consBlockRecsBare]
    exact envExt_consBlockRecsBare p (m + 1) rest
      (envExt_cons_base (c := .recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []) hX
        (hf _ List.mem_cons_self).1 (hf _ List.mem_cons_self).2)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-! ## At a rule's run -/

open Rules in
/-- The generator's rule closes its prefix. -/
theorem classGenRule_prefix {g : (ClassGen md)} {recOf : Nat → Option (Key md)}
    {rlvls : List Level} {c : Nat} {x : (ClassCtor md)} {gen : (Expr md)}
    (h : classGenRule g recOf rlvls c x = some gen) :
    ∃ Z b, gen = closeLams (g.pre ++ Z) 0 b := by
  unfold classGenRule at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  exact ⟨_, _, h.symm⟩

open Rules in
/-- **A rule's run gives its opened body's datum**, at operations whose
accepted inferences are derivations and accepted sorts reductions to a
sort. -/
theorem ClassRuleRun.ruleDatum {ops : CheckerOps md (CheckM md)} {w : StructWalkers md}
    {feT feR : FEnv md} {cvR : (ConstantVal md)} {pw : PropWhen} {rP n : Nat}
    {gen out : (Expr md)}
    (hJ : ∀ env d e t, ops.inferType env d e = .ok t → Infer env .full d e t)
    (hS : ∀ env d t u, ops.ensureSort env d t = .ok u → Red env d t (.sort u))
    (Q : ClassRuleRun ops w feT feR cvR pw rP n gen out) :
    RuleDatum feR.env pw rP rP Q.rest Q.tyR := by
  rcases Q.hdatum with h0 | h1 | ⟨hN, hT | ⟨tt, v, htt, hv, hz⟩⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨hN, .inl (typeSortPW_of_noConsts hT)⟩)
  · exact .inr (.inr ⟨hN, .inr ⟨tt, v, (hJ _ _ _ _ htt).toIO, hS _ _ _ _ hv, hz⟩⟩)

open Rules in
/-- **A generated rule's run gives its closed derivation**: at operations
whose accepted inferences are full-grade derivations (`hJ`) and whose
accepted sorts are reductions to a sort (`hS`), the rule sharing its first
`rP ≤ n` domains with a ∀-telescope `eP` derived at the rule-less
recursors' environment is derived there, closed. -/
theorem ClassRuleRun.infer_closed {ops : CheckerOps md (CheckM md)} {w : StructWalkers md}
    {feT feR : FEnv md} {cvR : (ConstantVal md)} {pw : PropWhen} {rP n : Nat}
    {gen out eP tP : (Expr md)}
    (hJ : ∀ env d e t, ops.inferType env d e = .ok t → Infer env .full d e t)
    (hS : ∀ env d t u, ops.ensureSort env d t = .ok u → Red env d t (.sort u))
    (Q : ClassRuleRun ops w feT feR cvR pw rP n gen out)
    (hdoms : LamPiDoms rP out eP) (hP : Infer feR.env .full 0 eP tP) (hle : rP ≤ n) :
    ∃ t, Infer feR.env .full 0 out t := by
  refine infer_closed_of_open hdoms hP Q.hstrip Q.hpw hle Q.hopen (hJ _ _ _ _ Q.htyR) ?_
  exact Q.ruleDatum hJ hS

open Rules in
/-- **A generated rule's run gives its closed derivation**, from the
derivations of the domains of the λs it opens (`LamDomsOk`). -/
theorem ClassRuleRun.infer_closed_of_doms {ops : CheckerOps md (CheckM md)}
    {w : StructWalkers md} {feT feR : FEnv md} {cvR : (ConstantVal md)} {pw : PropWhen}
    {rP n : Nat} {gen out : (Expr md)}
    (hJ : ∀ env d e t, ops.inferType env d e = .ok t → Infer env .full d e t)
    (hS : ∀ env d t u, ops.ensureSort env d t = .ok u → Red env d t (.sort u))
    (Q : ClassRuleRun ops w feT feR cvR pw rP n gen out)
    (hdoms : LamDomsOk feR.env rP 0 out) (hle : rP ≤ n) :
    ∃ t, Infer feR.env .full 0 out t := by
  obtain ⟨t, ht, -⟩ := infer_openLams rP 0 hdoms (LamsPw.of_stripLams n rP Q.hstrip Q.hpw hle)
    Q.hopen (by simpa using hJ _ _ _ _ Q.htyR) (by simpa using Q.ruleDatum hJ hS)
  exact ⟨t, ht⟩

open Rules in
/-- The verified runs' accepted sorts are reductions to a sort. -/
theorem sort_of_fueled {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {env : Env md}
    {d : Nat} {t : (Expr md)} {u : Level} (h : (fueledOps μ F).ensureSort env d t = .ok u) :
    Red env d t (.sort u) := by
  obtain rfl := CheckMode.eq_verified hμ
  rw [fueledOps_ensureSort] at h
  exact ensureSort_bridge (bridge env F).2.1 h

open Rules in
/-- The verified runs' accepted inferences are full-grade derivations. -/
theorem infer_of_fueled {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {env : Env md}
    {d : Nat} {e t : (Expr md)} (h : (fueledOps μ F).inferType env d e = .ok t) :
    Infer env .full d e t := by
  obtain rfl := CheckMode.eq_verified hμ
  rw [fueledOps_inferType] at h
  exact inferTypeCore_bridge h

end Ix.Kernel
