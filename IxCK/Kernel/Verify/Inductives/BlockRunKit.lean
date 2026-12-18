module

public import IxCK.Kernel.Semantics.Inductives.DeclUniformJ
public import IxCK.Kernel.Verify.EnvWF
public import IxCK.Kernel.Verify.CheckerF
public import IxCK.Kernel.Verify.Level
public import IxCK.Kernel.Checker.Silent
import IxCK.Kernel.Verify.InferLemmas
import IxCK.Kernel.Verify.Inductives.StructBody

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

@[expose] public section

/-!
# Shared kit for inverting the uniform inductive installer (`BlockRunKit`)

Base-layer (strictly model-free, `Tests/Ix/Kernel/Layering.lean`-compliant)
building blocks for inverting `checkBlock` (`IxCK/Kernel/Inductives/BlockTail.lean`)
over ANY error-or-value monad observed through `ExcObs` (`CheckM md` for the fueled
checker, `SilentM md` for the first-order fast checker) and ANY `(J, W)` package
satisfying `OpsPackW`:
* `ExcObs`, `excObsCheck`, `excObsSilent`: the monad observation;
* `BlockEnvPred` / `OpsPackW`: the soundness bundle over an environment invariant
  `P` (`True` for the fueled checker, `StoreClosed` for the fast checker);
* bind / `unwrapOr` / `liftFueled` / throw inversion helpers;
* syntactic lemmas (`nestOcc` scans, `abstract1` scans, the U4 extraction
  `u4_of_structUsedLater_false`);
* shared stage inversions (`checkConstantVal_inv`, `checkConstantValF_inv`,
  `checkStructDomsAt_inv`, `checkBlockDomsAt_inv`, `checkBlockFieldSorts_inv`,
  `checkStructFieldSortsI_inv`).
-/

namespace Ix.Kernel.BlockRun

open Ix.Kernel
open Ix.Kernel.Semantics

/-! ## Section 1: the monad observation and the soundness bundle -/

/-- An error-or-value monad observed through its success constructor. -/
structure ExcObs (md : Mode) (m : Type → Type) [Monad m] [MonadExcept (CheckError md) m] :
    Type 1 where
  ok : {α : Type} → α → m α
  pure_eq : ∀ {α : Type} (a : α), (pure a : m α) = ok a
  bind_ok : ∀ {α β : Type} {x : m α} {f : α → m β} {b : β},
    (x >>= f) = ok b → ∃ a, x = ok a ∧ f a = ok b
  ok_inj : ∀ {α : Type} {a b : α}, ok a = ok b → a = b
  throw_ne : ∀ {α : Type} (e : CheckError md) (a : α), (throw e : m α) ≠ ok a

/-- The fueled checker's monad. -/
def excObsCheck : ExcObs md (CheckM md) where
  ok := Except.ok
  pure_eq _ := rfl
  bind_ok {_ _ x _ _} h := by
    cases x with
    | error _ => exact nomatch h
    | ok a => exact ⟨a, rfl, h⟩
  ok_inj h := Except.ok.inj h
  throw_ne _ _ h := nomatch h

/-- The first-order fast checker's monad. -/
def excObsSilent : ExcObs md (SilentM md) where
  ok := SilentM.ok
  pure_eq _ := rfl
  bind_ok {_ _ x _ _} h := by
    cases x with
    | error _ => exact nomatch h
    | ok a => exact ⟨a, rfl, h⟩
  ok_inj h := SilentM.ok.inj h
  throw_ne _ _ h := nomatch h

/-- Env invariant closed under the four declaration-pushing operations of `checkBlock`. -/
structure BlockEnvPred (md : Mode) (P : Env md → Prop) : Prop where
  ind : ∀ {env : Env md} {cv : ConstantVal md} {caps : IndCaps md},
    P env → cv.type.hasFvar = false → P ⟨.indInfo cv caps :: env.consts⟩
  ctor : ∀ {env : Env md} {cv : ConstantVal md} {nP nF : Nat},
    P env → cv.type.hasFvar = false → P ⟨.ctorInfo cv nP nF :: env.consts⟩
  rec_ : ∀ {env : Env md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
    P env → cv.type.hasFvar = false →
    (∀ r ∈ rules, r.rhs.hasFvar = false ∧
      ∀ lvls pins, r.fire = .nested lvls pins → ∀ q ∈ pins, q.hasFvar = false) →
    P ⟨.recInfo cv mI rP rules :: env.consts⟩
  proj : ∀ {env : Env md} {tbl : ProjTable md},
    P env → (∀ i, i < tbl.numFields → (tbl.entry i).body.hasFvar = false) →
    P ⟨.projInfo tbl :: env.consts⟩

theorem blockEnvPred_true : BlockEnvPred md (fun _ => True) where
  ind _ _ := trivial
  ctor _ _ := trivial
  rec_ _ _ _ := trivial
  proj _ _ := trivial

private theorem storeClosed_cons_of {env : Env md} {c : ConstantInfo md} (hSC : StoreClosed env)
    (hty : c.toConstantVal.type.hasFvar = false)
    (hdefn : ∀ cv v h, c = .defnInfo cv v h → v.hasFvar = false)
    (hrhs : ∀ cv mI rP rules, c = .recInfo cv mI rP rules → ∀ rl ∈ rules,
      rl.rhs.hasFvar = false ∧ ∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, p.hasFvar = false)
    (hproj : ∀ tbl, c = .projInfo tbl → ∀ i, i < tbl.numFields → (tbl.entry i).body.hasFvar = false) :
    StoreClosed ⟨c :: env.consts⟩ where
  type := fun {k c'} hf => by
    rw [Env.find?_cons] at hf
    split at hf
    · obtain rfl := Option.some.inj hf; exact hty
    · exact hSC.type hf
  defn := fun {k cv v h} hf => by
    rw [Env.find?_cons] at hf
    split at hf
    · exact hdefn cv v h (Option.some.inj hf)
    · exact hSC.defn hf
  rhs := fun {k cv mI rP rules} hf rl hrl => by
    rw [Env.find?_cons] at hf
    split at hf
    · exact hrhs cv mI rP rules (Option.some.inj hf) rl hrl
    · exact hSC.rhs hf rl hrl
  proj := fun {sn i entry} hent => by
    obtain ⟨tbl, hft, hi, rfl⟩ := Env.findProj?_some hent
    rw [Env.find?_cons] at hft
    split at hft
    · exact hproj tbl (Option.some.inj hft) i hi
    · exact hSC.proj (Env.findProj?_of_table hft hi)

theorem blockEnvPred_storeClosed : BlockEnvPred md (StoreClosed (md := md)) where
  ind hSC hty := storeClosed_cons_of hSC hty (fun _ _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h)
  ctor hSC hty := storeClosed_cons_of hSC hty (fun _ _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h)
  rec_ hSC hty hr := storeClosed_cons_of hSC hty (fun _ _ _ h => nomatch h)
    (fun _ _ _ _ h => by cases h; exact hr) (fun _ h => nomatch h)
  proj hSC hbd := storeClosed_cons_of hSC rfl (fun _ _ _ h => nomatch h)
    (fun _ _ _ _ h => nomatch h) (fun _ h => by cases h; exact hbd)

/-- Soundness bundle for a `CheckerOps md m` record over `(J, W, P)`, observed by `X`. -/
structure OpsPackW {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (X : ExcObs md m) (ops : CheckerOps md m)
    (J : Judgements md) (W : Env md → Nat → Expr md → Expr md → Prop)
    (P : Env md → Prop) : Prop where
  pred : BlockEnvPred md P
  annot : ∀ env d e e', P env → ops.annotate env d e = X.ok e' → J.annot env d e e'
  annotClosed : ∀ env e e', P env → ops.annotate env 0 e = X.ok e' →
    e.hasFvar = false → e'.hasFvar = false
  infer : ∀ env d e t, P env → ops.inferType env d e = X.ok t → J.infer env d e t
  defeq : ∀ env d a b, P env → ops.isDefEq env d a b = X.ok true → J.defeq env d a b
  defeqRefl : ∀ env d e, P env → ops.isDefEq env d e e ≠ X.ok false
  sort : ∀ env d t u, P env → ops.ensureSort env d t = X.ok u → J.sort env d t u
  leq : ∀ l r, ops.leqLevel l r = X.ok true → ∀ φ, Level.eval φ l ≤ Level.eval φ r
  whnf : ∀ env d e w, P env → ops.whnf env d e = X.ok w → W env d e w

section Obs

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m] (X : ExcObs md m)

theorem ExcObs.unwrapOr_ok {α : Type} {o : Option α} {e : CheckError md} {a : α}
    (h : (unwrapOr o e : m α) = X.ok a) : o = some a := by
  cases o with
  | none => exact absurd h (X.throw_ne e a)
  | some v =>
    have h' : (pure v : m α) = X.ok a := h
    rw [X.pure_eq] at h'
    exact congrArg some (X.ok_inj h')

theorem ExcObs.liftFueled_ok {α : Type} {what : String} {o : Option α} {a : α}
    (h : (liftFueled what o : m α) = X.ok a) : o = some a := by
  cases o with
  | none => exact absurd h (X.throw_ne _ a)
  | some v =>
    have h' : (pure v : m α) = X.ok a := h
    rw [X.pure_eq] at h'
    exact congrArg some (X.ok_inj h')

theorem ExcObs.throw_bind_ne {α β : Type} (e : CheckError md) (f : α → m β) (b : β) :
    ((throw e : m α) >>= f) ≠ X.ok b := by
  intro h
  obtain ⟨a, ha, _⟩ := X.bind_ok h
  exact X.throw_ne e a ha

theorem ExcObs.pure_ok {α : Type} {a b : α} (h : (pure a : m α) = X.ok b) : a = b :=
  X.ok_inj ((X.pure_eq a).symm.trans h)

end Obs

theorem not_eq_true_eq_false {b : Bool} (h : ¬(b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem bang_eq_true_eq_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact nomatch h

/-! ## Section 2: syntactic lemmas (`nestOcc`, `abstract1`, `closeTelescope`, U4) -/

theorem nestOcc_false_scans {names : List (Key md)} {lo hi : Nat} :
    ∀ {e : Expr md}, e.nestOcc names lo hi = false →
      e.memberFree names = true ∧ e.noFvarIn lo hi = true
  | .bvar _, _ | .sort _, _ | .lit _, _ => ⟨rfl, rfl⟩
  | .const n _, h => by
    simp only [Expr.nestOcc] at h
    simp only [Expr.memberFree, Expr.noFvarIn, h, Bool.not_false, and_self]
  | .fvar i _, h => by
    refine ⟨rfl, ?_⟩
    simp only [Expr.nestOcc] at h
    simp only [Expr.noFvarIn]
    revert h
    generalize (lo ≤ i && i < hi) = b
    cases b <;> simp
  | .app f a, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := nestOcc_false_scans h.1
    obtain ⟨h3, h4⟩ := nestOcc_false_scans h.2
    simp only [Expr.memberFree, Expr.noFvarIn, h1, h2, h3, h4, Bool.and_self, and_self]
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := nestOcc_false_scans h.1
    obtain ⟨h3, h4⟩ := nestOcc_false_scans h.2
    simp only [Expr.memberFree, Expr.noFvarIn, h1, h2, h3, h4, Bool.and_self, and_self]
  | .letE t v b _, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := nestOcc_false_scans h.1.1
    obtain ⟨h3, h4⟩ := nestOcc_false_scans h.1.2
    obtain ⟨h5, h6⟩ := nestOcc_false_scans h.2
    simp only [Expr.memberFree, Expr.noFvarIn, h1, h2, h3, h4, h5, h6, Bool.and_self, and_self]
  | .proj s _ e, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := nestOcc_false_scans h.2
    simp only [Expr.memberFree, Expr.noFvarIn, h.1, h1, h2, Bool.not_false, Bool.and_self, and_self]

/-- The memoized walk read as the scans. -/
theorem nestOccMemo_false_scans {names : List (Key md)} {lo hi : Nat} {e : Expr md}
    (h : e.nestOccMemo names lo hi = false) :
    e.memberFree names = true ∧ e.noFvarIn lo hi = true := by
  rw [Expr.nestOccMemo_eq] at h
  exact nestOcc_false_scans h

theorem memberFree_abstract1 {names : List (Key md)} (idx : Nat) :
    ∀ (e : Expr md) (k : Nat),
      e.memberFree names = true → (e.abstract1 idx k).memberFree names = true
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .fvar j _, k, _ => by
    unfold Expr.abstract1; split <;> rfl
  | .app f a, k, h => by
    simp only [Expr.abstract1, Expr.memberFree, Bool.and_eq_true] at h ⊢
    exact ⟨memberFree_abstract1 idx f k h.1, memberFree_abstract1 idx a k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.abstract1, Expr.memberFree, Bool.and_eq_true] at h ⊢
    exact ⟨memberFree_abstract1 idx t k h.1, memberFree_abstract1 idx b (k + 1) h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.abstract1, Expr.memberFree, Bool.and_eq_true] at h ⊢
    exact ⟨⟨memberFree_abstract1 idx t k h.1.1, memberFree_abstract1 idx v k h.1.2⟩,
      memberFree_abstract1 idx b (k + 1) h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.abstract1, Expr.memberFree, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, memberFree_abstract1 idx e k h.2⟩

theorem noFvarIn_abstract1 {lo hi : Nat} (idx : Nat) :
    ∀ (e : Expr md) (k : Nat),
      e.noFvarIn lo hi = true → (e.abstract1 idx k).noFvarIn lo hi = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar j _, k, h => by
    unfold Expr.abstract1; split
    · rfl
    · exact h
  | .app f a, k, h => by
    simp only [Expr.abstract1, Expr.noFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨noFvarIn_abstract1 idx f k h.1, noFvarIn_abstract1 idx a k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.abstract1, Expr.noFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨noFvarIn_abstract1 idx t k h.1, noFvarIn_abstract1 idx b (k + 1) h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.abstract1, Expr.noFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noFvarIn_abstract1 idx t k h.1.1, noFvarIn_abstract1 idx v k h.1.2⟩,
      noFvarIn_abstract1 idx b (k + 1) h.2⟩
  | .proj _ _ e, k, h => noFvarIn_abstract1 idx e k h

theorem noFvarIn_of_abstract1_out {lo hi idx : Nat} (hne : idx < lo ∨ hi ≤ idx) :
    ∀ (e : Expr md) (k : Nat),
      (e.abstract1 idx k).noFvarIn lo hi = true → e.noFvarIn lo hi = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar j _, k, h => by
    unfold Expr.abstract1 at h
    by_cases hj : j = idx
    · subst hj
      simp only [Expr.noFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Nat.not_le, Nat.not_lt]
      omega
    · simpa [hj] using h
  | .app f a, k, h => by
    simp only [Expr.abstract1, Expr.noFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨noFvarIn_of_abstract1_out hne f k h.1, noFvarIn_of_abstract1_out hne a k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.abstract1, Expr.noFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨noFvarIn_of_abstract1_out hne t k h.1, noFvarIn_of_abstract1_out hne b (k + 1) h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.abstract1, Expr.noFvarIn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noFvarIn_of_abstract1_out hne t k h.1.1, noFvarIn_of_abstract1_out hne v k h.1.2⟩,
      noFvarIn_of_abstract1_out hne b (k + 1) h.2⟩
  | .proj _ _ e, k, h => noFvarIn_of_abstract1_out hne e k h

theorem hasLooseBVar_abstract1_lt (idx : Nat) :
    ∀ (e : Expr md) (k n : Nat), n < k →
      (e.abstract1 idx k).hasLooseBVar n = e.hasLooseBVar n
  | .bvar _, _, _, _ => rfl
  | .fvar j _, k, n, hlt => by
    unfold Expr.abstract1
    split
    · simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne]; omega
    · rfl
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, n, hlt => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, hasLooseBVar_abstract1_lt idx f k n hlt,
      hasLooseBVar_abstract1_lt idx a k n hlt]
  | .lam t b _, k, n, hlt | .forallE t b _, k, n, hlt => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, hasLooseBVar_abstract1_lt idx t k n hlt,
      hasLooseBVar_abstract1_lt idx b (k + 1) (n + 1) (by omega)]
  | .letE t v b _, k, n, hlt => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, hasLooseBVar_abstract1_lt idx t k n hlt,
      hasLooseBVar_abstract1_lt idx v k n hlt,
      hasLooseBVar_abstract1_lt idx b (k + 1) (n + 1) (by omega)]
  | .proj _ _ e, k, n, hlt => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, hasLooseBVar_abstract1_lt idx e k n hlt]

theorem noFvarIn_of_abstract1_noLoose (idx : Nat) :
    ∀ (e : Expr md) (k : Nat),
      (e.abstract1 idx k).hasLooseBVar k = false → e.noFvarIn idx (idx + 1) = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar j _, k, h => by
    unfold Expr.abstract1 at h
    by_cases hj : j = idx
    · simp [hj, Expr.hasLooseBVar] at h
    · simp only [Expr.noFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Nat.not_le, Nat.not_lt]
      omega
  | .app f a, k, h => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.noFvarIn, Bool.and_eq_true]
    exact ⟨noFvarIn_of_abstract1_noLoose idx f k h.1, noFvarIn_of_abstract1_noLoose idx a k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.noFvarIn, Bool.and_eq_true]
    exact ⟨noFvarIn_of_abstract1_noLoose idx t k h.1,
      noFvarIn_of_abstract1_noLoose idx b (k + 1) h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.abstract1, Expr.hasLooseBVar, Bool.or_eq_false_iff] at h
    simp only [Expr.noFvarIn, Bool.and_eq_true]
    exact ⟨⟨noFvarIn_of_abstract1_noLoose idx t k h.1.1,
      noFvarIn_of_abstract1_noLoose idx v k h.1.2⟩,
      noFvarIn_of_abstract1_noLoose idx b (k + 1) h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.abstract1, Expr.hasLooseBVar] at h
    exact noFvarIn_of_abstract1_noLoose idx e k h

theorem stripPis_abstract1 (idx : Nat) :
    ∀ (n k : Nat) {e body : Expr md} {bs : List (Expr md × BinderMeta)},
      e.stripPis n = some (bs, body) →
      ∃ bs', (e.abstract1 idx k).stripPis n = some (bs', body.abstract1 idx (k + n))
  | 0, k, e, body, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simp [Expr.stripPis]⟩
  | n + 1, k, e, body, bs, h => by
    cases e with
    | forallE dom bd bm =>
      simp only [Expr.stripPis] at h
      cases hst : bd.stripPis n with
      | none => simp [hst] at h
      | some q =>
        obtain ⟨bsq, bodyq⟩ := q
        simp only [hst, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        obtain ⟨bs', hrec⟩ := stripPis_abstract1 idx n (k + 1) hst
        rw [show k + 1 + n = k + (n + 1) by omega] at hrec
        exact ⟨(dom.abstract1 idx k, bm) :: bs', by
          simp only [Expr.abstract1, Expr.stripPis, hrec, Option.map_some]⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
    | proj _ _ _ => simp [Expr.stripPis] at h

theorem closeTelescope_stripPis_succ :
    ∀ (j : Nat) (nds : List (Expr md × BinderMeta)) (base : Nat) (cur : Expr md),
      j < nds.length →
      ∃ bs rest,
        (closeTelescope nds base cur).stripPis (j + 1) = some (bs, rest) ∧
        rest.hasLooseBVar 0 =
          ((closeTelescope (nds.drop (j + 1)) (base + j + 1) cur).abstract1 (base + j) 0).hasLooseBVar 0
  | 0, (d, mb) :: restNds, base, cur, _ => by
    refine ⟨[(d, mb)], (closeTelescope restNds (base + 1) cur).abstract1 base 0, ?_, rfl⟩
    simp [closeTelescope, Expr.stripPis]
  | j + 1, (d, mb) :: restNds, base, cur, hlt => by
    have hlt' : j < restNds.length := by simp at hlt; omega
    obtain ⟨bs, rest, hst, hbv⟩ := closeTelescope_stripPis_succ j restNds (base + 1) cur hlt'
    obtain ⟨bs', hst'⟩ := stripPis_abstract1 base (j + 1) 0 hst
    refine ⟨(d, mb) :: bs', rest.abstract1 base (0 + (j + 1)), ?_, ?_⟩
    · simp only [closeTelescope, Expr.stripPis, hst', Option.map_some]
    · rw [hasLooseBVar_abstract1_lt base rest (0 + (j + 1)) 0 (by omega), hbv]
      simp only [List.drop_succ_cons]
      rw [show base + 1 + j + 1 = base + (j + 1) + 1 by omega,
        show base + 1 + j = base + (j + 1) by omega]

theorem closeTelescope_noFvarIn_extract {lo hi : Nat} :
    ∀ (nds : List (Expr md × BinderMeta)) (base : Nat) (cur : Expr md),
      hi ≤ base →
      (closeTelescope nds base cur).noFvarIn lo hi = true →
      (∀ b ∈ nds, b.1.noFvarIn lo hi = true) ∧ cur.noFvarIn lo hi = true
  | [], _, cur, _, h => ⟨(fun _ hm => nomatch hm), h⟩
  | (d, mb) :: rest, base, cur, hle, h => by
    simp only [closeTelescope, Expr.noFvarIn, Bool.and_eq_true] at h
    have hrest := noFvarIn_of_abstract1_out (Or.inr hle) (closeTelescope rest (base + 1) cur) 0 h.2
    obtain ⟨h1, h2⟩ := closeTelescope_noFvarIn_extract rest (base + 1) cur (by omega) hrest
    refine ⟨fun b hb => ?_, h2⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h.1
    · exact h1 b hb'

theorem noFvarIn_mkAppN_head {lo hi : Nat} :
    ∀ {g : Expr md} {ys : List (Expr md)},
      (Expr.mkAppN g ys).noFvarIn lo hi = true → g.noFvarIn lo hi = true
  | _, [], h => h
  | g, y :: ys, h => by
    have h1 := noFvarIn_mkAppN_head (g := .app g y) (ys := ys) h
    simp only [Expr.noFvarIn, Bool.and_eq_true] at h1
    exact h1.1

theorem noFvarIn_mkAppN_args {lo hi : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      (Expr.mkAppN f args).noFvarIn lo hi = true → ∀ a ∈ args, a.noFvarIn lo hi = true
  | _, [], _, _, ha => nomatch ha
  | f, a :: as, h, x, hx => by
    have hrest := noFvarIn_mkAppN_args (f := .app f a) (args := as) h
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h1 := noFvarIn_mkAppN_head (g := .app f x) (ys := as) h
      simp only [Expr.noFvarIn, Bool.and_eq_true] at h1
      exact h1.2
    · exact hrest x hx'

/-- **U4 from the executed `structUsedLater` scan**: a field `j` that no later
normal form uses leaves the later carried domains and the residual free of
`fvar (base + j)`. -/
theorem u4_of_structUsedLater_false {nds : List (Expr md × BinderMeta)}
    {base j : Nat} {cur : Expr md} (hj : j < nds.length)
    (h : structUsedLater (closeTelescope nds base cur) 0 j = false) :
    (∀ b ∈ nds.drop (j + 1), b.1.noFvarIn (base + j) (base + j + 1) = true) ∧
      cur.noFvarIn (base + j) (base + j + 1) = true := by
  obtain ⟨bs, rest, hst, hbv⟩ := closeTelescope_stripPis_succ j nds base cur hj
  unfold structUsedLater at h
  simp only [Nat.zero_add, hst, Expr.hasLooseBVarB_eq] at h
  rw [hbv] at h
  have hnf := noFvarIn_of_abstract1_noLoose (base + j)
    (closeTelescope (nds.drop (j + 1)) (base + j + 1) cur) 0 h
  exact closeTelescope_noFvarIn_extract (nds.drop (j + 1)) (base + j + 1) cur (by omega) hnf

/-! ## Section 3: canonical indexed environments -/

theorem consBlockRecsBareF_mkFEnv (p : BlockShape md) :
    ∀ (k : Nat) (xs : List (ConstantVal md × Nat)) (env : Env md),
      consBlockRecsBareF p k xs (mkFEnv env) = mkFEnv (consBlockRecsBare p k xs env)
  | _, [], _ => rfl
  | k, (cv, _) :: rest, env => by
    simp only [consBlockRecsBareF, consBlockRecsBare]
    rw [push_mkFEnv]
    exact consBlockRecsBareF_mkFEnv p (k + 1) rest _

/-! ## Section 4: shared stage inversions -/

section Inv

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

theorem checkConstantVal_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {cv cvA : ConstantVal md} (h : checkConstantVal ops env cv = X.ok cvA) :
    ConstantValCheckJ J env cv cvA ∧ cvA.type.hasFvar = false := by
  unfold checkConstantVal at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · simp only [hdup, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hdup, ↓reduceIte] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · simp only [hres, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hres, ↓reduceIte] at h
  by_cases hpsh : cv.name.isProjFnShape = true
  · simp only [hpsh, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hpsh, ↓reduceIte] at h
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp only [hnd, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hnd, ↓reduceIte] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp only [hlb, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hlb, ↓reduceIte] at h
  by_cases hfv : cv.type.hasFvar = true
  · simp only [hfv, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hfv, ↓reduceIte] at h
  obtain ⟨type', hann, h⟩ := X.bind_ok h
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => simp only [hlp, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hlp, ↓reduceIte] at h
  obtain ⟨_, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
  by_cases hcr : type'.constsResolve env = true
  case neg => simp only [hcr, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hcr, ↓reduceIte] at h
  obtain ⟨stype, hinf, h⟩ := X.bind_ok h
  obtain ⟨u, hsort, h⟩ := X.bind_ok h
  obtain rfl := X.pure_ok h
  have hfvF : cv.type.hasFvar = false := not_eq_true_eq_false hfv
  exact ⟨⟨type', ⟨hnone, not_eq_true_eq_false hres, not_eq_true_eq_false hpsh, hnd, hlb, hfvF,
    hO.annot env 0 cv.type type' hP hann, hlp2, hcr, stype, u,
    hO.infer env 0 type' stype hP hinf, hO.sort env 0 stype u hP hsort⟩, rfl⟩,
    hO.annotClosed env cv.type type' hP hann hfvF⟩

theorem checkConstantValF_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {cv cvA : ConstantVal md} (h : checkConstantValF ops (mkFEnv env) cv = X.ok cvA) :
    ConstantValCheckJ J env cv cvA ∧ cvA.type.hasFvar = false := by
  unfold checkConstantValF at h
  simp only [mkFEnv_find?_fun, mkFEnv_env, constsResolveF_eq] at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · simp only [hdup, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hdup, ↓reduceIte] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · simp only [hres, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hres, ↓reduceIte] at h
  by_cases hpsh : cv.name.isProjFnShape = true
  · simp only [hpsh, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hpsh, ↓reduceIte] at h
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp only [hnd, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hnd, ↓reduceIte] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp only [hlb, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hlb, ↓reduceIte] at h
  by_cases hfv : cv.type.hasFvar = true
  · simp only [hfv, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hfv, ↓reduceIte] at h
  obtain ⟨type', hann, h⟩ := X.bind_ok h
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => simp only [hlp, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hlp, ↓reduceIte] at h
  obtain ⟨_, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
  by_cases hcr : type'.constsResolve env = true
  case neg => simp only [hcr, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hcr, ↓reduceIte] at h
  obtain ⟨stype, hinf, h⟩ := X.bind_ok h
  obtain ⟨u, hsort, h⟩ := X.bind_ok h
  obtain rfl := X.pure_ok h
  have hfvF : cv.type.hasFvar = false := not_eq_true_eq_false hfv
  exact ⟨⟨type', ⟨hnone, not_eq_true_eq_false hres, not_eq_true_eq_false hpsh, hnd, hlb, hfvF,
    hO.annot env 0 cv.type type' hP hann, hlp2, hcr, stype, u,
    hO.infer env 0 type' stype hP hinf, hO.sort env 0 stype u hP hsort⟩, rfl⟩,
    hO.annotClosed env cv.type type' hP hann hfvF⟩

theorem checkStructDomsAt_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {off : Nat} {fvs doms : List (Expr md)} :
    ∀ {n : Nat}, checkStructDomsAt ops env off fvs doms n = X.ok () →
      StructDomsJ J env off fvs doms n
  | 0, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h => by
    unfold checkStructDomsAt at h
    obtain ⟨a, ha, h⟩ := X.bind_ok h
    have ha' := X.unwrapOr_ok ha
    obtain ⟨b, hb, h⟩ := X.bind_ok h
    have hb' := X.unwrapOr_ok hb
    obtain ⟨ok, hde, h⟩ := X.bind_ok h
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
    | true =>
      simp only [↓reduceIte] at h
      have hrest := checkStructDomsAt_inv hO hP h
      intro i hi
      by_cases hij : i < j
      · exact hrest i hij
      · obtain rfl : i = j := by omega
        exact ⟨a, b, ha', hb', hO.defeq env (off + i) a.fvarTypeD b hP hde⟩

theorem checkBlockDomsAt_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {off : Nat} {fvs doms : List (Expr md)} :
    ∀ {n : Nat}, checkBlockDomsAt ops env off fvs doms n = X.ok () →
      StructDomsJ J env off fvs doms n
  | 0, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h => by
    unfold checkBlockDomsAt at h
    obtain ⟨a, ha, h⟩ := X.bind_ok h
    have ha' := X.unwrapOr_ok ha
    obtain ⟨b, hb, h⟩ := X.bind_ok h
    have hb' := X.unwrapOr_ok hb
    obtain ⟨ok, hde, h⟩ := X.bind_ok h
    cases ok with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
    | true =>
      simp only [↓reduceIte] at h
      have hrest := checkBlockDomsAt_inv hO hP h
      intro i hi
      by_cases hij : i < j
      · exact hrest i hij
      · obtain rfl : i = j := by omega
        exact ⟨a, b, ha', hb', hO.defeq env (off + i) a.fvarTypeD b hP hde⟩

theorem checkBlockFieldSorts_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {isProp : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} :
    ∀ {n : Nat} {sorts : List Level} {sub : Bool},
      checkBlockFieldSorts ops env isProp s nP fvs idxArgs n = X.ok (sorts, sub) →
      BlockFieldSortsJ J env isProp s nP fvs idxArgs n sorts sub
  | 0, sorts, sub, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.pure_ok h)
    exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, sorts, sub, h => by
    unfold checkBlockFieldSorts at h
    obtain ⟨fv, hfv, h⟩ := X.bind_ok h
    have hfv' := X.unwrapOr_ok hfv
    obtain ⟨ty, hty, h⟩ := X.bind_ok h
    obtain ⟨u, hu, h⟩ := X.bind_ok h
    have hstep : (isProp = false → ∀ φ, Level.eval φ u ≤ Level.eval φ s) ∧
        (checkBlockFieldSorts ops env isProp s nP fvs idxArgs j >>= fun x =>
          pure (x.1 ++ [u], x.2 && (u.isZero || idxArgs.contains fv))) = X.ok (sorts, sub) := by
      cases isProp with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨(fun hf => nomatch hf), h⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at h
        obtain ⟨ok, hleq, h⟩ := X.bind_ok h
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
        | true =>
          simp only [↓reduceIte] at h
          exact ⟨fun _ => hO.leq u s hleq, h⟩
    obtain ⟨hle, h⟩ := hstep
    obtain ⟨⟨rest, restSub⟩, hrest, h⟩ := X.bind_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.pure_ok h)
    have hih := checkBlockFieldSorts_inv hO hP hrest
    refine ⟨by simp [hih.1], fun i hi => ?_⟩
    by_cases hij : i < j
    · obtain ⟨fv', ty', u', h1, h2, h3, h4, h5, h6⟩ := hih.2 i hij
      refine ⟨fv', ty', u', h1, ?_, h3, h4, h5, fun hs => h6 (Bool.and_eq_true _ _ |>.mp hs).1⟩
      rw [List.getElem?_append_left (by rw [hih.1]; exact hij)]
      exact h2
    · obtain rfl : i = j := by omega
      refine ⟨fv, ty, u, hfv', ?_, hO.infer env (nP + i) fv.fvarTypeD ty hP hty,
        hO.sort env (nP + i) ty u hP hu, hle, fun hs => ?_⟩
      · rw [List.getElem?_append_right (Nat.le_of_eq hih.1)]
        simp [hih.1]
      · exact Bool.or_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hs).2

theorem checkStructFieldSortsI_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} :
    ∀ {n : Nat} {sorts : List Level},
      checkStructFieldSortsI ops env true false s nP fvs idxArgs n = X.ok sorts →
      FieldSortsJ J env true false s nP fvs idxArgs n sorts
  | 0, sorts, h => by
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, sorts, h => by
    unfold checkStructFieldSortsI at h
    obtain ⟨fv, hfv, h⟩ := X.bind_ok h
    have hfv' := X.unwrapOr_ok hfv
    obtain ⟨ty, hty, h⟩ := X.bind_ok h
    obtain ⟨u, hu, h⟩ := X.bind_ok h
    simp only [Bool.not_true, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    have hih := checkStructFieldSortsI_inv hO hP hrest
    refine ⟨by simp [hih.1], fun i hi => ?_⟩
    by_cases hij : i < j
    · obtain ⟨fv', ty', u', h1, h2, h3, h4, h5, h6⟩ := hih.2 i hij
      refine ⟨fv', ty', u', h1, ?_, h3, h4, h5, h6⟩
      rw [List.getElem?_append_left (by rw [hih.1]; exact hij)]
      exact h2
    · obtain rfl : i = j := by omega
      refine ⟨fv, ty, u, hfv', ?_, hO.infer env (nP + i) fv.fvarTypeD ty hP hty,
        hO.sort env (nP + i) ty u hP hu, (fun hf => nomatch hf), (fun _ hf => nomatch hf)⟩
      rw [List.getElem?_append_right (Nat.le_of_eq hih.1)]
      simp [hih.1]

theorem checkStructFieldSortsI_inv_false (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {isProp : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} :
    ∀ {n : Nat} {sorts : List Level},
      checkStructFieldSortsI ops env isProp false s nP fvs idxArgs n = X.ok sorts →
      BlockFieldSortsJ J env isProp s nP fvs idxArgs n sorts false
  | 0, sorts, h => by
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1, sorts, h => by
    unfold checkStructFieldSortsI at h
    obtain ⟨fv, hfv, h⟩ := X.bind_ok h
    have hfv' := X.unwrapOr_ok hfv
    obtain ⟨ty, hty, h⟩ := X.bind_ok h
    obtain ⟨u, hu, h⟩ := X.bind_ok h
    have hstep : (isProp = false → ∀ φ, Level.eval φ u ≤ Level.eval φ s) ∧
        (checkStructFieldSortsI ops env isProp false s nP fvs idxArgs j >>= fun rest =>
          pure (rest ++ [u])) = X.ok sorts := by
      cases isProp with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨(fun hf => nomatch hf), h⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at h
        obtain ⟨ok, hleq, h⟩ := X.bind_ok h
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
        | true =>
          simp only [↓reduceIte] at h
          exact ⟨fun _ => hO.leq u s hleq, h⟩
    obtain ⟨hle, h⟩ := hstep
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    have hih := checkStructFieldSortsI_inv_false hO hP hrest
    refine ⟨by simp [hih.1], fun i hi => ?_⟩
    by_cases hij : i < j
    · obtain ⟨fv', ty', u', h1, h2, h3, h4, h5, h6⟩ := hih.2 i hij
      refine ⟨fv', ty', u', h1, ?_, h3, h4, h5, h6⟩
      rw [List.getElem?_append_left (by rw [hih.1]; exact hij)]
      exact h2
    · obtain rfl : i = j := by omega
      refine ⟨fv, ty, u, hfv', ?_, hO.infer env (nP + i) fv.fvarTypeD ty hP hty,
        hO.sort env (nP + i) ty u hP hu, hle, fun hf => nomatch hf⟩
      rw [List.getElem?_append_right (Nat.le_of_eq hih.1)]
      simp [hih.1]

end Inv

end Ix.Kernel.BlockRun
