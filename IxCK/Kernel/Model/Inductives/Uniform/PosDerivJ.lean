module

public import IxCK.Kernel.Model.Inductives.Uniform.WhnfJudge
public import IxCK.Kernel.Model.Inductives.Uniform.HoleAcc
public import IxCK.Kernel.Model.Inductives.Uniform.TeleAcc
public import IxCK.Kernel.Model.Inductives.Uniform.FieldsEqOn
public import IxCK.Kernel.Model.Inductives.Uniform.LfpClause
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves

@[expose] public section

/-!
# Rules-tier positivity derivations (`PosDJ`), carried normal forms, and member-freeness (D13 §1–§2, §7.3)

At IxCK's rules tier (`rulesJW` / `rulesJNDW`), `Rules.Red` has extra constructors
(`eqProof`, `defEqClosed`, `deltaThm`, `appArg`, etc.) so reduction is neither
deterministic nor unconditionally member-free (`D13 §0, §1.3`).

This module implements the `D13 §1.3` relation-level solution cleanly:
1. **Executed syntactic scans** (`exprMemberFree`, `exprNoFvarIn`): cheap boolean
   scans checked once per carried normal form, replacing the 1,508-line fuel
   induction `NfMemberFree.lean`.
2. **Carried normal-form derivations** (`PosFieldD`, `PosTeleD`) parameterized
   over ANY `J : JudgementsW md`: each rule carries the exact reduct / normal
   form `nf` together with its `J.whnf` derivation and syntactic scans, so
   consumers never equate two independent `whnf` runs (`D13 §1.3` item 2).
3. **Semantic reading & accessibility theorems** (`posFieldD_redJ`, `posFieldD_accJ`,
   `posTeleD_redJ`, `posTeleD_fitAccJ`): proved over ANY `JudgeSoundW J m` using
   `hJ.whnf` (= `RedSem`, which delivers frame preservation, `LeavesSub`, reduct
   readability, grading, and `interp` equality in one step — closing `D13 §1.3`
   item 3 without unconditional `whnf_WScoped`).
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  BinderMeta)

universe w

/-! ## Executed syntactic scans (D13 §1.3 item 1) -/

/-- Cheap executable check: `e` mentions no constant or projection structure key
in `names`. Replaces the `NfMemberFree` fuel induction at the rules tier. -/
def exprMemberFree (names : List (Key md)) : Expr md → Bool
  | .bvar _ => true
  | .sort _ => true
  | .fvar _ _ => true
  | .const n _ => !names.contains n
  | .app f a => exprMemberFree names f && exprMemberFree names a
  | .lam ty body _ => exprMemberFree names ty && exprMemberFree names body
  | .forallE ty body _ => exprMemberFree names ty && exprMemberFree names body
  | .letE ty v b _ => exprMemberFree names ty && exprMemberFree names v && exprMemberFree names b
  | .proj sn _ e => !names.contains sn && exprMemberFree names e
  | .lit _ => true

/-- Cheap executable check: `e` contains no `.fvar idx _` with `lo ≤ idx < hi`
(used to certify hole-freeness and U4 non-use of non-ordinary fields). -/
def exprNoFvarIn (lo hi : Nat) : Expr md → Bool
  | .bvar _ => true
  | .sort _ => true
  | .fvar idx _ => !(lo ≤ idx && idx < hi)
  | .const _ _ => true
  | .app f a => exprNoFvarIn lo hi f && exprNoFvarIn lo hi a
  | .lam ty body _ => exprNoFvarIn lo hi ty && exprNoFvarIn lo hi body
  | .forallE ty body _ => exprNoFvarIn lo hi ty && exprNoFvarIn lo hi body
  | .letE ty v b _ => exprNoFvarIn lo hi ty && exprNoFvarIn lo hi v && exprNoFvarIn lo hi b
  | .proj _ _ e => exprNoFvarIn lo hi e
  | .lit _ => true

theorem exprNoFvarIn_instantiate1 {lo hi : Nat} :
    ∀ (e v : Expr md) (k : Nat),
      exprNoFvarIn lo hi e = true → exprNoFvarIn lo hi v = true →
      exprNoFvarIn lo hi (e.instantiate1 v k) = true
  | .bvar i, v, k, _, hv => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .sort _, _, _, _, _ => rfl
  | .fvar _ _, _, _, he, _ => he
  | .const _ _, _, _, _, _ => rfl
  | .app f a, v, k, he, hv => by
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_instantiate1 f v k he.1 hv, exprNoFvarIn_instantiate1 a v k he.2 hv⟩
  | .lam ty b _, v, k, he, hv => by
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_instantiate1 ty v k he.1 hv,
      exprNoFvarIn_instantiate1 b v (k + 1) he.2 hv⟩
  | .forallE ty b _, v, k, he, hv => by
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_instantiate1 ty v k he.1 hv,
      exprNoFvarIn_instantiate1 b v (k + 1) he.2 hv⟩
  | .letE ty val b _, v, k, he, hv => by
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprNoFvarIn_instantiate1 ty v k he.1.1 hv,
      exprNoFvarIn_instantiate1 val v k he.1.2 hv⟩,
      exprNoFvarIn_instantiate1 b v (k + 1) he.2 hv⟩
  | .proj _ _ e, v, k, he, hv => exprNoFvarIn_instantiate1 e v k he hv
  | .lit _, _, _, _, _ => rfl

theorem exprNoFvarIn_abstract1 {lo hi : Nat} (idx : Nat) :
    ∀ (e : Expr md) (k : Nat),
      exprNoFvarIn lo hi e = true → exprNoFvarIn lo hi (e.abstract1 idx k) = true
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .fvar j _, k, he => by
    unfold Expr.abstract1
    split
    · rfl
    · exact he
  | .const _ _, _, _ => rfl
  | .app f a, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_abstract1 idx f k he.1, exprNoFvarIn_abstract1 idx a k he.2⟩
  | .lam ty b _, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_abstract1 idx ty k he.1, exprNoFvarIn_abstract1 idx b (k + 1) he.2⟩
  | .forallE ty b _, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_abstract1 idx ty k he.1, exprNoFvarIn_abstract1 idx b (k + 1) he.2⟩
  | .letE ty val b _, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprNoFvarIn_abstract1 idx ty k he.1.1, exprNoFvarIn_abstract1 idx val k he.1.2⟩,
      exprNoFvarIn_abstract1 idx b (k + 1) he.2⟩
  | .proj _ _ e, k, he => exprNoFvarIn_abstract1 idx e k he
  | .lit _, _, _ => rfl

theorem exprNoFvarIn_of_abstract1_lt {lo hi idx : Nat} (hhi : hi ≤ idx) :
    ∀ (e : Expr md) (k : Nat),
      exprNoFvarIn lo hi (e.abstract1 idx k) = true → exprNoFvarIn lo hi e = true
  | .bvar _, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .lit _, _, _ => rfl
  | .fvar j _, k, he => by
    unfold Expr.abstract1 at he
    split at he
    · rename_i hj
      simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      right; omega
    · exact he
  | .app f a, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_of_abstract1_lt hhi f k he.1, exprNoFvarIn_of_abstract1_lt hhi a k he.2⟩
  | .lam ty b _, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_of_abstract1_lt hhi ty k he.1, exprNoFvarIn_of_abstract1_lt hhi b (k + 1) he.2⟩
  | .forallE ty b _, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_of_abstract1_lt hhi ty k he.1, exprNoFvarIn_of_abstract1_lt hhi b (k + 1) he.2⟩
  | .letE ty val b _, k, he => by
    simp only [Expr.abstract1, exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprNoFvarIn_of_abstract1_lt hhi ty k he.1.1, exprNoFvarIn_of_abstract1_lt hhi val k he.1.2⟩,
      exprNoFvarIn_of_abstract1_lt hhi b (k + 1) he.2⟩
  | .proj _ _ e, k, he => exprNoFvarIn_of_abstract1_lt hhi e k he

theorem exprNoFvarIn_mono {lo lo' hi hi' : Nat} (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    ∀ (e : Expr md), exprNoFvarIn lo hi e = true → exprNoFvarIn lo' hi' e = true
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .fvar idx _, he => by
    simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at he ⊢
    omega
  | .const _ _, _ => rfl
  | .app f a, he => by
    simp only [exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_mono hlo hhi f he.1, exprNoFvarIn_mono hlo hhi a he.2⟩
  | .lam ty b _, he => by
    simp only [exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_mono hlo hhi ty he.1, exprNoFvarIn_mono hlo hhi b he.2⟩
  | .forallE ty b _, he => by
    simp only [exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoFvarIn_mono hlo hhi ty he.1, exprNoFvarIn_mono hlo hhi b he.2⟩
  | .letE ty val b _, he => by
    simp only [exprNoFvarIn, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprNoFvarIn_mono hlo hhi ty he.1.1, exprNoFvarIn_mono hlo hhi val he.1.2⟩,
      exprNoFvarIn_mono hlo hhi b he.2⟩
  | .proj _ _ e, he => exprNoFvarIn_mono hlo hhi e he
  | .lit _, _ => rfl

/-! ## Syntactic scans ⇒ `NoBVar` and `denoteMeta` invariance -/

section ScanSem

variable {V : Type w} [SetTheory V]

private theorem noBVar_of_closed {e : AnnotTerm} {P : Nat → Prop} (hcl : Term.Closed e.erase) :
    NoBVar P e :=
  NoBVar_of_bvarsBelow (k := 0) hcl fun _ _ => Nat.zero_le _

/-- Pointwise introduction for `NoBVar`. -/
theorem noBVar_of_pointwise :
    ∀ {e : AnnotTerm} {P : Nat → Prop},
      (∀ b, P b → NoBVar (fun j => j = b) e) → NoBVar P e := by
  intro e
  induction e with
  | bvar i => intro P h hp; exact h i hp rfl
  | sort _ | const _ _ | prf => intro _ _; trivial
  | app f a ihf iha =>
    intro P h
    exact ⟨ihf fun b hb => (h b hb).1, iha fun b hb => (h b hb).2⟩
  | lam _ A B ihA ihB =>
    intro P h
    refine ⟨ihA fun b hb => (h b hb).1, ihB fun k hk => ?_⟩
    cases k with
    | zero => exact hk.elim
    | succ b => exact NoBVar.mono (fun j hj => by subst hj; rfl) (h b hk).2
  | pi _ _ A B ihA ihB =>
    intro P h
    refine ⟨ihA fun b hb => (h b hb).1, ihB fun k hk => ?_⟩
    cases k with
    | zero => exact hk.elim
    | succ b => exact NoBVar.mono (fun j hj => by subst hj; rfl) (h b hk).2
  | eqE a b iha ihb =>
    intro P h
    exact ⟨iha fun k hk => (h k hk).1, ihb fun k hk => (h k hk).2⟩
  | fst e ihe => intro P h; exact ihe h
  | snd e ihe => intro P h; exact ihe h
  | chain g e ihg ihe =>
    intro P h
    exact ⟨fun m => ihg m fun b hb => (h b hb).1 m, ihe fun b hb => (h b hb).2⟩
  | bgraph _ f ihf => intro P h; exact ihf h

private theorem noBVar_projAV {P : Nat → Prop} :
    ∀ (k : Nat) {e : AnnotTerm}, NoBVar P e → NoBVar P (projAV k e)
  | 0, _, h => h
  | k + 1, _, h => noBVar_projAV k h

private theorem noBVar_natLitAV {z s : AnnotTerm} {P : Nat → Prop}
    (hz : NoBVar P z) (hs : NoBVar P s) : ∀ n, NoBVar P (natLitAV z s n)
  | 0 => hz
  | n + 1 => ⟨hs, noBVar_natLitAV hz hs n⟩

private theorem noBVar_charListAV {nl cn ch z s : AnnotTerm} {P : Nat → Prop}
    (hnl : NoBVar P nl) (hcn : NoBVar P cn) (hch : NoBVar P ch)
    (hz : NoBVar P z) (hs : NoBVar P s) : ∀ cs, NoBVar P (charListAV nl cn ch z s cs)
  | [] => hnl
  | c :: cs => ⟨⟨hcn, ⟨hch, noBVar_natLitAV hz hs c.toNat⟩⟩,
      noBVar_charListAV hnl hcn hch hz hs cs⟩

/-- **Bridge from `exprNoFvarIn` to `NoBVar`**: if `e` has no free variable in
`[lo, hi)` (where `hi ≤ d`) and `e` is `WScoped d`, then its `denoteMeta`
reading mentions no de Bruijn variable in `[d - hi, d - lo)`. -/
theorem denoteMeta_noBVar_of_noFvarIn {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ).erase) {env : Env md} {φ : LevelParam → Nat}
    {d lo hi : Nat} {e : Expr md} {ea : AnnotTerm}
    (hhd : hi ≤ d)
    (hden : denoteMeta acval env φ d e = some ea)
    (hws : Expr.WScoped d e)
    (hnf : exprNoFvarIn lo hi e = true) :
    NoBVar (fun b => d - hi ≤ b ∧ b < d - lo) ea :=
  match e, d, ea, hhd, hden, hws, hnf with
  | .bvar _, _, _, _, hden, _, _ => by simp [denoteMeta] at hden
  | .sort _, _, _, _, hden, _, _ => by rw [denoteMeta_sort] at hden; cases hden; trivial
  | .fvar idx ty, d, ea, hhd, hden, hws, hnf => by
    rw [denoteMeta_fvar] at hden
    cases hden
    simp only [NoBVar]
    simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hnf
    have hlt : idx < d := (by simpa only [Expr.WScoped] using hws : idx < d ∧ _).1
    rintro ⟨h1, h2⟩
    omega
  | .const n us, _, _, _, hden, _, _ => by
    simp only [denoteMeta] at hden
    cases hf : env.find? n with
    | none => simp [hf] at hden
    | some ci =>
      simp only [hf] at hden
      split at hden
      · cases hden; exact noBVar_of_closed (hcl n _)
      · exact nomatch hden
  | .app f a, d, ea, hhd, hden, hws, hnf => by
    obtain ⟨fa, aa, hf, ha, rfl⟩ := denoteMeta_app_inv hden
    simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
    have hws' : Expr.WScoped d f ∧ Expr.WScoped d a := by simpa only [Expr.WScoped] using hws
    exact ⟨denoteMeta_noBVar_of_noFvarIn hcl hhd hf hws'.1 hnf.1,
      denoteMeta_noBVar_of_noFvarIn hcl hhd ha hws'.2 hnf.2⟩
  | .lam ty body mb, d, ea, hhd, hden, hws, hnf => by
    obtain ⟨ta, ba, hty, hbd, rfl⟩ := denoteMeta_lam_inv hden
    simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
    have hws' : Expr.WScoped d ty ∧ Expr.WScoped d body := by simpa only [Expr.WScoped] using hws
    have hta := denoteMeta_noBVar_of_noFvarIn hcl hhd hty hws'.1 hnf.1
    have hfv : exprNoFvarIn lo hi (.fvar d ty : Expr md) = true := by
      simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      right; omega
    have hba := denoteMeta_noBVar_of_noFvarIn hcl (by omega) hbd
      (hws'.1.instantiate1 0 hws'.2) (exprNoFvarIn_instantiate1 body _ 0 hnf.2 hfv)
    refine ⟨hta, NoBVar.mono (fun b hb => ?_) hba⟩
    cases b with
    | zero => exact hb.elim
    | succ b =>
      obtain ⟨h1, h2⟩ := hb
      exact ⟨by omega, by omega⟩
  | .forallE ty body mb, d, ea, hhd, hden, hws, hnf => by
    obtain ⟨ta, ba, hty, hbd, rfl⟩ := denoteMeta_forallE_inv hden
    simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
    have hws' : Expr.WScoped d ty ∧ Expr.WScoped d body := by simpa only [Expr.WScoped] using hws
    have hta := denoteMeta_noBVar_of_noFvarIn hcl hhd hty hws'.1 hnf.1
    have hfv : exprNoFvarIn lo hi (.fvar d ty : Expr md) = true := by
      simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      right; omega
    have hba := denoteMeta_noBVar_of_noFvarIn hcl (by omega) hbd
      (hws'.1.instantiate1 0 hws'.2) (exprNoFvarIn_instantiate1 body _ 0 hnf.2 hfv)
    refine ⟨hta, NoBVar.mono (fun b hb => ?_) hba⟩
    cases b with
    | zero => exact hb.elim
    | succ b =>
      obtain ⟨h1, h2⟩ := hb
      exact ⟨by omega, by omega⟩
  | .letE _ _ _ _, _, _, _, hden, _, _ => by simp [denoteMeta] at hden
  | .proj sn i e', d, ea, hhd, hden, hws, hnf => by
    rw [denoteMeta] at hden
    cases hde : denoteMeta acval env φ d e' with
    | none => simp [hde] at hden
    | some ea' =>
      simp only [hde] at hden
      have hws' : Expr.WScoped d e' := by simpa only [Expr.WScoped] using hws
      have hea' := denoteMeta_noBVar_of_noFvarIn hcl hhd hde hws' hnf
      cases hf : env.findProj? sn i with
      | none =>
        simp only [hf] at hden
        cases i with
        | zero => cases hden; exact hea'
        | succ i => cases i with
          | zero => cases hden; exact hea'
          | succ _ => simp [AnnotTerm.projPair?] at hden
      | some entry =>
        simp only [hf, projNodeAV?] at hden
        split at hden
        · cases hden; exact noBVar_projAV _ hea'
        · split at hden
          · cases hden
            exact And.intro (fun _ => noBVar_of_closed (hcl _ _)) hea'
          · exact nomatch hden
  | .lit l, _, _, _, hden, _, _ => by
    cases l with
    | natVal n =>
      rw [denoteMeta] at hden
      split at hden
      · cases hden
        exact noBVar_natLitAV (noBVar_of_closed (hcl _ _)) (noBVar_of_closed (hcl _ _)) n
      · exact nomatch hden
    | strVal s =>
      rw [denoteMeta] at hden
      split at hden
      · cases hden
        exact And.intro (noBVar_of_closed (hcl _ _))
          (noBVar_charListAV
            (nl := .app _ _) (cn := .app _ _)
            (And.intro (noBVar_of_closed (hcl _ _)) (noBVar_of_closed (hcl _ _)))
            (And.intro (noBVar_of_closed (hcl _ _)) (noBVar_of_closed (hcl _ _)))
            (noBVar_of_closed (hcl _ _))
            (noBVar_of_closed (hcl _ _))
            (noBVar_of_closed (hcl _ _))
            s.toList)
      · exact nomatch hden
termination_by e.sizeB
decreasing_by
  all_goals first
    | (simp [Expr.sizeB]; omega)
    | (rw [Expr.sizeB_instantiate1 _ rfl]; simp [Expr.sizeB]; omega)
    | (simp [Expr.sizeB])

theorem exprMemberFree_instantiate1 {names : List (Key md)} :
    ∀ (e' v : Expr md) (k : Nat),
      exprMemberFree names e' = true → exprMemberFree names v = true →
      exprMemberFree names (e'.instantiate1 v k) = true
  | .bvar _, v, k, _, hv => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .sort _, _, _, he, _ => he
  | .fvar _ _, _, _, he, _ => he
  | .lit _, _, _, he, _ => he
  | .const _ _, _, _, he, _ => he
  | .app f a, v, k, he, hv => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at he ⊢
    exact ⟨exprMemberFree_instantiate1 f v k he.1 hv, exprMemberFree_instantiate1 a v k he.2 hv⟩
  | .lam t b _, v, k, he, hv => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at he ⊢
    exact ⟨exprMemberFree_instantiate1 t v k he.1 hv, exprMemberFree_instantiate1 b v (k + 1) he.2 hv⟩
  | .forallE t b _, v, k, he, hv => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at he ⊢
    exact ⟨exprMemberFree_instantiate1 t v k he.1 hv, exprMemberFree_instantiate1 b v (k + 1) he.2 hv⟩
  | .letE t vl b _, v, k, he, hv => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprMemberFree_instantiate1 t v k he.1.1 hv, exprMemberFree_instantiate1 vl v k he.1.2 hv⟩,
      exprMemberFree_instantiate1 b v (k + 1) he.2 hv⟩
  | .proj _ _ e0, v, k, he, hv => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, exprMemberFree_instantiate1 e0 v k he.2 hv⟩

/-- **Member-freeness invariance of `denoteMeta`**: if `exprMemberFree names e = true`
and two `(acval, env)` pairs agree on every key outside `names` (and agree on
`natLitSupported` / `strLitSupported` and `findProj?` outside `names`), then
`denoteMeta` yields the exact same result on both.
Replaces `NfMemberFree.lean` unconditionally at `rulesJW`/`rulesJNDW`. -/
theorem denoteMeta_congr_of_memberFree {names : List (Key md)}
    {acval₁ acval₂ : Key md → (LevelParam → Nat) → AnnotTerm}
    {env₁ env₂ : Env md} {φ : LevelParam → Nat}
    (hfind : ∀ n, names.contains n = false → env₁.find? n = env₂.find? n)
    (hac : ∀ n, names.contains n = false → acval₁ n = acval₂ n)
    (hproj : ∀ sn i, names.contains sn = false →
      env₁.findProj? sn i = env₂.findProj? sn i ∧
      env₁.find? (projChainKey sn i) = env₂.find? (projChainKey sn i) ∧
      acval₁ (projChainKey sn i) = acval₂ (projChainKey sn i))
    (hnat : natLitSupported env₁ = natLitSupported env₂ ∧
      acval₁ natZeroName = acval₂ natZeroName ∧ acval₁ natSuccName = acval₂ natSuccName)
    (hstr : strLitSupported env₁ = strLitSupported env₂ ∧
      acval₁ stringOfListName = acval₂ stringOfListName ∧
      acval₁ listNilName = acval₂ listNilName ∧
      acval₁ listConsName = acval₂ listConsName ∧
      acval₁ charName = acval₂ charName ∧
      acval₁ charOfNatName = acval₂ charOfNatName ∧
      levelParamsAt env₁ listNilName = levelParamsAt env₂ listNilName ∧
      levelParamsAt env₁ listConsName = levelParamsAt env₂ listConsName)
    {d : Nat} {e : Expr md} (hmf : exprMemberFree names e = true) :
    denoteMeta acval₁ env₁ φ d e = denoteMeta acval₂ env₂ φ d e :=
  match e, d, hmf with
  | .bvar _, _, _ => by simp only [denoteMeta]
  | .sort _, _, _ => by simp only [denoteMeta]
  | .fvar _ _, _, _ => by simp only [denoteMeta]
  | .const n us, _, hmf => by
    simp only [exprMemberFree, Bool.not_eq_true'] at hmf
    simp only [denoteMeta, hfind n hmf, hac n hmf]
  | .app f a, _, hmf => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [denoteMeta,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr hmf.1,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr hmf.2]
  | .lam ty b _, d, hmf => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [denoteMeta,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr hmf.1,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr
        (exprMemberFree_instantiate1 b (.fvar d ty) 0 hmf.2 rfl)]
  | .forallE ty b _, d, hmf => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [denoteMeta,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr hmf.1,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr
        (exprMemberFree_instantiate1 b (.fvar d ty) 0 hmf.2 rfl)]
  | .letE _ _ _ _, _, _ => by simp only [denoteMeta]
  | .proj sn i e', _, hmf => by
    simp only [exprMemberFree, Bool.and_eq_true, Bool.not_eq_true'] at hmf
    obtain ⟨hp1, hp2, hp3⟩ := hproj sn i hmf.1
    simp only [denoteMeta,
      denoteMeta_congr_of_memberFree hfind hac hproj hnat hstr hmf.2,
      hp1, projNodeAV?, hp2, hp3]
  | .lit l, _, _ => by
    cases l with
    | natVal n =>
      simp only [denoteMeta, hnat.1, hnat.2.1, hnat.2.2]
    | strVal s =>
      simp only [denoteMeta, hstr.1, hstr.2.1, hstr.2.2.1, hstr.2.2.2.1,
        hstr.2.2.2.2.1, hstr.2.2.2.2.2.1, hstr.2.2.2.2.2.2.1, hstr.2.2.2.2.2.2.2,
        hnat.2.1, hnat.2.2]
termination_by e.sizeB
decreasing_by
  all_goals first
    | (simp [Expr.sizeB]; omega)
    | (rw [Expr.sizeB_instantiate1 _ rfl]; simp [Expr.sizeB]; omega)
    | (simp [Expr.sizeB])

end ScanSem

/-! ## Rules-tier positivity derivations over `JudgementsW` (`PosFieldD`, `PosTeleD`) -/

/-- Context for a rules-tier positivity derivation of a `k`-member block. -/
structure PosCtx (md : Mode) where
  names : List (Key md)
  nP : Nat
  nIdxs : List Nat

namespace PosCtx

def k (ctx : PosCtx md) : Nat := ctx.names.length
def hi (ctx : PosCtx md) : Nat := ctx.nP + ctx.k

/-- Hole de Bruijn positions at depth `dep ≥ ctx.hi`. -/
def isHolePos (ctx : PosCtx md) (dep b : Nat) : Prop :=
  dep - ctx.hi ≤ b ∧ b < dep - ctx.nP

/-- Admissible occurrence positions `(b, arity)` at depth `dep ≥ ctx.hi`:
`b` is member `m`'s hole de Bruijn index and `arity = ctx.nIdxs.getD m 0`. -/
def holeQ (ctx : PosCtx md) (dep b ar : Nat) : Prop :=
  ∃ m, m < ctx.k ∧ b = dep - 1 - (ctx.nP + m) ∧ ar = ctx.nIdxs.getD m 0

theorem isHolePos_iff_exists {ctx : PosCtx md} {dep b : Nat} (hdep : ctx.hi ≤ dep) :
    ctx.isHolePos dep b ↔ ∃ m, m < ctx.k ∧ b = dep - 1 - (ctx.nP + m) := by
  dsimp only [hi, k] at hdep
  dsimp only [isHolePos, hi, k]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨dep - 1 - b - ctx.nP, by omega, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨by omega, by omega⟩

theorem shiftQ_holeQ {ctx : PosCtx md} {dep : Nat} (hdep : ctx.hi ≤ dep) :
    shiftQ (ctx.holeQ dep) = ctx.holeQ (dep + 1) := by
  funext b ar
  apply propext
  dsimp only [hi, k] at hdep
  cases b with
  | zero =>
    simp only [shiftQ, holeQ, k, false_iff, not_exists]
    intro m ⟨hm, heq, _⟩
    omega
  | succ b =>
    simp only [shiftQ, holeQ, k]
    refine exists_congr fun m => and_congr_right fun hm => and_congr_left fun _ => ?_
    omega

theorem shiftP_isHolePos {ctx : PosCtx md} {dep : Nat} (hdep : ctx.hi ≤ dep) :
    shiftP (ctx.isHolePos dep) = ctx.isHolePos (dep + 1) := by
  funext b
  apply propext
  dsimp only [hi, k] at hdep
  cases b with
  | zero =>
    simp only [shiftP, isHolePos, hi, k, false_iff]
    omega
  | succ b =>
    simp only [shiftP, isHolePos, hi, k]
    omega

end PosCtx

/-- **Rules-tier positivity derivation for a single field** over ANY `J : JudgementsW md`.
Carries the exact normal form `nf` together with its `J.whnf` witness and executed
member-freeness / hole-freeness scans (`D13 §1.3`).

Supports:
* `const`: whnf reduct mentions no member and no hole;
* `pi`: whnf reduct is a `∀` with member-free, hole-free domain and positive body;
* `hole`: whnf reduct is member `m`'s hole applied to `nIdxs[m]` member-free,
  hole-free index arguments;
* `cont`: whnf reduct is a covered previously installed container `C.{us} (ds ++ is)`
  whose concrete instantiation is jointly accessible in the outer holes (abstracted
  cleanly as a pluggable container-accessibility witness `ContAccWitness`). -/
inductive PosFieldD (J : JudgementsW md) (env : Env md) (ctx : PosCtx md) :
    Nat → Expr md → Expr md → Prop where
  | const {dep : Nat} {e w : Expr md} :
      J.whnf env dep e w →
      exprMemberFree ctx.names w = true →
      exprNoFvarIn ctx.nP ctx.hi w = true →
      PosFieldD J env ctx dep e w
  | pi {dep : Nat} {e dom body bodyNf : Expr md} {mb : BinderMeta} :
      J.whnf env dep e (.forallE dom body mb) →
      exprMemberFree ctx.names dom = true →
      exprNoFvarIn ctx.nP ctx.hi dom = true →
      PosFieldD J env ctx (dep + 1) (body.instantiate1 (.fvar dep dom)) bodyNf →
      PosFieldD J env ctx dep e (.forallE dom (bodyNf.abstract1 dep) mb)
  | hole {dep m : Nat} {e hty : Expr md} {args : List (Expr md)} :
      J.whnf env dep e (Expr.mkAppN (.fvar (ctx.nP + m) hty) args) →
      m < ctx.k →
      args.length = ctx.nIdxs.getD m 0 →
      (∀ a ∈ args, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      PosFieldD J env ctx dep e (Expr.mkAppN (.fvar (ctx.nP + m) hty) args)

/-- Covariant transport of `PosFieldD` along any `JudgementsWHom`. -/
theorem PosFieldD.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {ctx : PosCtx md} {dep : Nat} {e nf : Expr md}
    (h : PosFieldD J₁ env ctx dep e nf) : PosFieldD J₂ env ctx dep e nf := by
  induction h with
  | const hw hmf hnf => exact .const (hH.whnf hw) hmf hnf
  | pi hw hmf hnf _ ih => exact .pi (hH.whnf hw) hmf hnf ih
  | hole hw hm hlen hargs => exact .hole (hH.whnf hw) hm hlen hargs

/-- Environment weakening of `PosFieldD` along any `JudgementsWWeaken`. -/
theorem PosFieldD.weaken {J : JudgementsW md} (hW : JudgementsWWeaken J)
    {E X : Env md} (hx : EnvExt E X) {ctx : PosCtx md} {dep : Nat} {e nf : Expr md}
    (h : PosFieldD J E ctx dep e nf) : PosFieldD J X ctx dep e nf := by
  induction h with
  | const hw hmf hnf => exact .const (hW.whnf hx hw) hmf hnf
  | pi hw hmf hnf _ ih => exact .pi (hW.whnf hx hw) hmf hnf ih
  | hole hw hm hlen hargs => exact .hole (hW.whnf hx hw) hm hlen hargs

theorem exprMemberFree_abstract1 {names : List (Key md)} (idx : Nat) :
    ∀ (x : Expr md) (k : Nat),
      exprMemberFree names x = true → exprMemberFree names (x.abstract1 idx k) = true
  | .bvar _, _, hx => hx
  | .sort _, _, hx => hx
  | .const _ _, _, hx => hx
  | .lit _, _, hx => hx
  | .fvar j _, _, hx => by
    unfold Expr.abstract1
    split
    · rfl
    · exact hx
  | .app f a, k, hx => by
    simp only [Expr.abstract1, exprMemberFree, Bool.and_eq_true] at hx ⊢
    exact ⟨exprMemberFree_abstract1 idx f k hx.1, exprMemberFree_abstract1 idx a k hx.2⟩
  | .lam t b _, k, hx => by
    simp only [Expr.abstract1, exprMemberFree, Bool.and_eq_true] at hx ⊢
    exact ⟨exprMemberFree_abstract1 idx t k hx.1, exprMemberFree_abstract1 idx b (k + 1) hx.2⟩
  | .forallE t b _, k, hx => by
    simp only [Expr.abstract1, exprMemberFree, Bool.and_eq_true] at hx ⊢
    exact ⟨exprMemberFree_abstract1 idx t k hx.1, exprMemberFree_abstract1 idx b (k + 1) hx.2⟩
  | .letE t v b _, k, hx => by
    simp only [Expr.abstract1, exprMemberFree, Bool.and_eq_true] at hx ⊢
    exact ⟨⟨exprMemberFree_abstract1 idx t k hx.1.1, exprMemberFree_abstract1 idx v k hx.1.2⟩,
      exprMemberFree_abstract1 idx b (k + 1) hx.2⟩
  | .proj _ _ e0, k, hx => by
    simp only [Expr.abstract1, exprMemberFree, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, exprMemberFree_abstract1 idx e0 k hx.2⟩

/-- Every carried normal form produced by `PosFieldD` is member-free. -/
theorem PosFieldD.memberFree {J : JudgementsW md} {env : Env md} {ctx : PosCtx md}
    {dep : Nat} {e nf : Expr md} (h : PosFieldD J env ctx dep e nf) :
    exprMemberFree ctx.names nf = true := by
  induction h with
  | const _ hmf _ => exact hmf
  | pi _ hmf _ _ ih =>
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨hmf, exprMemberFree_abstract1 _ _ 0 ih⟩
  | @hole dep m e hty args _ _ _ hargs =>
    have go : ∀ (f : Expr md) (as : List (Expr md)),
        exprMemberFree ctx.names f = true →
        (∀ a ∈ as, exprMemberFree ctx.names a = true) →
        exprMemberFree ctx.names (Expr.mkAppN f as) = true := by
      intro f as
      induction as generalizing f with
      | nil => intro hf _; exact hf
      | cons a as ih =>
        intro hf has
        dsimp only [Expr.mkAppN]
        refine ih (.app f a) ?_ fun x hx => has x (.tail _ hx)
        simp only [exprMemberFree, Bool.and_eq_true]
        exact ⟨hf, has a (.head _)⟩
    exact go (.fvar (ctx.nP + m) hty) args rfl fun a ha => (hargs a ha).1

/-! ## Core rules-tier theorems: `posFieldD_redJ` and `posFieldD_accJ` (D13 §7.3) -/

section FieldSem

variable {V : Type w} [SetTheory V] {J : JudgementsW md} {env : Env md}
  {m : EnvModel V env} {φ : LevelParam → Nat}

private theorem fvarConsistent_of_leaves {d : Nat} {ty : Expr md} :
    ∀ (e : Expr md), (∀ ty', (d, ty') ∈ e.fvarLeaves → ty' = ty) →
      Expr.fvarConsistent d ty e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar idx ty' _ =>
    intro h hidx; subst hidx; exact h ty' (by simp [Expr.fvarLeaves])
  | app f a ihf iha =>
    intro h
    exact ⟨ihf fun t ht => h t (by simp [Expr.fvarLeaves, ht]),
           iha fun t ht => h t (by simp [Expr.fvarLeaves, ht])⟩
  | lam t b _ iht ihb =>
    intro h
    exact ⟨iht fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht]),
           ihb fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht])⟩
  | forallE t b _ iht ihb =>
    intro h
    exact ⟨iht fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht]),
           ihb fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht])⟩
  | letE t v b _ iht ihv ihb =>
    intro h
    exact ⟨iht fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht]),
           ihv fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht]),
           ihb fun ty' ht => h ty' (by simp [Expr.fvarLeaves, ht])⟩
  | proj _ _ e ihe =>
    intro h; exact ihe fun ty' ht => h ty' (by simpa [Expr.fvarLeaves] using ht)

private theorem denoteMetaSpine_length {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
      DenoteMetaSpine acval env φ d xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ (denoteMetaSpine_length h)

private theorem wscoped_mkAppN_args {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      Expr.WScoped d (Expr.mkAppN f args) → ∀ a ∈ args, Expr.WScoped d a
  | _, [], _, _, ha => nomatch ha
  | f, a :: as, h, x, hx => by
    dsimp only [Expr.mkAppN] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have hfa : Expr.WScoped d (.app f x) := by
        have go : ∀ {g : Expr md} {ys : List (Expr md)},
            Expr.WScoped d (Expr.mkAppN g ys) → Expr.WScoped d g := by
          intro g ys
          induction ys generalizing g with
          | nil => intro hg; exact hg
          | cons y ys ih =>
            intro hg
            dsimp only [Expr.mkAppN] at hg
            exact (by simpa only [Expr.WScoped] using ih hg : Expr.WScoped d g ∧ _).1
        exact go h
      exact (by simpa only [Expr.WScoped] using hfa : _ ∧ Expr.WScoped d x).2
    · exact wscoped_mkAppN_args h x hx

/-- Helper: a Π-type is graded (`WellDenotedV`) when its domain and opened codomain
are graded and its `v = 0` bit is honest. -/
theorem graded_pi_intro {Δ : List AnnotTerm} {u v : Nat} {A B : AnnotTerm}
    (hA : Rules.Graded V Δ A) (hB : Rules.Graded V (A :: Δ) B)
    (hbit : v = 0 → ∀ ρ : Nat → V, Sat V Δ ρ → ∀ x, x ∈ˢ interp V ρ A →
      interp V (cons x ρ) B ∈ˢ (univZero : V)) :
    Rules.Graded V Δ (.pi u v A B) := by
  intro ρ hρ
  refine ⟨?_, ?_⟩
  · rw [WellDenoted_pi]
    exact ⟨(hA ρ hρ).1, fun x hx => (hB _ (Sat_cons V hρ hx)).1⟩
  · rw [AnnotValid_pi]
    exact ⟨(hA ρ hρ).2, fun x hx => (hB _ (Sat_cons V hρ hx)).2,
      fun hv x hx => hbit hv ρ hρ x hx⟩

/-- **Theorem 1 (`posFieldD_redJ`)**: every carried normal form `nf` of `PosFieldD`
preserves the frame and leaves, reads under `denoteMeta`, is graded, and interprets
identically to the declared field `e` at every satisfying frame.

Proved over ANY `JudgeSoundW J m` (`rulesJW`, `rulesJNDW`, `runJW`) with ZERO
functionality assumption and ZERO `whnf_WScoped`! -/
theorem posFieldD_redJ (hJ : JudgeSoundW J m) {ctx : PosCtx md} :
    ∀ {dep : Nat} {e nf : Expr md}, PosFieldD J env ctx dep e nf →
      Rules.Frame dep e →
      ∀ {Δa : List AnnotTerm} {ea : AnnotTerm},
        CtxOk m φ dep Δa e →
        denoteMeta m.acval env φ dep e = some ea →
        Rules.Graded V Δa ea →
        Rules.Frame dep nf ∧ Rules.LeavesSub nf e ∧
          ∃ nfa, denoteMeta m.acval env φ dep nf = some nfa ∧
            Rules.Graded V Δa nfa ∧
            ∀ ρ : Nat → V, Sat V Δa ρ → interp V ρ ea = interp V ρ nfa := by
  intro dep e nf hp
  induction hp with
  | const hw _ _ =>
    intro hfr Δa ea hC hea hg
    exact hJ.whnf φ hw hfr hC hea hg
  | hole hw _ _ _ =>
    intro hfr Δa ea hC hea hg
    exact hJ.whnf φ hw hfr hC hea hg
  | @pi dep e dom body bodyNf mb hw _ _ hbody ih =>
    intro hfr Δa ea hC hea hg
    -- Step 1: reduce `e` to `.forallE dom body mb` via `hJ.whnf` (= `RedSem`)
    obtain ⟨hfrP, hsubP, pa, hpa, hgP, heqP⟩ := hJ.whnf φ hw hfr hC hea hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hpa
    have hCP : CtxOk m φ dep Δa (.forallE dom body mb) := hC.of_subset hsubP
    have hCDom : CtxOk m φ dep Δa dom := hCP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ dep Δa body := hCP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped dep dom ∧ Expr.WScoped dep body := by
      simpa only [Expr.WScoped] using hfrP.1
    have hfrDom : Rules.Frame dep dom :=
      ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfrP.2.1).1, fun l hl => hfrP.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
      ⟨(WellDenoted_pi V ρ _ _ da ba ▸ (hgP ρ hρ).1).1,
       (AnnotValid_pi V ρ _ _ da ba ▸ (hgP ρ hρ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
      have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) da := by
        have := hρ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun j => ρ (j + 1)) := Sat_tail hρ
      have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by
        funext i; cases i <;> rfl
      have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hgP _ htl).1).2 (ρ 0) h0
      have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hgP _ htl).2).2.1 (ρ 0) h0
      rw [hcons] at h1 h2
      exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (dep + 1) (body.instantiate1 (.fvar dep dom)) := by
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrP.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (dep + 1) (da :: Δa) (body.instantiate1 (.fvar dep dom)) :=
      CtxOk.open hCBody hCDom hda hgDom
    -- Step 2: induction hypothesis on the opened body
    obtain ⟨hfrNf, hsubNf, nfa, hnfa, hgNf, heqNf⟩ := ih hfrOpen hCOpen hba hgBody
    -- Step 3: abstract back to `.forallE dom (bodyNf.abstract1 dep) mb`
    have hinstAbs : (bodyNf.abstract1 dep).instantiate1 (.fvar dep dom) = bodyNf := by
      have hty_eq : ∀ ty', (dep, ty') ∈ bodyNf.fvarLeaves → ty' = dom := by
        intro ty' hl
        have hl' := hsubNf (dep, ty') hl
        rcases Expr.fvarLeaves_instantiate1 body 0 hl' with h1 | h1
        · have := Expr.fvarLeaves_lt_of_wscoped hwsP.2 (dep, ty') h1; omega
        · simp only [Expr.fvarLeaves, List.mem_cons] at h1
          rcases h1 with h2 | h2
          · exact (Prod.mk.inj h2).2
          · have := Expr.fvarLeaves_lt_of_wscoped hwsP.1 (dep, ty') h2; omega
      exact Ix.Kernel.abstract1_instantiate1 bodyNf 0 (fvarConsistent_of_leaves bodyNf hty_eq) hfrNf.2.1
    have hfrRes : Rules.Frame dep (.forallE dom (bodyNf.abstract1 dep) mb) := by
      refine ⟨by simp only [Expr.WScoped]; exact ⟨hfrDom.1, Ix.Kernel.WScoped.abstract1 0 hfrNf.1⟩, ?_, ?_⟩
      · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
        exact ⟨hfrDom.2.1, Ix.Kernel.looseBVarsBounded_abstract1 _ 0 hfrNf.2.1⟩
      · intro l hl
        simp only [Expr.fvarLeaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact hfrDom.2.2 l hl
        · obtain ⟨hl', _⟩ := Expr.fvarLeaves_abstract1_lt _ 0 hfrNf.1 l hl
          exact hfrNf.2.2 l hl'
    have hsubRes : Rules.LeavesSub (.forallE dom (bodyNf.abstract1 dep) mb) e := by
      intro l hl
      refine hsubP l ?_
      simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
      rcases hl with hl | hl
      · exact Or.inl hl
      · obtain ⟨hl', hlt⟩ := Expr.fvarLeaves_abstract1_lt _ 0 hfrNf.1 l hl
        rcases Expr.fvarLeaves_instantiate1 body 0 (hsubNf l hl') with h1 | h1
        · exact Or.inr h1
        · simp only [Expr.fvarLeaves, List.mem_cons] at h1
          rcases h1 with rfl | h1
          · omega
          · exact Or.inl h1
    refine ⟨hfrRes, hsubRes, .pi 0 (pwBit φ mb.pw) da nfa, ?_, ?_, ?_⟩
    · rw [denoteMeta_forallE, hda, hinstAbs, hnfa]; rfl
    · refine graded_pi_intro hgDom hgNf fun hv ρ hρ x hx => ?_
      rw [← heqNf (cons x ρ) (Sat_cons V hρ hx)]
      exact (AnnotValid_pi V ρ _ _ da ba ▸ (hgP ρ hρ).2).2.2 hv x hx
    · intro ρ hρ
      rw [heqP ρ hρ, interp_pi, interp_pi]
      exact piR_congr fun x hx => heqNf (cons x ρ) (Sat_cons V hρ hx)

/-- **Theorem 2 (`posFieldD_accJ`)**: every positive field derivation yields an
accessible reading with a level-sized bound `A`, uniform on any mask `M` that
includes every non-hole position occurring in `nf`, and in the type regime at
`w ≠ 0` — proved over ANY `JudgeSoundW J m` (`rulesJW`, `rulesJNDW`, `runJW`)! -/
theorem posFieldD_accJ (hJ : JudgeSoundW J m) {ctx : PosCtx md} {w : Nat} :
    ∀ {dep : Nat} {e nf : Expr md}, PosFieldD J env ctx dep e nf →
      ctx.hi ≤ dep →
      Rules.Frame dep e →
      ∀ {Δa : List AnnotTerm} {ea : AnnotTerm} {R : FrameRel V} {M : Nat → Prop},
        CtxOk m φ dep Δa e →
        denoteMeta m.acval env φ dep e = some ea →
        Rules.Graded V Δa ea →
        R.AgreesOff (ctx.isHolePos dep) →
        R.Symm →
        (∀ ρ ρ', R ρ ρ' → Sat V Δa ρ ∧ Sat V Δa ρ') →
        (w ≠ 0 → RichOn (ctx.holeQ dep) R) →
        (∀ i, ¬ M i → ctx.isHolePos dep i ∨
          (i < dep ∧ exprNoFvarIn (dep - 1 - i) (dep - 1 - i + 1) nf = true)) →
        ∃ (nfa : AnnotTerm) (A : (Nat → V) → V),
          denoteMeta m.acval env φ dep nf = some nfa ∧
          (∀ ρ, Sat V Δa ρ → interp V ρ ea = interp V ρ nfa) ∧
          AccOn w (ctx.holeQ dep) R A nfa ∧
          AccOn w (ctx.holeQ dep) R A ea ∧
          SizeOn w R A ∧
          InvOn M A ∧
          (w ≠ 0 → TypeReg R nfa) := by
  intro dep e nf hp
  induction hp with
  | @const dep e wE hw _ hno =>
    intro hdep hfr Δa ea R M hC hea hg hAg _ hdom _ _
    obtain ⟨hfrW, _, wa, hwa, _, heq⟩ := hJ.whnf φ hw hfr hC hea hg
    have hnb : NoBVar (ctx.isHolePos dep) wa :=
      denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hwa hfrW.1 hno
    have hconst : ConstOn R wa := ConstOn.of_noBVar hAg hnb
    refine ⟨wa, fun _ => empty, hwa, heq, hconst.accOn,
      AccOn.of_eqOn hdom heq hconst.accOn,
      SizeOn.const (empty_mem_univ w), InvOn.const _ _, fun _ => hconst.typeReg⟩
  | @hole dep mm e hty args hw hmm hlen hargs =>
    intro hdep hfr Δa ea R M hC hea hg hAg hSymm hdom hrich _
    obtain ⟨hfrW, _, wa, hwa, _, heq⟩ := hJ.whnf φ hw hfr hC hea hg
    obtain ⟨fa, as, hfa, has, rfl⟩ := denoteMeta_mkAppN_inv hwa
    rw [denoteMeta_fvar] at hfa
    cases hfa
    have hQ : ctx.holeQ dep (dep - 1 - (ctx.nP + mm)) as.length := by
      refine ⟨mm, hmm, rfl, ?_⟩
      rw [← denoteMetaSpine_length has, hlen]
    have hws_args : ∀ a ∈ args, Expr.WScoped dep a :=
      wscoped_mkAppN_args hfrW.1
    have hconst_as : ∀ a ∈ as, ConstOn R a := by
      have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
          DenoteMetaSpine m.acval env φ dep xs ys →
          (∀ x ∈ xs, Expr.WScoped dep x) →
          (∀ x ∈ xs, exprNoFvarIn ctx.nP ctx.hi x = true) →
          ∀ y ∈ ys, ConstOn R y := by
        intro xs ys hsp
        induction hsp with
        | nil => intro _ _ _ hy; exact nomatch hy
        | cons hx hrest ih =>
          intro hws hno y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ConstOn.of_noBVar hAg
              (denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hx
                (hws _ (.head _)) (hno _ (.head _)))
          · exact ih (fun x hx' => hws x (.tail _ hx'))
              (fun x hx' => hno x (.tail _ hx')) y hy
      exact go has hws_args fun a ha => (hargs a ha).2
    have hacc : AccOn w (ctx.holeQ dep) R (fun _ => unitSet)
        (AnnotTerm.mkAppN (.bvar (dep - 1 - (ctx.nP + mm))) as) :=
      AccOn.holeApp hQ hconst_as
    refine ⟨AnnotTerm.mkAppN (.bvar (dep - 1 - (ctx.nP + mm))) as,
      fun _ => unitSet, hwa, heq, hacc, AccOn.of_eqOn hdom heq hacc,
      SizeOn.const (unitSet_mem_univ w), InvOn.const _ _,
      fun hw0 => TypeReg.holeApp (hrich hw0) hSymm hQ hconst_as⟩
  | @pi dep e dom body bodyNf mb hw hmf hno hbody ih =>
    intro hdep hfr Δa ea R M hC hea hg hAg hSymm hdom hrich hM
    -- Step 1: reduce `e` to `.forallE dom body mb`
    obtain ⟨hfrP, hsubP, pa, hpa, hgP, heqP⟩ := hJ.whnf φ hw hfr hC hea hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hpa
    have hCP : CtxOk m φ dep Δa (.forallE dom body mb) := hC.of_subset hsubP
    have hCDom : CtxOk m φ dep Δa dom := hCP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ dep Δa body := hCP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped dep dom ∧ Expr.WScoped dep body := by
      simpa only [Expr.WScoped] using hfrP.1
    have hfrDom : Rules.Frame dep dom :=
      ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfrP.2.1).1,
       fun l hl => hfrP.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
      ⟨(WellDenoted_pi V ρ _ _ da ba ▸ (hgP ρ hρ).1).1,
       (AnnotValid_pi V ρ _ _ da ba ▸ (hgP ρ hρ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
      have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) da := by
        have := hρ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun j => ρ (j + 1)) := Sat_tail hρ
      have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by
        funext i; cases i <;> rfl
      have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hgP _ htl).1).2 (ρ 0) h0
      have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hgP _ htl).2).2.1 (ρ 0) h0
      rw [hcons] at h1 h2
      exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (dep + 1) (body.instantiate1 (.fvar dep dom)) := by
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrP.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (dep + 1) (da :: Δa) (body.instantiate1 (.fvar dep dom)) :=
      CtxOk.open hCBody hCDom hda hgDom
    -- Domain is hole-free!
    have hnbD : NoBVar (ctx.isHolePos dep) da :=
      denoteMeta_noBVar_of_noFvarIn m.cval_closed hdep hda hfrDom.1 hno
    have hconstD : ConstOn R da := ConstOn.of_noBVar hAg hnbD
    -- Step 2: apply IH under `R.underBoth da` and `liftM M`
    have hAg' : (R.underBoth da).AgreesOff (ctx.isHolePos (dep + 1)) := by
      rw [← PosCtx.shiftP_isHolePos hdep]; exact hAg.underBoth da
    have hrich' : w ≠ 0 → RichOn (ctx.holeQ (dep + 1)) (R.underBoth da) := by
      intro hw0
      rw [← PosCtx.shiftQ_holeQ hdep]
      exact (hrich hw0).underBoth fun ρ _ ρ'' _ hR'' _ x hx _ => hconstD ρ ρ'' hR'' ▸ hx
    have hM' : ∀ i, ¬ liftM M i → ctx.isHolePos (dep + 1) i ∨
        (i < dep + 1 ∧ exprNoFvarIn (dep + 1 - 1 - i) (dep + 1 - 1 - i + 1) bodyNf = true) := by
      intro i hi
      cases i with
      | zero => exact absurd trivial hi
      | succ i =>
        rcases hM i hi with hh | ⟨hlt, hnf⟩
        · left
          rw [← PosCtx.shiftP_isHolePos hdep]; exact hh
        · right
          simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
          refine ⟨by omega, ?_⟩
          rw [show dep + 1 - 1 - (i + 1) = dep - 1 - i by omega]
          exact exprNoFvarIn_of_abstract1_lt (by omega) bodyNf 0 hnf.2
    obtain ⟨bnfa, Bb, hbnfa, heqB, haccB, _, hszB, hinvB, htrB⟩ :=
      ih (by omega) hfrOpen hCOpen hba hgBody hAg' (hSymm.underBoth da) (underBoth_dom hdom) hrich' hM'
    -- Re-abstract body normal form back to `.forallE dom (bodyNf.abstract1 dep) mb`
    obtain ⟨hfrNf, hsubNf, _, _, _, _⟩ := posFieldD_redJ hJ hbody hfrOpen hCOpen hba hgBody
    have hinstAbs : (bodyNf.abstract1 dep).instantiate1 (.fvar dep dom) = bodyNf := by
      have hty_eq : ∀ ty', (dep, ty') ∈ bodyNf.fvarLeaves → ty' = dom := by
        intro ty' hl
        have hl' := hsubNf (dep, ty') hl
        rcases Expr.fvarLeaves_instantiate1 body 0 hl' with h1 | h1
        · have := Expr.fvarLeaves_lt_of_wscoped hwsP.2 (dep, ty') h1; omega
        · simp only [Expr.fvarLeaves, List.mem_cons] at h1
          rcases h1 with h2 | h2
          · exact (Prod.mk.inj h2).2
          · have := Expr.fvarLeaves_lt_of_wscoped hwsP.1 (dep, ty') h2; omega
      exact Ix.Kernel.abstract1_instantiate1 bodyNf 0 (fvarConsistent_of_leaves bodyNf hty_eq) hfrNf.2.1
    have hdenPi : denoteMeta m.acval env φ dep (.forallE dom (bodyNf.abstract1 dep) mb) =
        some (.pi 0 (pwBit φ mb.pw) da bnfa) := by
      rw [denoteMeta_forallE, hda, hinstAbs, hbnfa]; rfl
    have heqPi : ∀ ρ : Nat → V, Sat V Δa ρ →
        interp V ρ ea = interp V ρ (.pi 0 (pwBit φ mb.pw) da bnfa) := by
      intro ρ hρ
      rw [heqP ρ hρ, interp_pi, interp_pi]
      exact piR_congr fun x hx => heqB (cons x ρ) (Sat_cons V hρ hx)
    have hB0 : pwBit φ mb.pw = 0 → ∀ σ σ', R.underBoth da σ σ' →
        interp V σ bnfa ∈ˢ (univZero : V) ∧ interp V σ' bnfa ∈ˢ (univZero : V) := by
      rintro hv _ _ ⟨x, ρ, ρ', rfl, rfl, hR, hx, hx'⟩
      have h1 := (AnnotValid_pi V ρ _ _ da ba ▸ (hgP ρ (hdom ρ ρ' hR).1).2).2.2 hv x hx
      have h2 := (AnnotValid_pi V ρ' _ _ da ba ▸ (hgP ρ' (hdom ρ ρ' hR).2).2).2.2 hv x hx'
      rw [heqB (cons x ρ) (Sat_cons V (hdom ρ ρ' hR).1 hx)] at h1
      rw [heqB (cons x ρ') (Sat_cons V (hdom ρ ρ' hR).2 hx')] at h2
      exact ⟨h1, h2⟩
    have htrPi : w ≠ 0 → TypeReg R (.pi 0 (pwBit φ mb.pw) da bnfa) :=
      fun hw0 => TypeReg.pi 0 (pwBit φ mb.pw) hconstD (htrB hw0) hB0
    have haccB' : AccOn w (shiftQ (ctx.holeQ dep)) (R.underBoth da) Bb bnfa := by
      rwa [PosCtx.shiftQ_holeQ hdep]
    have hnbD' : NoBVar (fun i => ¬ M i) da := by
      refine noBVar_of_pointwise fun b hb => ?_
      rcases hM b hb with hh | ⟨hlt, hnf⟩
      · exact NoBVar.mono (fun j hj => by subst hj; exact hh) hnbD
      · simp only [exprNoFvarIn, Bool.and_eq_true] at hnf
        have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed
          (lo := dep - 1 - b) (hi := dep - 1 - b + 1) (by omega) hda hfrDom.1 hnf.1
        exact NoBVar.mono (fun j hj => by subst hj; omega) h1
    -- Split by codomain sort bit and level `w` (exact `HoleAcc` table!)
    by_cases hv : pwBit φ mb.pw = 0
    · by_cases hw0 : w = 0
      · subst hw0
        have haccPi : AccOn 0 (ctx.holeQ dep) R (piBound 0 da Bb)
            (.pi 0 (pwBit φ mb.pw) da bnfa) := by
          rw [hv]; exact AccOn.pi0 0 hconstD haccB'
        exact ⟨.pi 0 (pwBit φ mb.pw) da bnfa, piBound 0 da Bb, hdenPi, heqPi,
          haccPi, AccOn.of_eqOn hdom heqPi haccPi,
          SizeOn.pi hconstD hszB, InvOn.pi hnbD' hinvB,
          fun h0 => absurd rfl h0⟩
      · -- `v = 0, w ≠ 0`: TypeReg makes the Prop-codomain Π hole-free (bound = ∅)!
        have hconstB : ConstOn (R.underBoth da) bnfa := htrB hw0 (hB0 hv)
        have hconstPi : ConstOn R (.pi 0 (pwBit φ mb.pw) da bnfa) :=
          ConstOn.pi 0 (pwBit φ mb.pw) hconstD hconstB
        exact ⟨.pi 0 (pwBit φ mb.pw) da bnfa, fun _ => empty, hdenPi, heqPi,
          hconstPi.accOn, AccOn.of_eqOn hdom heqPi hconstPi.accOn,
          SizeOn.const (empty_mem_univ w), InvOn.const _ _, htrPi⟩
    · -- `v ≠ 0`: graph-regime Π with `piBound w da Bb`
      have haccPi : AccOn w (ctx.holeQ dep) R (piBound w da Bb)
          (.pi 0 (pwBit φ mb.pw) da bnfa) :=
        AccOn.pi 0 hv hconstD haccB'
      exact ⟨.pi 0 (pwBit φ mb.pw) da bnfa, piBound w da Bb, hdenPi, heqPi,
        haccPi, AccOn.of_eqOn hdom heqPi haccPi,
        SizeOn.pi hconstD hszB, InvOn.pi hnbD' hinvB, htrPi⟩

end FieldSem

/-! ## Rules-tier constructor telescope derivation (`PosTeleD`) & `FitAcc` -/

/-- **Rules-tier positivity derivation for a constructor's field telescope**:
walks `nF` fields starting at `base + j`, producing the list of carried normal-form
field domains `domNfs`, ordinary flags `ords` (with U4: non-ordinary fields are
never referenced by later fields), and the final result head applied to member-free,
hole-free index arguments `resArgs`. -/
inductive PosTeleD (J : JudgementsW md) (env : Env md) (ctx : PosCtx md) (base : Nat) :
    Nat → Nat → Expr md → List Bool → List (Expr md) → Nat → List (Expr md) → Prop where
  | nil {j m : Nat} {cur hty : Expr md} {resArgs : List (Expr md)} :
      J.whnf env (base + j) cur (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs) →
      m < ctx.k →
      resArgs.length = ctx.nIdxs.getD m 0 →
      (∀ a ∈ resArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true) →
      PosTeleD J env ctx base 0 j cur [] [] m resArgs
  | cons {nF j m : Nat} {cur dom body domNf : Expr md} {mb : BinderMeta}
      {ord : Bool} {ords : List Bool} {restNfs resArgs : List (Expr md)} :
      J.whnf env (base + j) cur (.forallE dom body mb) →
      PosFieldD J env ctx (base + j) dom domNf →
      -- Ordinary fields must be hole-free; non-ordinary fields satisfy U4 (never used later)
      (ord = true → exprNoFvarIn ctx.nP ctx.hi domNf = true) →
      (ord = false → body.looseBVarsBounded 0 = true ∧
        ∀ nf ∈ restNfs, exprNoFvarIn (base + j) (base + j + 1) nf = true) →
      PosTeleD J env ctx base nF (j + 1) (body.instantiate1 (.fvar (base + j) dom))
        ords restNfs m resArgs →
      PosTeleD J env ctx base (nF + 1) j cur (ord :: ords) (domNf :: restNfs) m resArgs

theorem PosTeleD.mapJ {J₁ J₂ : JudgementsW md} (hH : JudgementsWHom J₁ J₂)
    {env : Env md} {ctx : PosCtx md} {base nF j m : Nat} {cur : Expr md}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : PosTeleD J₁ env ctx base nF j cur ords nfs m resArgs) :
    PosTeleD J₂ env ctx base nF j cur ords nfs m resArgs := by
  induction h with
  | nil hw hm hl ha => exact .nil (hH.whnf hw) hm hl ha
  | cons hw hf ho hu _ ih => exact .cons (hH.whnf hw) (hf.mapJ hH) ho hu ih

theorem PosTeleD.weaken {J : JudgementsW md} (hW : JudgementsWWeaken J)
    {E X : Env md} (hx : EnvExt E X) {ctx : PosCtx md} {base nF j m : Nat} {cur : Expr md}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : PosTeleD J E ctx base nF j cur ords nfs m resArgs) :
    PosTeleD J X ctx base nF j cur ords nfs m resArgs := by
  induction h with
  | nil hw hm hl ha => exact .nil (hW.whnf hx hw) hm hl ha
  | cons hw hf ho hu _ ih => exact .cons (hW.whnf hx hw) (hf.weaken hW hx) ho hu ih

theorem PosTeleD.length_eq {J : JudgementsW md} {env : Env md} {ctx : PosCtx md}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : PosTeleD J env ctx base nF j cur ords nfs m resArgs) :
    ords.length = nF ∧ nfs.length = nF := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

/-- Every carried normal-form domain and every carried result index argument in a
`PosTeleD` derivation is member-free. -/
theorem PosTeleD.memberFree {J : JudgementsW md} {env : Env md} {ctx : PosCtx md}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : PosTeleD J env ctx base nF j cur ords nfs m resArgs) :
    (∀ nf ∈ nfs, exprMemberFree ctx.names nf = true) ∧
    (∀ a ∈ resArgs, exprMemberFree ctx.names a = true) := by
  induction h with
  | nil _ _ _ hargs => exact ⟨(fun _ hx => nomatch hx), fun a ha => (hargs a ha).1⟩
  | cons _ hfd _ _ _ ih =>
    refine ⟨fun nf hnf => ?_, ih.2⟩
    rcases List.mem_cons.mp hnf with rfl | hnf
    · exact hfd.memberFree
    · exact ih.1 nf hnf

end Ix.Kernel.Model.Uniform
