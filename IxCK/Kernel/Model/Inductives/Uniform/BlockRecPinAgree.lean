module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecDefs
import IxCK.Kernel.Model.Open.Sound
import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.Inductives.StructRead
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Iota

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w
/-! ## Section 6: `RecRuleLaw` & `declUniformRecsChecked_rulesJW_sound` -/

section MainSoundness

variable {V : Type w} [SetTheory V] {md : Mode}

/-! ### 6.0: General `denoteMeta` monotonicity across fresh bare recursors & small list/syntax helpers -/

omit [SetTheory V] in
theorem find?_consInfos_not_mem' {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {n : Key md},
      (∀ c ∈ cs, c.name ≠ n) → (consInfos env cs).find? n = env.find? n
  | [], _, _ => rfl
  | c :: rest, n, hne => by
    simp only [consInfos]
    rw [find?_consInfos_not_mem' (fun c' hc' => hne c' (.tail _ hc')), Ix.Kernel.Env.find?_cons]
    split
    · next heq => exact absurd heq (hne c (.head _))
    · rfl

omit [SetTheory V] in
theorem find?_consInfos_mem_of_nodup' {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {c : ConstantInfo md},
      (cs.map ConstantInfo.name).Nodup → c ∈ cs → (consInfos env cs).find? c.name = some c
  | [], _, _, hc => nomatch hc
  | c0 :: rest, c, hnd, hc => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [consInfos]
    rcases List.mem_cons.mp hc with rfl | hrest
    · rw [find?_consInfos_not_mem' (fun c' hc' heq => hnd.1 (by rw [← heq]; exact List.mem_map_of_mem hc')),
        Ix.Kernel.Env.find?_cons_self]
    · exact find?_consInfos_mem_of_nodup' hnd.2 hrest

omit [SetTheory V] in
private theorem constsBound_instantiate1_inv {env : Env md} :
    ∀ (b v : Expr md) (k : Nat),
      ConstsBound env (b.instantiate1 v k) → ConstsBound env b
  | .bvar _, _, _, _ => by simp only [ConstsBound]
  | .fvar _ _, _, _, h => h
  | .sort _, _, _, _ => by simp only [ConstsBound]
  | .const _ _, _, _, h => h
  | .lit _, _, _, _ => by simp only [ConstsBound]
  | .app f a, v, k, h => by
    rw [Expr.instantiate1, ConstsBound] at h; rw [ConstsBound]
    exact ⟨constsBound_instantiate1_inv f v k h.1, constsBound_instantiate1_inv a v k h.2⟩
  | .lam t b _, v, k, h => by
    rw [Expr.instantiate1, ConstsBound] at h; rw [ConstsBound]
    exact ⟨constsBound_instantiate1_inv t v k h.1, constsBound_instantiate1_inv b v (k + 1) h.2⟩
  | .forallE t b _, v, k, h => by
    rw [Expr.instantiate1, ConstsBound] at h; rw [ConstsBound]
    exact ⟨constsBound_instantiate1_inv t v k h.1, constsBound_instantiate1_inv b v (k + 1) h.2⟩
  | .letE t w b _, v, k, h => by
    rw [Expr.instantiate1, ConstsBound] at h; rw [ConstsBound]
    exact ⟨constsBound_instantiate1_inv t v k h.1, constsBound_instantiate1_inv w v k h.2.1,
      constsBound_instantiate1_inv b v (k + 1) h.2.2⟩
  | .proj _ _ e, v, k, h => by
    rw [Expr.instantiate1, ConstsBound] at h; rw [ConstsBound]
    exact constsBound_instantiate1_inv e v k h

omit [SetTheory V] in
private theorem constsBound_fvarLeaves_of_stripFvarTys {env : Env md} :
    ∀ (e : Expr md) (l : Nat × Expr md), l ∈ (stripFvarTys e).fvarLeaves → ConstsBound env l.2
  | .bvar _, _, hl => by simp [stripFvarTys, Expr.fvarLeaves] at hl
  | .sort _, _, hl => by simp [stripFvarTys, Expr.fvarLeaves] at hl
  | .const _ _, _, hl => by simp [stripFvarTys, Expr.fvarLeaves] at hl
  | .lit _, _, hl => by simp [stripFvarTys, Expr.fvarLeaves] at hl
  | .fvar _ _, _, hl => by
    simp only [stripFvarTys, Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; simp only [ConstsBound]
  | .app f a, l, hl => by
    simp only [stripFvarTys, Expr.fvarLeaves, List.mem_append] at hl
    exact hl.elim (constsBound_fvarLeaves_of_stripFvarTys f l) (constsBound_fvarLeaves_of_stripFvarTys a l)
  | .lam t b _, l, hl => by
    simp only [stripFvarTys, Expr.fvarLeaves, List.mem_append] at hl
    exact hl.elim (constsBound_fvarLeaves_of_stripFvarTys t l) (constsBound_fvarLeaves_of_stripFvarTys b l)
  | .forallE t b _, l, hl => by
    simp only [stripFvarTys, Expr.fvarLeaves, List.mem_append] at hl
    exact hl.elim (constsBound_fvarLeaves_of_stripFvarTys t l) (constsBound_fvarLeaves_of_stripFvarTys b l)
  | .letE t v b _, l, hl => by
    simp only [stripFvarTys, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact constsBound_fvarLeaves_of_stripFvarTys t l hl
    · exact constsBound_fvarLeaves_of_stripFvarTys v l hl
    · exact constsBound_fvarLeaves_of_stripFvarTys b l hl
  | .proj _ _ e, l, hl => by
    simp only [stripFvarTys, Expr.fvarLeaves] at hl
    exact constsBound_fvarLeaves_of_stripFvarTys e l hl

omit [SetTheory V] in
private theorem constsBound_of_denoteMeta_aux {ac : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ (n : Nat) (d : Nat) (e : Expr md) {ea : AnnotTerm},
      e.sizeB < n →
      (∀ l ∈ e.fvarLeaves, ConstsBound env l.2) →
      denoteMeta ac env φ d e = some ea →
      ConstsBound env e := by
  intro n
  induction n with
  | zero => intro _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro d e ea hlt hfv hden
    cases e with
    | bvar _ | sort _ | lit _ => simp only [ConstsBound]
    | fvar idx ty =>
      rw [ConstsBound]
      exact hfv (idx, ty) (by simp [Expr.fvarLeaves])
    | const nm us =>
      rw [ConstsBound]
      unfold denoteMeta at hden
      cases hf : env.find? nm with
      | none => rw [hf] at hden; exact nomatch hden
      | some _ => simp
    | app f a =>
      obtain ⟨fa, aa, hf, ha, _⟩ := denoteMeta_app_inv hden
      simp only [Ix.Kernel.Expr.sizeB] at hlt
      rw [ConstsBound]
      exact ⟨ih d f (by omega) (fun l hl => hfv l (by simp [Expr.fvarLeaves, hl])) hf,
        ih d a (by omega) (fun l hl => hfv l (by simp [Expr.fvarLeaves, hl])) ha⟩
    | lam t b m =>
      obtain ⟨ta, ba, ht, hb, _⟩ := denoteMeta_lam_inv hden
      simp only [Ix.Kernel.Expr.sizeB] at hlt
      have hct : ConstsBound env t :=
        ih d t (by omega) (fun l hl => hfv l (by simp [Expr.fvarLeaves, hl])) ht
      have hcb : ConstsBound env (b.instantiate1 (.fvar d t) 0) :=
        ih (d + 1) (b.instantiate1 (.fvar d t) 0)
          (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar d t) rfl]; omega)
          (fun l hl => by
            rcases Expr.fvarLeaves_instantiate1 b 0 hl with h1 | h2
            · exact hfv l (by simp [Expr.fvarLeaves, h1])
            · simp only [Expr.fvarLeaves, List.mem_cons] at h2
              rcases h2 with rfl | h2'
              · exact hct
              · exact hfv l (by simp [Expr.fvarLeaves, h2'])) hb
      rw [ConstsBound]; exact ⟨hct, constsBound_instantiate1_inv b (.fvar d t) 0 hcb⟩
    | forallE t b m =>
      obtain ⟨ta, ba, ht, hb, _⟩ := denoteMeta_forallE_inv hden
      simp only [Ix.Kernel.Expr.sizeB] at hlt
      have hct : ConstsBound env t :=
        ih d t (by omega) (fun l hl => hfv l (by simp [Expr.fvarLeaves, hl])) ht
      have hcb : ConstsBound env (b.instantiate1 (.fvar d t) 0) :=
        ih (d + 1) (b.instantiate1 (.fvar d t) 0)
          (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar d t) rfl]; omega)
          (fun l hl => by
            rcases Expr.fvarLeaves_instantiate1 b 0 hl with h1 | h2
            · exact hfv l (by simp [Expr.fvarLeaves, h1])
            · simp only [Expr.fvarLeaves, List.mem_cons] at h2
              rcases h2 with rfl | h2'
              · exact hct
              · exact hfv l (by simp [Expr.fvarLeaves, h2'])) hb
      rw [ConstsBound]; exact ⟨hct, constsBound_instantiate1_inv b (.fvar d t) 0 hcb⟩
    | letE t v b _ =>
      simp only [denoteMeta] at hden
      exact nomatch hden
    | proj _ _ s =>
      obtain ⟨ia, hi, _⟩ := denoteMeta_proj_inv hden
      simp only [Ix.Kernel.Expr.sizeB] at hlt
      rw [ConstsBound]
      exact ih d s (by omega) (fun l hl => hfv l (by simp [Expr.fvarLeaves, hl])) hi

omit [SetTheory V] in
/-- `denoteMeta` survives consing fresh bare recursors for ANY expression that already reads in
`env`, without needing `constsResolve` or `ConstsBound` on free-variable type annotations. -/
theorem denoteMeta_consInfos_recs_some_any {ac : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} (recs : List (UniformRecSpec md))
    (leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm)
    (hfr : ∀ r ∈ recs, env.find? r.cv.name = none)
    (hnd : (recs.map (·.cv.name)).Nodup)
    {φ : LevelParam → Nat} {d : Nat} {e : Expr md} {ea : AnnotTerm}
    (hden : denoteMeta ac env φ d e = some ea) :
    denoteMeta (acvalWithList ac (recs.map fun r => (r.cv.name, leaves r)))
      (consInfos env (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })) φ d e =
    some ea := by
  have hst : denoteMeta ac env φ d (stripFvarTys e) = some ea :=
    (denoteMeta_of_exprEqPW (exprEqPW_stripFvarTys e)).symm.trans hden
  have hcb : ConstsBound env (stripFvarTys e) :=
    constsBound_of_denoteMeta_aux ((stripFvarTys e).sizeB + 1) d (stripFvarTys e) (Nat.lt_succ_self _)
      (constsBound_fvarLeaves_of_stripFvarTys e) hst
  have go : ∀ (rs : List (UniformRecSpec md)) (env' : Env md)
      (ac' : Key md → (LevelParam → Nat) → AnnotTerm),
      (∀ r ∈ rs, env'.find? r.cv.name = none) →
      (rs.map (·.cv.name)).Nodup →
      ConstsBound env' (stripFvarTys e) →
      denoteMeta ac' env' φ d (stripFvarTys e) = some ea →
      denoteMeta (acvalWithList ac' (rs.map fun r => (r.cv.name, leaves r)))
        (consInfos env' (rs.map fun r => UniformBlockSpec.recInfo { r with rules := [] }))
        φ d (stripFvarTys e) = some ea := by
    intro rs
    induction rs with
    | nil => intro _ _ _ _ _ h0; exact h0
    | cons r rest ih =>
      intro env' ac' hfr' hnd' hcb' hden'
      simp only [List.map_cons, List.nodup_cons] at hnd'
      have hfr0 : env'.find? r.cv.name = none := hfr' r (.head _)
      have hcc : ConsCrossAt (UniformBlockSpec.recInfo { r with rules := [] }) (stripFvarTys e) :=
        fun tbl ht _ => nomatch ht
      have hden1 := denoteMeta_cons_mono (A := leaves r) hfr0 hcc φ d hcb' hden'
      have hcb1 : ConstsBound ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env'.consts⟩
          (stripFvarTys e) := by
        have hmono : ∀ x : Expr md, ConstsBound env' x →
            ConstsBound ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env'.consts⟩ x := by
          intro x
          induction x with
          | const n us =>
            intro hc
            simp only [ConstsBound, Option.isSome_iff_exists] at hc ⊢
            obtain ⟨ci, hci⟩ := hc
            refine ⟨ci, ?_⟩
            rw [Ix.Kernel.Env.find?_cons]
            split
            · next heq =>
              change r.cv.name = n at heq
              rw [← heq, hfr0] at hci; exact nomatch hci
            · exact hci
          | app f a ihf iha => intro hc; rw [ConstsBound] at hc ⊢; exact ⟨ihf hc.1, iha hc.2⟩
          | lam t b _ iht ihb => intro hc; rw [ConstsBound] at hc ⊢; exact ⟨iht hc.1, ihb hc.2⟩
          | forallE t b _ iht ihb => intro hc; rw [ConstsBound] at hc ⊢; exact ⟨iht hc.1, ihb hc.2⟩
          | letE t v b _ iht ihv ihb => intro hc; rw [ConstsBound] at hc ⊢; exact ⟨iht hc.1, ihv hc.2.1, ihb hc.2.2⟩
          | proj _ _ s ihs => intro hc; rw [ConstsBound] at hc ⊢; exact ihs hc
          | fvar _ ty ihty => intro hc; rw [ConstsBound] at hc ⊢; exact ihty hc
          | _ => intro _; simp only [ConstsBound]
        exact hmono _ hcb'
      simp only [List.map_cons, acvalWithList, consInfos]
      exact ih ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env'.consts⟩
        (acvalWith ac' r.cv.name (leaves r))
        (fun r' hr' => by
          rw [Ix.Kernel.Env.find?_cons]
          split
          · next heq =>
            change r.cv.name = r'.cv.name at heq
            exact absurd (heq ▸ List.mem_map_of_mem hr') hnd'.1
          · exact hfr' r' (.tail _ hr'))
        hnd'.2 hcb1 hden1
  exact (denoteMeta_of_exprEqPW (exprEqPW_stripFvarTys e)).trans (go recs env ac hfr hnd hcb hst)

omit [SetTheory V] in
theorem find?_consRecsBare_old {env : Env md} (recs : List (UniformRecSpec md))
    (hfr : ∀ r ∈ recs, env.find? r.cv.name = none) {n : Key md} {ci : ConstantInfo md}
    (hf : env.find? n = some ci) :
    (consRecsBare recs env).find? n = some ci := by
  unfold consRecsBare
  rw [find?_consInfos_not_mem']
  · exact hf
  · intro c hc heq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    have hfr0 := hfr r hr
    change r.cv.name = n at heq
    rw [heq, hf] at hfr0
    exact nomatch hfr0

omit [SetTheory V] in
theorem constsResolve_consInfos_recs {env : Env md} (recs : List (UniformRecSpec md))
    (hfr : ∀ r ∈ recs, env.find? r.cv.name = none) :
    ∀ {e : Expr md}, e.constsResolve env = true →
      e.constsResolve (consRecsBare recs env) = true := by
  have hSome : ∀ n : Key md, (env.find? n).isSome = true →
      ((consRecsBare recs env).find? n).isSome = true := fun n hn => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    exact Option.isSome_iff_exists.mpr ⟨ci, find?_consRecsBare_old recs hfr hci⟩
  intro e
  induction e with
  | bvar _ | sort _ => intro _; rfl
  | lit l =>
    cases l with
    | natVal _ =>
      intro h; simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨hSome _ h.1.1, hSome _ h.1.2⟩, hSome _ h.2⟩
    | strVal _ =>
      intro h; simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hSome _ h.1.1.1.1.1.1.1.1.1, hSome _ h.1.1.1.1.1.1.1.1.2⟩,
        hSome _ h.1.1.1.1.1.1.1.2⟩, hSome _ h.1.1.1.1.1.1.2⟩,
        hSome _ h.1.1.1.1.1.2⟩, hSome _ h.1.1.1.1.2⟩,
        hSome _ h.1.1.1.2⟩, hSome _ h.1.1.2⟩,
        hSome _ h.1.2⟩, hSome _ h.2⟩
  | const n _ => intro h; exact hSome n h
  | fvar _ ty ihty => intro h; exact ihty h
  | app f a ihf iha =>
    intro h; simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro h; simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h; simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s _ e ihe =>
    intro h; simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨hSome s h.1, ihe h.2⟩

/-! ### 6.1: Bit-independent `TeleFitPA` transfer & positive `mkAppN` spine extraction -/

/-- **Bit-independent `TeleFitPA` transfer (`teleFitPA_of_mkPisAV_eq_pos_any`)**:
if an inhabited positive-bit Π-tower `mkPisAV ab B` equals `T₂` semantically (for ANY `T₂`,
without inspecting `T₂`'s bits or syntactic shape) and `TeleFitPA V ρ₂ T₂ xs rest₂` holds,
then `xs` fits `ab` and the residual `rest₂` equals `B` at `consList`. -/
theorem teleFitPA_of_mkPisAV_eq_pos_any :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B T₂ rest₂ : AnnotTerm}
      {ρ₁ ρ₂ : Nat → V} {xs : List AnnotTerm},
      xs.length = ab.length →
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      (∃ f : V, f ∈ˢ interp V ρ₁ (mkPisAV ab B)) →
      interp V ρ₁ (mkPisAV ab B) = interp V ρ₂ T₂ →
      TeleFitPA V ρ₂ T₂ xs rest₂ →
      SpineFit ρ₁ (ab.map (·.2.2)) (xs.map (interp V ρ₂)) ∧
      interp V (consList (xs.map (interp V ρ₂)) ρ₁) B = interp V ρ₂ rest₂
  | [], B, _, _, _, _, [], _, _, _, hEq, hfit => by
    cases hfit
    exact ⟨trivial, hEq⟩
  | [], _, _, _, _, _, _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, _, _, [], hlen, _, _, _, _ => by simp at hlen
  | (u, v, A) :: ab, B, T₂, rest₂, ρ₁, ρ₂, a :: xs, hlen, hpos, ⟨f, hf⟩, hEq, hfit => by
    cases hfit with
    | @cons u₂ v₂ A₂ B₂ _ _ _ ha htail =>
      have hv : v ≠ 0 := hpos (u, v, A) (.head _)
      have hv₂ : v₂ ≠ 0 := by
        intro hv0; subst hv0
        have hf₂ : f ∈ˢ interp V ρ₂ (.pi u₂ 0 A₂ B₂) := hEq ▸ hf
        have hfpt : f = pt := eq_pt_of_mem_piR_zero hf₂
        exact not_pt_mem_piR_pos hv (hfpt ▸ hf)
      simp only [mkPisAV, interp_pi, piR_pos hv, piR_pos hv₂] at hf hEq
      obtain ⟨hA, hB⟩ := piSet_eq_inv hEq ⟨f, hf⟩
      have ha₁ : interp V ρ₂ a ∈ˢ interp V ρ₁ A := hA ▸ ha
      have hf' : app f (interp V ρ₂ a) ∈ˢ interp V (cons (interp V ρ₂ a) ρ₁) (mkPisAV ab B) :=
        app_mem_of_mem_piSet hf ha₁
      have hB' : interp V (cons (interp V ρ₂ a) ρ₁) (mkPisAV ab B) = interp V ρ₂ (B₂.inst a) := by
        rw [interp_inst0]
        exact hB (interp V ρ₂ a) ha₁
      obtain ⟨hsp, hres⟩ := teleFitPA_of_mkPisAV_eq_pos_any
        (ab := ab) (B := B) (T₂ := B₂.inst a) (rest₂ := rest₂)
        (ρ₁ := cons (interp V ρ₂ a) ρ₁) (ρ₂ := ρ₂) (xs := xs)
        (by simpa using hlen) (fun d hd => hpos d (.tail _ hd)) ⟨_, hf'⟩ hB' htail
      exact ⟨⟨ha₁, hsp⟩, hres⟩

/-- From `WellDenotedV V τ (mkAppN f args)` and `f ∈ˢ mkPisAV ab B` with every binder positive,
extract `SpineFit ρ (ab.map (·.2.2)) (args.map (interp V τ))`. -/
private theorem spineFit_of_wellDenoted_mkAppN_pos :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B f : AnnotTerm} {args : List AnnotTerm} {τ ρ : Nat → V},
      args.length = ab.length →
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      WellDenotedV V τ (AnnotTerm.mkAppN f args) →
      interp V τ f ∈ˢ interp V ρ (mkPisAV ab B) →
      SpineFit ρ (ab.map (·.2.2)) (args.map (interp V τ))
  | [], _, _, [], _, _, _, _, _, _ => trivial
  | [], _, _, _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, _, hlen, _, _, _ => by simp at hlen
  | (u, v, A) :: ab, B, f, a :: args, τ, ρ, hlen, hpos, hwd, hmf => by
    have hv : v ≠ 0 := hpos (u, v, A) (.head _)
    have hhead : WellDenoted V τ (.app f a) := wellDenoted_mkAppN_head (as := args) hwd.1
    obtain ⟨_, _, v', A', B', hf', ha', _⟩ := (WellDenoted_app V τ f a ▸ hhead)
    have hv' : v' ≠ 0 := by
      intro hv0; subst hv0
      exact not_pt_mem_piR_pos hv (eq_pt_of_mem_piR_zero hf' ▸ hmf)
    have hA : interp V ρ A = A' := piR_dom_unique hv hv' hmf hf'
    have ha₁ : interp V τ a ∈ˢ interp V ρ A := hA ▸ ha'
    have hmf' : interp V τ (.app f a) ∈ˢ interp V (cons (interp V τ a) ρ) (mkPisAV ab B) :=
      (mem_piR_pos hv hmf).2.1 _ ha₁
    exact ⟨ha₁, spineFit_of_wellDenoted_mkAppN_pos (ab := ab) (B := B) (f := .app f a)
      (args := args) (τ := τ) (ρ := cons (interp V τ a) ρ)
      (by simpa using hlen) (fun d hd => hpos d (.tail _ hd)) hwd hmf'⟩

/-! ### 6.2: `member_ctor_params_fit` (`paramsBlind`-independent!) -/

/-- For any root member class `c < spec.members.length` and constructor `j`, a `TeleFitPA` fit
of `ctd.x.cv.type` at `ys` (length `spec.nP + ctd.x.nF`) yields parameter fitting
`SpineFit ρ rb.paramAs pValsC` (WITHOUT requiring `rl.paramsBlind = false`), field fitting
`SpineFit (consList pValsC ρ) (ctd.fBs.map (·.2.2)) fs`, the exact constructor value
`rb.D₀.inj φC c j fs`, AND the exact syntactic residual `restC` for Regime 3 `IotaIndexPin`. -/
theorem member_ctor_params_fit {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φC : LevelParam → Nat) (rb : RootBlockData u h φC)
    (pr : PrefixAndRecTyData u h φC rb)
    {c : Nat} (hc : c < w.g.cls.length) (hck : c < spec.members.length)
    {j : Nat} (hj : j < (w.g.ctors.getD c []).length)
    {ρ : Nat → V} {ys : List AnnotTerm} {TVja restC : AnnotTerm}
    (hysLen : ys.length = spec.nP + (pr.ctdOf c hc j hj).x.nF)
    (hTVja : denoteMeta u.mp.base2.acval env φC 0 (pr.ctdOf c hc j hj).x.cv.type = some TVja)
    (hfitC : TeleFitPA V ρ TVja ys restC) :
    let cd := pr.cdOf c hc
    let ctd := pr.ctdOf c hc j hj
    let pValsC := (ys.take spec.nP).map (interp V ρ)
    let fs := (ys.drop spec.nP).map (interp V ρ)
    ∃ abC,
      TVja = mkPisAV abC (AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind φC) (ctd.resParAs ++ ctd.resIdxAs)) ∧
      abC.length = spec.nP + ctd.x.nF ∧
      SpineFit ρ ((abC.take spec.nP).map (·.2.2)) pValsC ∧
      SpineFit ρ rb.paramAs pValsC ∧
      SpineFit (consList pValsC ρ) (ctd.fBs.map (·.2.2)) fs ∧
      interp V ρ (AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name φC) ys) = rb.D₀.inj φC c j fs ∧
      restC = AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind φC)
        ((ctd.resParAs ++ ctd.resIdxAs).map (Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1))) := by
  let m := u.mp.base2
  let cd := pr.cdOf c hc
  let ctd := pr.ctdOf c hc j hj
  let pValsC := (ys.take spec.nP).map (interp V ρ)
  let fs := (ys.drop spec.nP).map (interp V ρ)
  obtain ⟨hDeq, hmcEq, hψEq, hDsId⟩ := cd.hRoot hck
  obtain ⟨mem, synTy, ci0, hmem, hsynTy, hci0, hmemSome, hIndMem, hlvls0, hds0, hnPc0, hnIdx0, _, _⟩ :=
    h.member_classes c hck
  rw [cd.hci] at hci0; cases hci0
  have hjD : j < cd.D.nctors cd.mc := by rw [← pr.hCtorsLen c hc]; exact hj
  obtain ⟨cvO, nPcO, nFO, hFindO, bsO, argsO, hStripO, _⟩ := cd.hOwn.ctorConcl cd.mc cd.hmc j hjD
  rw [← ctd.hCtorName, ctd.hCtorFind] at hFindO; cases hFindO
  rw [hnPc0] at hStripO
  obtain ⟨fvsAll, hopAll, hfvsAllLen⟩ := openPisAtFvars_of_stripPis (spec.nP + ctd.x.nF) 0 hStripO
  obtain ⟨mid, hopP, hopF⟩ := openPisAtFvars_add spec.nP ctd.x.nF 0 hopAll
  simp only [Nat.zero_add] at hopF
  obtain ⟨abC, resC, habCLen, hTVjaEq, hresDen, habCDoms⟩ := openPisAtFvars_denoteMeta hopAll hTVja
  -- Relate `mid` to `ctd.x.tyD` via `exprEqPW_openPisAtFvars_uInstPisWith`
  have hTyDEq : ExprEqPW mid ctd.x.tyD := by
    have huC : uInstPisWith w.g.params ctd.x.cv.type = some ctd.x.tyD := by
      have h1 := ctd.hRecChecked.2.1
      dsimp only [cd, ctd] at hmemSome hds0 ⊢
      simpa [Ix.Kernel.targetCtorAt, hmemSome, hds0] using h1
    exact exprEqPW_openPisAtFvars_uInstPisWith (ExprEqPW.refl ctd.x.cv.type) h.g_params_len
      (fun i a ha => by
        have hilt : i < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp ha).1
        have hpA : rb.paramAs[i]? = some (rb.paramAs[i]'(rb.hParamAsLen.symm ▸ hilt)) :=
          List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hilt)
        obtain ⟨dom, rfl⟩ := (rb.hParamsFvs i a (rb.paramAs[i]'(rb.hParamAsLen.symm ▸ hilt)) ha hpA).1
        exact ⟨dom, by simp⟩)
      hopP huC
  obtain ⟨xs1, leaf1, hopF1, _, hOpMatch1, hOpMatch2⟩ :=
    openPisAtFvars_exprEqPW ctd.x.nF hTyDEq ctd.hopD
  have hpairEq : (fvsAll.drop spec.nP, Expr.instSpine fvsAll (spec.nP + ctd.x.nF - 1)
      (Expr.mkAppN (.const (cd.D.member cd.mc) (ctd.x.cv.levelParams.map .param)) argsO)) = (xs1, leaf1) :=
    Option.some.inj (hopF.symm.trans hopF1)
  have hDropMap : (abC.drop spec.nP).map (·.2.2) = ctd.fBs.map (·.2.2) := by
    apply List.ext_getElem (by simp [habCLen, ctd.hfBsLen])
    intro q h1 h2
    have hq : q < ctd.x.nF := by simp [ctd.hfBsLen] at h2; exact h2
    rw [List.getElem_map, List.getElem_map]
    have hfv1 : (fvsAll.drop spec.nP)[q]? = some (fvsAll[spec.nP + q]'(by omega)) := by
      rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    have hxs1Eq : fvsAll.drop spec.nP = xs1 := (Prod.mk.inj hpairEq).1
    have hfv1' : xs1[q]? = some (fvsAll[spec.nP + q]'(by omega)) := hxs1Eq ▸ hfv1
    have hfv2 : ctd.dfvs[q]? = some (ctd.dfvs[q]'(by rw [openPisAtFvars_length ctd.hopD]; exact hq)) :=
      List.getElem?_eq_getElem (by rw [openPisAtFvars_length ctd.hopD]; exact hq)
    have hpw := hOpMatch1 q _ _ hfv1' hfv2
    have hden1 := (habCDoms (spec.nP + q) _ _ (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega))).2
    simp only [Nat.zero_add] at hden1
    have hden2 := (ctd.hfDoms q _ _ hfv2 (List.getElem?_eq_getElem (ctd.hfBsLen.symm ▸ hq))).2.2.2.2
    have hEq := ((denoteMeta_of_exprEqPW hpw).symm.trans hden1).symm.trans hden2
    simpa only [List.getElem_drop, Option.some.injEq] using hEq
  have hResCEq : resC = AnnotTerm.mkAppN (m.acval cd.ci.ind φC) (ctd.resParAs ++ ctd.resIdxAs) := by
    have hleafEq : ExprEqPW (Expr.instSpine fvsAll (spec.nP + ctd.x.nF - 1)
        (Expr.mkAppN (.const (cd.D.member cd.mc) (ctd.x.cv.levelParams.map .param)) argsO)) ctd.dres := by
      rw [(Prod.mk.inj hpairEq).2]; exact hOpMatch2
    have hdresDen : denoteMeta m.acval env φC (spec.nP + ctd.x.nF) ctd.dres =
        some (AnnotTerm.mkAppN (m.acval cd.ci.ind φC) (ctd.resParAs ++ ctd.resIdxAs)) := by
      obtain ⟨abD, raD, habDLen, htyDEq, hdresDen0, _⟩ := openPisAtFvars_denoteMeta ctd.hopD ctd.hTyDDen
      have h1 := (mkPisAV_eq_inv (by rw [ctd.hfBsLen, habDLen]) htyDEq).2
      rw [hψEq] at h1
      rwa [← h1] at hdresDen0
    simp only [Nat.zero_add] at hresDen
    exact Option.some.inj ((denoteMeta_of_exprEqPW hleafEq).symm.trans hresDen |>.symm.trans hdresDen)
  rw [hResCEq] at hTVjaEq
  -- Unpack `TeleFitPA` on `mkPisAV abC ...`
  have hysLen' : ys.length = spec.nP + ctd.x.nF := hysLen
  have hspAll := (teleFitPA_mkPisAV_inv (ab := abC) (by rw [habCLen, hysLen']) (hTVjaEq ▸ hfitC)).1
  have hysSplit : ys.map (interp V ρ) = pValsC ++ fs := by
    dsimp only [pValsC, fs]; rw [← List.map_append, List.take_append_drop]
  rw [hysSplit, show abC.map (·.2.2) = (abC.take spec.nP).map (·.2.2) ++ (abC.drop spec.nP).map (·.2.2) by
    rw [← List.map_append, List.take_append_drop]] at hspAll
  obtain ⟨hpSpAb, hfsSpAb⟩ := (spineFit_append_iff (by simp [pValsC, habCLen, hysLen'])).mp hspAll
  have hfsFit : SpineFit (consList pValsC ρ) (ctd.fBs.map (·.2.2)) fs := hDropMap ▸ hfsSpAb
  -- Extract `SpineFit ρ rb.paramAs pValsC` from `u.mp.type_wellDenotedV` + `rb.synOk` (works for `paramsBlind = true`!)
  have hpFit : SpineFit ρ rb.paramAs pValsC := by
    have hcvWd := u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) φC TVja hTVja ρ
    rw [hTVjaEq] at hcvWd
    have hBodyWd := (wellDenotedV_mkPisAV_elim hcvWd).2.1 (pValsC ++ fs)
      (by
        rw [show abC.map (·.2.2) = (abC.take spec.nP).map (·.2.2) ++ (abC.drop spec.nP).map (·.2.2) by
          rw [← List.map_append, List.take_append_drop]]
        exact (spineFit_append_iff (by simp [pValsC, habCLen, hysLen'])).mpr ⟨hpSpAb, hfsSpAb⟩)
    obtain ⟨mem', synTy', abSyn, hmem', _, hsynF, hsynLb, habSynLen, habSynPos, hsynDen, _,
      hmemIn, hParIff, _⟩ := rb.synOk c hck
    rw [hmem] at hmem'; cases hmem'
    let σAll := consList (pValsC ++ fs) ρ
    have hSpSyn := spineFit_of_wellDenoted_mkAppN_pos (ab := abSyn) (B := .sort (spec.resSort.eval φC))
      (τ := σAll) (ρ := σAll)
      (by rw [List.length_append, ctd.hResParLen, ctd.hResIdxLen, hnPc0, hnIdx0, habSynLen])
      habSynPos (hIndMem ▸ hBodyWd) (hmemIn σAll)
    have hSpSynPar := spineFit_take (i := spec.nP) hSpSyn (by rw [List.length_map, habSynLen]; omega)
    rw [← List.map_take, ← List.map_take, List.take_left' (by rw [ctd.hResParLen, hnPc0])] at hSpSynPar
    have hResParVal : ctd.resParAs.map (interp V σAll) = pValsC := by
      have hpValsCLen : pValsC.length = spec.nP := by simp [pValsC, hysLen']
      have hfsLen : fs.length = ctd.x.nF := by simp [fs, hysLen']
      obtain ⟨_, _, _, dfvs', dres', ws', hop', _, _, _, _, _, hParTake, _, _⟩ := ctd.hRecChecked
      have hdresEq : dres' = ctd.dres := (Prod.mk.inj (Option.some.inj (hop'.symm.trans ctd.hopD))).2
      have htake : ctd.dres.getAppArgs.take spec.nP = w.g.params := hdresEq ▸ hParTake hck
      apply List.ext_getElem (by rw [List.length_map, ctd.hResParLen, hnPc0, hpValsCLen])
      intro p h1 h2
      have hpLt : p < spec.nP := by rw [hpValsCLen] at h2; exact h2
      rw [List.getElem_map]
      have hArgP : ctd.dres.getAppArgs[p]? = some (w.g.params[p]'(h.g_params_len.symm ▸ hpLt)) := by
        rw [← List.getElem?_take_of_lt hpLt, htake, List.getElem?_eq_getElem (h.g_params_len.symm ▸ hpLt)]
      obtain ⟨domP, hParFv⟩ := (rb.hParamsFvs p _ (rb.paramAs[p]'(rb.hParamAsLen.symm ▸ hpLt))
        (List.getElem?_eq_getElem (h.g_params_len.symm ▸ hpLt))
        (List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hpLt))).1
      obtain ⟨rpA, hrpGet, hrpDen⟩ := denoteMetaSpine_getElem? ctd.hResArgsSp p _ hArgP
      rw [List.getElem?_append_left (by rw [ctd.hResParLen, hnPc0]; exact hpLt),
        List.getElem?_eq_getElem (by rw [ctd.hResParLen, hnPc0]; exact hpLt), Option.some.injEq] at hrpGet
      subst hrpGet
      rw [hParFv, denoteMeta_fvar, Option.some.injEq] at hrpDen
      rw [← hrpDen, interp_bvar]
      dsimp only [σAll]
      rw [show spec.nP + ctd.x.nF - 1 - p = (pValsC ++ fs).length - 1 - p by
        simp [hpValsCLen, hfsLen], consList_getElem _ _ _ (by simp [hpValsCLen, hfsLen]; omega),
        List.getElem_append_left (by omega)]
    rw [hResParVal] at hSpSynPar
    have hbvSyn := (bvarsBelow_mkPisAV (denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hsynF)
      hsynLb hsynDen)).1
    have hSpSynParρ : SpineFit ρ ((abSyn.take spec.nP).map (·.2.2)) pValsC := by
      refine (spineFit_congr_bvarsBelow (pre := []) (ρ₁ := σAll) (ρ₂ := ρ) fun q d hd => ?_).mp hSpSynPar
      rw [List.getElem?_map, List.getElem?_take] at hd
      split at hd
      · cases hp : abSyn[q]? with
        | none => simp [hp] at hd
        | some pq =>
          simp only [hp, Option.map_some, Option.some.injEq] at hd; subst hd
          simpa using hbvSyn q pq hp
      · exact nomatch hd
    exact (rb.hParamFit ρ pValsC).mpr ((hParIff ρ pValsC).mp hSpSynParρ)
  -- Constructor value and exact residual
  have hCtorVal : interp V ρ (AnnotTerm.mkAppN (m.acval ctd.x.cv.name φC) ys) = rb.D₀.inj φC c j fs := by
    rw [interp_mkAppN, ← List.foldl_map, hysSplit]
    have hSem := ((ctd.hSem ρ pValsC hpFit).2.2.2.1 fs hfsFit).2.2.2
    rw [hDeq, hmcEq, hψEq, hDsId ρ pValsC (by simp [pValsC, hysLen'])] at hSem
    exact hSem
  have hRestCEq : restC = AnnotTerm.mkAppN (m.acval cd.ci.ind φC)
      ((ctd.resParAs ++ ctd.resIdxAs).map (Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1))) := by
    have htele := piTeleAV_mkPisAV abC (AnnotTerm.mkAppN (m.acval cd.ci.ind φC) (ctd.resParAs ++ ctd.resIdxAs))
    have hreq := teleFitPA_rest_eq abC.length htele (by rw [habCLen, hysLen']) (hTVjaEq ▸ hfitC)
    rw [habCLen, ← hysLen, instSeqAV_mkAppN] at hreq
    have hHeadInst : Ix.Kernel.Model.AnnotTerm.instSeq ys (ys.length - 1) (m.acval cd.ci.ind φC) =
        m.acval cd.ci.ind φC := by
      have go : ∀ (ws : List AnnotTerm) (t : Nat),
          Ix.Kernel.Model.AnnotTerm.instSeq ws t (m.acval cd.ci.ind φC) = m.acval cd.ci.ind φC := by
        intro ws; induction ws with
        | nil => intro _; rfl
        | cons w ws ih =>
          intro t; rw [AnnotTerm.instSeq_cons, acval_inst_self_of m, ih]
      exact go ys (ys.length - 1)
    rw [hHeadInst] at hreq
    exact hreq
  exact ⟨abC, hTVjaEq, habCLen, hpSpAb, hpFit, hfsFit, hCtorVal, hRestCEq⟩

/-! ### 6.3: `aux_ctor_fields_fit` (for auxiliary / nested classes given pin agreement) -/

/-- For any class `c < w.g.cls.length` and constructor `j`, given `SpineFit ρ rb.paramAs pVals`
and parameter pin agreement `(ys.take cd.ci.nPc).map (interp V ρ) = cd.dsAs.map (interp V (consList pVals ρ))`,
a `TeleFitPA` fit of `ctd.x.cv.type` at `ψC` yields `SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs`
and constructor value `cd.D.inj ψC cd.mc j fs`. -/
theorem aux_ctor_fields_fit {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φC : LevelParam → Nat) (rb : RootBlockData u h φC)
    (pr : PrefixAndRecTyData u h φC rb)
    {c : Nat} (hc : c < w.g.cls.length)
    {j : Nat} (hj : j < (w.g.ctors.getD c []).length)
    {ρ : Nat → V} {pVals : List V} {ys : List AnnotTerm} {TVja restC : AnnotTerm}
    (hpFit : SpineFit ρ rb.paramAs pVals)
    (hysLen : ys.length = (pr.cdOf c hc).ci.nPc + (pr.ctdOf c hc j hj).x.nF)
    (hTVja : denoteMeta u.mp.base2.acval env
      (Level.substFn φC (pr.cdOf c hc).cvC.levelParams (pr.cdOf c hc).ci.lvls)
      0 (pr.ctdOf c hc j hj).x.cv.type = some TVja)
    (hfitC : TeleFitPA V ρ TVja ys restC)
    (hpAgree : (ys.take (pr.cdOf c hc).ci.nPc).map (interp V ρ) =
      (pr.cdOf c hc).dsAs.map (interp V (consList pVals ρ))) :
    let cd := pr.cdOf c hc
    let ctd := pr.ctdOf c hc j hj
    let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
    let fs := (ys.drop cd.ci.nPc).map (interp V ρ)
    SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs ∧
    interp V ρ (AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name ψC) ys) = cd.D.inj ψC cd.mc j fs := by
  let m := u.mp.base2
  let cd := pr.cdOf c hc
  let ctd := pr.ctdOf c hc j hj
  let ψC := Level.substFn φC cd.cvC.levelParams cd.ci.lvls
  let pValsC := (ys.take cd.ci.nPc).map (interp V ρ)
  let fs := (ys.drop cd.ci.nPc).map (interp V ρ)
  have hjD : j < cd.D.nctors cd.mc := by rw [← pr.hCtorsLen c hc]; exact hj
  obtain ⟨_, hCtorR⟩ := cd.hCtorReads
  obtain ⟨cvR, nPcR, nFR, hFindR, hnfR, hLpsAll, _, _⟩ := hCtorR cd.mc cd.hmc j hjD
  rw [← ctd.hCtorName, ctd.hCtorFind] at hFindR; cases hFindR
  obtain ⟨cvmC, capsmC, hFindM, hlpsEq⟩ := hLpsAll cd.mc cd.hmc
  rw [cd.hInd, cd.hFind] at hFindM; cases hFindM
  have hwfX := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind)
  have hlbX : ctd.x.cv.type.looseBVarsBounded 0 = true := hwfX.2.2.2.1
  have hnfX : ctd.x.cv.type.hasFvar = false := hwfX.1
  obtain ⟨cvO, nPcO, nFO, hFindO, bsO, argsO, hStripO, _⟩ := cd.hOwn.ctorConcl cd.mc cd.hmc j hjD
  rw [← ctd.hCtorName, ctd.hCtorFind] at hFindO; cases hFindO
  obtain ⟨abO, bodyO, hcvEqO, habOLen, _⟩ := denoteMeta_stripPis hStripO hTVja
  have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by
    rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
  have hbvAbO : ∀ q p, abO[q]? = some p → Term.bvarsBelow q p.2.2.erase := by
    have hbvAll := denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hnfX) hlbX (hcvEqO ▸ hTVja)
    have h1 := (bvarsBelow_mkPisAV hbvAll).1
    intro q p hp; simpa using h1 q p hp
  have hTyD : uInstPisWith cd.ci.ds
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls) = some ctd.x.tyD := by
    have hTyD0 := ctd.hRecChecked.2.1
    cases hmemC : cd.ci.member with
    | none =>
      dsimp only [cd, ctd] at hmemC ⊢
      simpa [Ix.Kernel.targetCtorAt, hmemC] using hTyD0
    | some mc0 =>
      have hck : c < spec.members.length := Classical.byContradiction fun hge => by
        obtain ⟨ci0, _, _, _, _, _, hci0, hnone, _⟩ := h.aux_classes c (by omega) hc
        rw [cd.hci] at hci0; cases hci0; rw [hnone] at hmemC; exact nomatch hmemC
      obtain ⟨mem, _, ci0, hmem0, _, hci0, _, hind0, hlvls0, _⟩ := h.member_classes c hck
      rw [cd.hci] at hci0; cases hci0
      obtain ⟨mem', hmem', _, _, _, _, hFindM', _⟩ := h.members_stored c hck
      rw [hmem0] at hmem'; cases hmem'
      rw [← hind0, cd.hFind] at hFindM'
      have hcvMEq : mem.cv = cd.cvC := by
        simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFindM'; exact hFindM'.1.symm
      have hlpsSpec : ctd.x.cv.levelParams = spec.lps :=
        hlpsEq.symm.trans (hcvMEq ▸ h.member_lps mem (List.mem_of_getElem? hmem0))
      rw [hlvls0, ← hlpsSpec, Ix.Kernel.Expr.instantiateLevelParams_self]
      dsimp only [cd, ctd] at hmemC ⊢
      simpa [Ix.Kernel.targetCtorAt, hmemC] using hTyD0
  have hnfXInst : (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls).hasFvar = false := by
    have go : ∀ e : Expr md, e.hasFvar = false →
        (e.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls).hasFvar = false := by
      intro e; induction e with
      | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
      | fvar _ _ => intro hf; simp [Expr.hasFvar] at hf
      | app f a ihf iha =>
        intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        simp [Expr.instantiateLevelParams, Expr.hasFvar, ihf hf.1, iha hf.2]
      | lam t b _ iht ihb | forallE t b _ iht ihb =>
        intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht hf.1, ihb hf.2]
      | letE t v b _ iht ihv ihb =>
        intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht hf.1.1, ihv hf.1.2, ihb hf.2]
      | proj _ _ s ihs => intro hf; exact ihs hf
    exact go _ hnfX
  have hlbXInst : (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls).looseBVarsBounded 0 = true :=
    looseBVarsBounded_instantiateLevelParams hlbX
  have hcvTyInst0 : denoteMeta m.acval env φC 0
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls) = some TVja := by
    rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φC 0 ctd.x.cv.type, ← hlpsEq]
    exact hTVja
  have hcvTyInstD : denoteMeta m.acval env φC spec.nP
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls) = some TVja :=
    denoteMeta_depth_of_closed m.acval_closed hnfXInst
      (fun k => denoteMeta_closed m.acval_erase m.cval_closed hnfXInst hlbXInst hcvTyInst0 1 k)
      hcvTyInst0 spec.nP
  obtain ⟨dsPis, hinstAt⟩ := uInstPisWith_eq_instPisAt cd.ci.ds hTyD
  obtain ⟨tyDA, hTyDDen0, hpeel⟩ :=
    Rules.denoteMeta_instPisAt_peel m.acval_closed (acval_inst_self_of m) cd.ci.ds hinstAt
      (Expr.WScoped.of_not_hasFvar hnfXInst)
      (fun a ha => ⟨(cd.hDsW a ha).1, (cd.hDsW a ha).2.1⟩)
      hcvTyInstD cd.hDsSp
  have hsplitO : abO = abO.take cd.ci.nPc ++ abO.drop cd.ci.nPc := (List.take_append_drop _ _).symm
  have hteleO : PiTeleAV cd.ci.nPc (mkPisAV abO bodyO)
      (((abO.take cd.ci.nPc).map (·.2.2)).reverse) (mkPisAV (abO.drop cd.ci.nPc) bodyO) := by
    have h1 := piTeleAV_mkPisAV (abO.take cd.ci.nPc) (mkPisAV (abO.drop cd.ci.nPc) bodyO)
    rw [← mkPisAV_append, ← hsplitO, List.length_take, habOLen,
      show min cd.ci.nPc (cd.ci.nPc + ctd.x.nF) = cd.ci.nPc by omega] at h1
    exact h1
  have hpeel' := peelPis_of_piTeleAV cd.ci.nPc hteleO hdsAsLen
  rw [← hcvEqO, hpeel] at hpeel'
  have htyDAEq : tyDA = Ix.Kernel.Model.AnnotTerm.instSeq cd.dsAs (cd.dsAs.length - 1)
      (mkPisAV (abO.drop cd.ci.nPc) bodyO) := by
    rw [hdsAsLen]; exact Option.some.inj hpeel'
  have htyDAEq2 : tyDA = mkPisAV ctd.fBs (AnnotTerm.mkAppN (m.acval cd.ci.ind ψC) (ctd.resParAs ++ ctd.resIdxAs)) :=
    Option.some.inj (hTyDDen0.symm.trans ctd.hTyDDen)
  obtain ⟨hfBsInstLen, hInstEq, hInstSp⟩ := mkPisAV_instSeq (V := V) cd.dsAs (abO.drop cd.ci.nPc) bodyO
  rw [hInstEq] at htyDAEq
  have hfBsEq : ctd.fBs = (abO.drop cd.ci.nPc).zipIdx.map fun p =>
      (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq cd.dsAs (cd.dsAs.length - 1 + p.2) p.1.2.2) := by
    have hlenF : ctd.fBs.length = ((abO.drop cd.ci.nPc).zipIdx.map fun p =>
        (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq cd.dsAs (cd.dsAs.length - 1 + p.2) p.1.2.2)).length := by
      rw [ctd.hfBsLen, List.length_map, List.length_zipIdx, List.length_drop, habOLen]
      dsimp only [cd, ctd]; omega
    exact (mkPisAV_eq_inv hlenF (htyDAEq2.symm.trans htyDAEq)).1
  -- Unpack `TeleFitPA` on `mkPisAV abO bodyO` and transport to `ctd.fBs`
  have hysLen' : ys.length = cd.ci.nPc + ctd.x.nF := hysLen
  have hpAgree' : pValsC = cd.dsAs.map (interp V (consList pVals ρ)) := hpAgree
  have hspAll := (teleFitPA_mkPisAV_inv (ab := abO) (by rw [habOLen, hysLen']) (hcvEqO ▸ hfitC)).1
  have hysSplit : ys.map (interp V ρ) = pValsC ++ fs := by
    dsimp only [pValsC, fs]; rw [← List.map_append, List.take_append_drop]
  rw [hysSplit, show abO.map (·.2.2) = (abO.take cd.ci.nPc).map (·.2.2) ++ (abO.drop cd.ci.nPc).map (·.2.2) by
    rw [← List.map_append, List.take_append_drop]] at hspAll
  have hfsSpO : SpineFit (consList pValsC ρ) ((abO.drop cd.ci.nPc).map (·.2.2)) fs :=
    ((spineFit_append_iff (by simp [pValsC, habOLen, hysLen']; dsimp only [cd, ctd]; omega)).mp hspAll).2
  have hfsSpO' : SpineFit (consList (cd.dsAs.map (interp V (consList pVals ρ))) (consList pVals ρ))
      ((abO.drop cd.ci.nPc).map (·.2.2)) fs := by
    rw [hpAgree'] at hfsSpO
    refine (spineFit_congr_bvarsBelow (pre := cd.dsAs.map (interp V (consList pVals ρ)))
      (ρ₁ := ρ) (ρ₂ := consList pVals ρ) fun i d hd => ?_).mp hfsSpO
    rw [List.getElem?_map, List.getElem?_drop] at hd
    cases hp : abO[cd.ci.nPc + i]? with
    | none => simp [hp] at hd
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at hd; subst hd
      have := hbvAbO (cd.ci.nPc + i) p hp
      rwa [show (cd.dsAs.map (interp V (consList pVals ρ))).length + i = cd.ci.nPc + i by
        simp [hdsAsLen]]
  have hFsFit : SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs := by
    rw [hfBsEq]
    exact (hInstSp (consList pVals ρ) fs).mpr hfsSpO'
  refine ⟨hFsFit, ?_⟩
  rw [interp_mkAppN, ← List.foldl_map, hysSplit, hpAgree']
  exact ((ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit).2.2.2

/-! ### 6.4: `nested_pin_agree` (all 3 Type Arms for `.nested lvls pins`!) -/

omit [SetTheory V] in
private theorem openRev_instantiateLevelParams' (ks : List LevelParam) (us : List Level) :
    ∀ (d n : Nat) (e : Expr md),
      Ix.Kernel.Verify.openRev d n (e.instantiateLevelParams ks us) =
        (Ix.Kernel.Verify.openRev d n e).instantiateLevelParams ks us := by
  intro d n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro e
    show (Ix.Kernel.Verify.openRev d n (e.instantiateLevelParams ks us)).instantiate1
        (.fvar (d + n) (.sort .zero)) 0 = _
    rw [ih, show (Ix.Kernel.Verify.openRev d (n + 1) e).instantiateLevelParams ks us =
        ((Ix.Kernel.Verify.openRev d n e).instantiate1 (.fvar (d + n) (.sort .zero)) 0).instantiateLevelParams ks us
        from rfl,
      Ix.Kernel.Expr.instantiateLevelParams_instantiate1 ks us (Ix.Kernel.Verify.openRev d n e) 0]
    rfl

omit [SetTheory V] in
private theorem expr_mkAppN_append (f : Expr md) :
    ∀ (xs ys : List (Expr md)), Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys
  | [], _ => rfl
  | x :: xs, ys => expr_mkAppN_append (.app f x) xs ys

omit [SetTheory V] in
private theorem exprEqPW_instSpine :
    ∀ (xs : List (Expr md)) (t : Nat) {e₁ e₂ : Expr md},
      ExprEqPW e₁ e₂ → ExprEqPW (Expr.instSpine xs t e₁) (Expr.instSpine xs t e₂)
  | [], _, _, _, h => h
  | x :: xs, t, _, _, h =>
    exprEqPW_instSpine xs (t - 1) (ExprEqPW.instantiate1 h (ExprEqPW.refl x) t)

private theorem wellDenotedV_congr_noBVar (e : AnnotTerm) {P : Nat → Prop} {σ σ' : Nat → V}
    (h : NoBVar P e) (hag : AgreeOff P σ σ') :
    WellDenotedV V σ e ↔ WellDenotedV V σ' e :=
  and_congr (WellDenoted_congr_noBVar e h hag) (AnnotValid_congr_noBVar e h hag)

omit [SetTheory V] in
private theorem exprEqPW_mkAppN_inv {f₁ f₂ : Expr md} {as₁ as₂ : List (Expr md)}
    (hf₁ : ∀ x y, f₁ ≠ .app x y) (hf₂ : ∀ x y, f₂ ≠ .app x y)
    (h : ExprEqPW (Expr.mkAppN f₁ as₁) (Expr.mkAppN f₂ as₂)) :
    ExprEqPW f₁ f₂ ∧ as₁.length = as₂.length ∧
    ∀ (i : Nat) a₁ a₂, as₁[i]? = some a₁ → as₂[i]? = some a₂ → ExprEqPW a₁ a₂ := by
  have go : ∀ (l₁ l₂ : List (Expr md)),
      ExprEqPW (Expr.mkAppN f₁ l₁.reverse) (Expr.mkAppN f₂ l₂.reverse) →
      ExprEqPW f₁ f₂ ∧ l₁.length = l₂.length ∧
      ∀ (i : Nat) a₁ a₂, l₁[i]? = some a₁ → l₂[i]? = some a₂ → ExprEqPW a₁ a₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ h0
      cases l₂ with
      | nil => exact ⟨h0, rfl, fun _ _ _ h1 _ => nomatch h1⟩
      | cons b l₂ =>
        rw [List.reverse_cons, expr_mkAppN_append] at h0
        simp only [List.reverse_nil, Expr.mkAppN] at h0
        cases hEq : f₁ with
        | app x y => exact absurd hEq (hf₁ x y)
        | _ => rw [hEq] at h0; exact False.elim h0
    | cons a l₁ ih =>
      intro l₂ h0
      cases l₂ with
      | nil =>
        rw [List.reverse_cons, expr_mkAppN_append] at h0
        simp only [List.reverse_nil, Expr.mkAppN] at h0
        cases hEq : f₂ with
        | app x y => exact absurd hEq (hf₂ x y)
        | _ => rw [hEq] at h0; exact False.elim h0
      | cons b l₂ =>
        rw [List.reverse_cons, expr_mkAppN_append, List.reverse_cons, expr_mkAppN_append] at h0
        simp only [Expr.mkAppN] at h0
        obtain ⟨hf, hlen, hrest⟩ := ih l₂ h0.1
        refine ⟨hf, by simp [hlen], fun i a₁ a₂ h1 h2 => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; exact h0.2
        | succ i => exact hrest i a₁ a₂ h1 h2
  have hrev := go as₁.reverse as₂.reverse (by simpa only [List.reverse_reverse] using h)
  refine ⟨hrev.1, by simpa using hrev.2.1, fun i a₁ a₂ h1 h2 => ?_⟩
  have hi1 : i < as₁.length := (List.getElem?_eq_some_iff.mp h1).1
  have hlenEq : as₁.length = as₂.length := by simpa using hrev.2.1
  refine hrev.2.2 (as₁.length - 1 - i) a₁ a₂ ?_ ?_
  · rw [List.getElem?_reverse (by omega)]; simpa [show as₁.length - 1 - (as₁.length - 1 - i) = i by omega] using h1
  · rw [List.getElem?_reverse (by omega), ← hlenEq]
    simpa [show as₁.length - 1 - (as₁.length - 1 - i) = i by omega] using h2

omit [SetTheory V] in
private theorem wrapT_mkAppN_inv {find? : Key md → Option (ConstantInfo md)}
    {f₁ f₂ : Expr md} {as₁ as₂ : List (Expr md)}
    (hf₁ : ∀ x y, f₁ ≠ .app x y) (hf₂ : ∀ x y, f₂ ≠ .app x y)
    (h : WrapT find? (Expr.mkAppN f₁ as₁) (Expr.mkAppN f₂ as₂)) :
    WrapT find? f₁ f₂ ∧ as₁.length = as₂.length ∧
    ∀ (i : Nat) a₁ a₂, as₁[i]? = some a₁ → as₂[i]? = some a₂ → WrapT find? a₁ a₂ := by
  have go : ∀ (l₁ l₂ : List (Expr md)),
      WrapT find? (Expr.mkAppN f₁ l₁.reverse) (Expr.mkAppN f₂ l₂.reverse) →
      WrapT find? f₁ f₂ ∧ l₁.length = l₂.length ∧
      ∀ (i : Nat) a₁ a₂, l₁[i]? = some a₁ → l₂[i]? = some a₂ → WrapT find? a₁ a₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ h0
      cases l₂ with
      | nil => exact ⟨h0, rfl, fun _ _ _ h1 _ => nomatch h1⟩
      | cons b l₂ =>
        rw [List.reverse_cons, expr_mkAppN_append] at h0
        simp only [List.reverse_nil, Expr.mkAppN] at h0
        cases h0 with
        | app _ _ => exact absurd rfl (hf₁ _ _)
    | cons a l₁ ih =>
      intro l₂ h0
      cases l₂ with
      | nil =>
        rw [List.reverse_cons, expr_mkAppN_append] at h0
        simp only [List.reverse_nil, Expr.mkAppN] at h0
        cases h0 with
        | app _ _ => exact absurd rfl (hf₂ _ _)
      | cons b l₂ =>
        rw [List.reverse_cons, expr_mkAppN_append, List.reverse_cons, expr_mkAppN_append] at h0
        simp only [Expr.mkAppN] at h0
        cases h0 with
        | app hf ha =>
          obtain ⟨hf', hlen, hrest⟩ := ih l₂ hf
          refine ⟨hf', by simp [hlen], fun i a₁ a₂ h1 h2 => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2; exact ha
          | succ i => exact hrest i a₁ a₂ h1 h2
  have hrev := go as₁.reverse as₂.reverse (by simpa only [List.reverse_reverse] using h)
  refine ⟨hrev.1, by simpa using hrev.2.1, fun i a₁ a₂ h1 h2 => ?_⟩
  have hi1 : i < as₁.length := (List.getElem?_eq_some_iff.mp h1).1
  have hlenEq : as₁.length = as₂.length := by simpa using hrev.2.1
  refine hrev.2.2 (as₁.length - 1 - i) a₁ a₂ ?_ ?_
  · rw [List.getElem?_reverse (by omega)]; simpa [show as₁.length - 1 - (as₁.length - 1 - i) = i by omega] using h1
  · rw [List.getElem?_reverse (by omega), ← hlenEq]
    simpa [show as₁.length - 1 - (as₁.length - 1 - i) = i by omega] using h2

omit [SetTheory V] in
private theorem wrapT_instSpine {find? : Key md → Option (ConstantInfo md)} :
    ∀ (xs ys : List (Expr md)) (t : Nat) {g d : Expr md},
      xs.length = ys.length →
      (∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → WrapT find? x y) →
      WrapT find? g d →
      WrapT find? (Expr.instSpine xs t g) (Expr.instSpine ys t d)
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | x :: xs, y :: ys, t, g, d, hl, hxy, h =>
    wrapT_instSpine xs ys (t - 1) (by simpa using hl)
      (fun i a b ha hb => hxy (i + 1) a b ha hb)
      (WrapT.instantiate1 (hxy 0 x y rfl rfl) h t)

omit [SetTheory V] in
private theorem closeTelescope_append :
    ∀ (bs₁ bs₂ : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md),
      Ix.Kernel.closeTelescope (bs₁ ++ bs₂) d body =
        Ix.Kernel.closeTelescope bs₁ d (Ix.Kernel.closeTelescope bs₂ (d + bs₁.length) body)
  | [], bs₂, d, body => by simp [Ix.Kernel.closeTelescope]
  | (dom, mb) :: bs₁, bs₂, d, body => by
    simp only [List.cons_append, Ix.Kernel.closeTelescope, List.length_cons]
    rw [closeTelescope_append bs₁ bs₂ (d + 1) body, show d + 1 + bs₁.length = d + (bs₁.length + 1) by omega]

private theorem teleFitPA_of_spineFit_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V} {xs : List AnnotTerm},
      xs.length = ab.length →
      SpineFit ρ (ab.map (·.2.2)) (xs.map (interp V ρ)) →
      ∃ rest, TeleFitPA V ρ (mkPisAV ab body) xs rest
  | [], body, _, [], _, _ => ⟨body, .nil⟩
  | [], _, _, _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _, _, [], hlen, _ => by simp at hlen
  | (u, v, A) :: ab, body, ρ, a :: xs, hlen, ⟨ha, hsp⟩ => by
    have hsp' : SpineFit ρ (((ab.zipIdx 0).map fun (p, j) => (p.1, p.2.1, p.2.2.inst a j)).map (·.2.2))
        (xs.map (interp V ρ)) := by
      have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (k : Nat) (pre ys : List V),
          pre.length = k →
          SpineFit (consList pre (cons (interp V ρ a) ρ)) (es.map (·.2.2)) ys →
          SpineFit (consList pre ρ) ((es.zipIdx k).map fun (p, j) => p.2.2.inst a j) ys := by
        intro es
        induction es with
        | nil => intro _ _ ys _ h; cases ys with | nil => trivial | cons _ _ => exact h.elim
        | cons e es ih =>
          intro k pre ys hpre h
          cases ys with
          | nil => exact h.elim
          | cons y ys =>
            refine ⟨?_, ?_⟩
            · have h1 : interp V (consList pre ρ) (e.2.2.inst a k) =
                  interp V (consList pre (cons (interp V ρ a) ρ)) e.2.2 := by
                rw [interp_inst, ← hpre, shiftE_consList, instE_consList_eq_cons, consList_cons]
              rw [h1]; exact h.1
            · have ih1 := ih (k + 1) (pre ++ [y]) ys (by simp [hpre])
                (by simpa [consList_append, consList_cons, consList_nil] using h.2)
              simpa [consList_append, consList_cons, consList_nil] using ih1
      have h0 := go ab 0 [] (xs.map (interp V ρ)) rfl (by simpa [consList] using hsp)
      simpa only [consList_nil, List.map_map, Function.comp_def] using h0
    obtain ⟨rest, htail⟩ := teleFitPA_of_spineFit_mkPisAV
      (ab := (ab.zipIdx 0).map fun (p, j) => (p.1, p.2.1, p.2.2.inst a j))
      (body := body.inst a ab.length) (ρ := ρ) (xs := xs)
      (by simp only [List.length_map, List.length_zipIdx]; simpa using hlen) hsp'
    refine ⟨rest, TeleFitPA.cons ha ?_⟩
    rw [mkPisAV_inst]; simpa only [Nat.zero_add] using htail

/-- **Nested pin agreement & context-guarded chain grading (`nested_pin_agree`)**:
for any auxiliary class `c ≥ spec.members.length` with `rl.fire = .nested lvls pins`, across ALL
3 Type Arms (`ExprEqPW`, `J.defeq`, and `WrapRel`) of `h.recs_ok c hc`, proves:
1. Level agreement (`lvls.length = cd.ci.lvls.length` and `∀ χ, lvls.map (Level.eval χ) = cd.ci.lvls.map (Level.eval χ)`).
2. Pin count (`pins.length = cd.ci.nPc`).
3. For every `i < cd.ci.nPc`, `openRev 0 rP (pins[i].instantiateLevelParams r.cv.levelParams us)` reads
   to `vpa` with context-guarded `WellDenotedV` chain grading (outer clause of `RecRuleLaw`).
4. For every `ρ`, `xsPre` (`xsPre.length = rP`), fitting `TVa` (so `preVals := xsPre.map (interp V ρ)`
   fits `pr.preBs`), `interp V ρ (instRevChain xsPre vpa) = interp V (consList (preVals.take spec.nP) ρ) cd.dsAs[i]`! -/
theorem nested_pin_agree_of {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    {c : Nat} (hc : c < w.g.cls.length) (hge : spec.members.length ≤ c)
    {r : UniformRecSpec md} {ci : TargetMajor md} {cvRi : ConstantVal md}
    {gty : Expr md}
    {rl : RecRule md} {lvls : List Level} {pins : List (Expr md)}
    (hr : spec.recs[c]? = some r)
    (hci : w.g.cls[c]? = some ci)
    (hrp : r.numRecParams = w.g.pre.length)
    (hmi : r.majorIdx = w.g.pre.length + ci.nIdx)
    (hccRi : ConstantValCheckJ (rulesJW (md := md)).toJudgements env ⟨r.cv.name, r.cv.levelParams, r.rawType⟩ cvRi)
    (hgt : Ix.Kernel.classGenRecTy w.g c = some gty)
    (htyArm :
      (∃ cvG, w.cvGs[c]? = some cvG ∧
        cvG.name = r.cv.name ∧ cvG.levelParams = r.cv.levelParams ∧
        ConstantValCheckJ (rulesJW (md := md)).toJudgements env ⟨r.cv.name, r.cv.levelParams, gty⟩ cvG ∧
        (ExprEqPW gty cvG.type ∨
         ((rulesJW (md := md)).defeq env 0 gty cvG.type ∧
          (ci.member = none → ∀ rl' ∈ r.rules, ∀ lvls' pins', rl'.fire = .nested lvls' pins' →
            lvls'.length = ci.lvls.length ∧
            (∀ χ : LevelParam → Nat, lvls'.map (Level.eval χ) = ci.lvls.map (Level.eval χ)) ∧
            pins'.length = ci.nPc ∧
            ∃ os restPre, openPisAtFvars r.numRecParams cvG.type 0 = some (os, restPre) ∧
              ∀ i, i < ci.nPc → ∃ d pin,
                ci.ds[i]? = some d ∧ pins'[i]? = some pin ∧
                (ExprEqPW (Expr.instSpine os (r.numRecParams - 1) pin) d ∨
                 (rulesJW (md := md)).defeq env r.numRecParams (Expr.instSpine os (r.numRecParams - 1) pin) d)))) ∧
        (rulesJW (md := md)).defeq env 0 cvRi.type cvG.type ∧
        r.cv.type = cvG.type) ∨
      (gty.hasFvar = false ∧ gty.looseBVarsBounded 0 = true ∧
        gty.allLevelParamsDefined r.cv.levelParams = true ∧
        gty.constsResolve env = true ∧
        Ix.Kernel.Semantics.WrapRel env.find? gty cvRi.type ∧
        Ix.Kernel.Semantics.letFree cvRi.type = true ∧
        r.cv.type = cvRi.type))
    (hrlMem : rl ∈ r.rules)
    (hfire : rl.fire = .nested lvls pins)
    (hpinWF : ∀ pin ∈ pins, pin.hasFvar = false ∧
      pin.allLevelParamsDefined r.cv.levelParams = true ∧
      pin.constsResolve env = true ∧
      pin.looseBVarsBounded r.numRecParams = true)
    (hstripR : ∃ pre dom body bm D,
      r.cv.type.stripPis r.majorIdx = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (r.majorIdx - r.numRecParams) 0) ++
          (List.range (r.majorIdx - r.numRecParams)).map
            (fun i => Expr.bvar (r.majorIdx - r.numRecParams - 1 - i)))
    (φ : LevelParam → Nat) {us : List Level} (_husLen : us.length = r.cv.levelParams.length)
    (rb : RootBlockData u h (canonLvl spec w (Level.substFn φ r.cv.levelParams us)))
    (pr : PrefixAndRecTyData u h (canonLvl spec w (Level.substFn φ r.cv.levelParams us)) rb) :
    let cd := pr.cdOf c hc
    lvls.length = cd.ci.lvls.length ∧
    (∀ χ : LevelParam → Nat, lvls.map (Level.eval χ) = cd.ci.lvls.map (Level.eval χ)) ∧
    pins.length = cd.ci.nPc ∧
    ∀ i, i < cd.ci.nPc → ∃ vpa : AnnotTerm,
      denoteMeta u.mp.base2.acval env φ r.numRecParams
        (Ix.Kernel.Verify.openRev 0 r.numRecParams
          ((pins.getD i default).instantiateLevelParams r.cv.levelParams us)) = some vpa ∧
      (∀ (ρ : Nat → V) (zs : List AnnotTerm) (TVa restR : AnnotTerm),
        zs.length = r.numRecParams →
        (∀ z ∈ zs, WellDenotedV V ρ z) →
        denoteMeta u.mp.base2.acval env φ 0
          (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
        TeleFitPA V ρ TVa zs restR →
        WellDenotedV V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain zs vpa)) ∧
      (∀ (ρ : Nat → V) (xsPre : List AnnotTerm) (TVa restR : AnnotTerm),
        xsPre.length = r.numRecParams →
        denoteMeta u.mp.base2.acval env φ 0
          (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
        TeleFitPA V ρ TVa xsPre restR →
        SpineFit ρ (pr.preBs.map (·.2.2)) (xsPre.map (interp V ρ)) →
        interp V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain xsPre vpa) =
          interp V (consList ((xsPre.map (interp V ρ)).take spec.nP) ρ) (cd.dsAs.getD i default)) := by
  intro cd
  let ψ := Level.substFn φ r.cv.levelParams us
  let φC := canonLvl spec w ψ
  let m := u.mp.base2
  have hciEq : cd.ci = ci := Option.some.inj (cd.hci.symm.trans hci)
  subst hciEq
  obtain ⟨ciA, _, _, _, _, _, hciA, hMemNone, _⟩ := h.aux_classes c hge hc
  rw [cd.hci] at hciA; cases hciA
  obtain ⟨preR, domR, bodyR, bmR, DR, hstripR0, hfnR, hargsR⟩ := hstripR
  have hrpEq : r.numRecParams = pr.preBs.length := hrp.trans pr.hPreLen
  have hleRM : r.numRecParams ≤ r.majorIdx := by omega
  have hdiffEq : r.majorIdx - r.numRecParams = cd.ci.nIdx := by omega
  -- `r.cv.type` WF & `Rules.Infer` across both arms
  have hRwf : r.cv.type.hasFvar = false ∧ r.cv.type.allLevelParamsDefined r.cv.levelParams = true ∧
      r.cv.type.constsResolve env = true ∧ r.cv.type.looseBVarsBounded 0 = true ∧
      ∃ st, Ix.Kernel.Rules.Infer env .full 0 r.cv.type st := by
    rcases htyArm with ⟨cvG, _, _, hgl, hccG, _, _, htyEq⟩ | ⟨_, _, _, _, _, _, htyEq⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ConstantValCheckJ.typeWF (judgeFrames_rulesJ env) hccG
      obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, st, _, hinf, _⟩, rfl⟩ := hccG
      rw [htyEq]; exact ⟨h1, h2, h3, h4, st, hinf⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ConstantValCheckJ.typeWF (judgeFrames_rulesJ env) hccRi
      obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, st, _, hinf, _⟩, rfl⟩ := hccRi
      rw [htyEq]; exact ⟨h1, h2, h3, h4, st, hinf⟩
  obtain ⟨hRnf, hRlps, _, hRlb, stR, hRinf⟩ := hRwf
  have hφCAg : ∀ p ∈ r.cv.levelParams, ψ p = φC p := by
    intro p hp
    simp only [φC, canonLvl, ← recLevelParams_eq h (List.mem_of_getElem? hr), hp, ↓reduceIte]
  -- Reading of `r.cv.type` at `φC` (and at `φ` with `us`)
  obtain ⟨r', tyRA, hr', htyRADen, htyRAOk⟩ := (pr.hRecTy c hc).2.2.2.2.2.2.2.2
  rw [hr] at hr'; cases hr'
  have htyRADenInst : denoteMeta m.acval env φ 0
      (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some tyRA := by
    rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 r.cv.type,
      denoteMeta_params_ext m hφCAg 0 r.cv.type hRlps]
    exact htyRADen
  -- Decompose `gty` via `classGenRecTy` + `stripPis_closeTelescope`
  have hgtyEq : pr.gtyOf c hc = gty := Option.some.inj ((pr.hRecTy c hc).1.symm.trans hgt)
  have hgtyStrip : ∃ preG domG bodyG, gty.stripPis r.majorIdx = some (preG, .forallE domG bodyG w.g.bm) ∧
      domG.getAppFn = .const cd.ci.ind cd.ci.lvls ∧
      domG.getAppArgs.length = cd.ci.nPc + cd.ci.nIdx ∧
      ∀ (i : Nat) (hi : i < cd.ci.nPc),
        denoteMeta m.acval env φC r.majorIdx
          (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1)
            (domG.getAppArgs.getD i default)) =
        some ((cd.dsAs.getD i default).liftN (w.g.slots.length + cd.ci.nIdx) 0) := by
    have hgt' := hgt
    unfold Ix.Kernel.classGenRecTy at hgt'
    cases hmaj : w.g.major c w.g.pre.length with
    | none => simp [hmaj] at hgt'
    | some pm =>
      obtain ⟨ifsG, majG⟩ := pm
      simp only [hmaj, bind, Option.bind_some, pure, Option.some.injEq] at hgt'
      obtain ⟨_, _, _, _, hifsGLen, hmajGEq⟩ := classGen_major_inv cd.hci hmaj
      have hlenPreIfs : (w.g.pre ++ ifsG.map w.g.binder).length = r.majorIdx := by
        simp [hmi, hifsGLen]
      have hgtyCT : gty = Ix.Kernel.closeTelescope (w.g.pre ++ ifsG.map w.g.binder) 0
          (.forallE majG
            ((Expr.mkAppN (w.g.motVar c) (ifsG ++ [.fvar (w.g.pre.length + ifsG.length) majG])).abstract1 r.majorIdx 0) w.g.bm) := by
        rw [← hgt', closeTelescope_append]
        simp only [Ix.Kernel.closeTelescope, hlenPreIfs, Nat.zero_add]
      have hst0 := stripPis_closeTelescope (w.g.pre ++ ifsG.map w.g.binder) 0
        (.forallE majG ((Expr.mkAppN (w.g.motVar c) (ifsG ++ [.fvar (w.g.pre.length + ifsG.length) majG])).abstract1 r.majorIdx 0) w.g.bm)
      rw [hlenPreIfs, ← hgtyCT] at hst0
      have habForall : ∀ (d n k : Nat) (A B : Expr md) (bm : BinderMeta),
          abstractRange d n k (.forallE A B bm) =
            .forallE (abstractRange d n k A) (abstractRange d n (k + 1) B) bm := by
        intro d n
        induction n generalizing d with
        | zero => intro _ _ _ _; rfl
        | succ n ih =>
          intro k A B bm
          simp only [abstractRange, ih (d + 1), Expr.abstract1]
          congr 2; omega
      rw [habForall] at hst0
      let domG := abstractRange 0 r.majorIdx 0 majG
      have hdomGEq : domG = Expr.mkAppN (.const cd.ci.ind cd.ci.lvls)
          ((cd.ci.ds ++ ifsG).map (abstractRange 0 r.majorIdx 0)) := by
        dsimp only [domG]; rw [hmajGEq, abstractRange_mkAppN, abstractRange_const]
      have hfnG : domG.getAppFn = .const cd.ci.ind cd.ci.lvls := by
        rw [hdomGEq, Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
      have hargsG : domG.getAppArgs = (cd.ci.ds ++ ifsG).map (abstractRange 0 r.majorIdx 0) := by
        rw [hdomGEq, Ix.Kernel.Expr.getAppArgs_mkAppN]; rfl
      have hargsGLen : domG.getAppArgs.length = cd.ci.nPc + cd.ci.nIdx := by
        rw [hargsG, List.length_map, List.length_append, cd.hDsLen, hifsGLen]
      -- Compute `denoteMeta` of `Expr.instSpine (openFvars 0 r.majorIdx) (r.majorIdx - 1) (domG.getAppArgs[i])`
      obtain ⟨fvsG, hopG, hfvsGLen⟩ := openPisAtFvars_of_stripPis r.majorIdx 0 hst0
      have hgtyDen := hgtyEq ▸ (pr.hRecTy c hc).2.2.2.1
      obtain ⟨abG, bodyG0, habGLen, hgtyAEq, hbodyGDen, _⟩ := openPisAtFvars_denoteMeta hopG hgtyDen
      simp only [Nat.zero_add] at hbodyGDen
      have hdomGOpenDen : denoteMeta m.acval env φC r.majorIdx
          (Expr.instSpine fvsG (r.majorIdx - 1) domG) =
          some (AnnotTerm.mkAppN (m.acval cd.ci.ind (Level.substFn φC cd.cvC.levelParams cd.ci.lvls))
            (cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
              (List.range cd.ci.nIdx).map fun k => AnnotTerm.bvar (cd.ci.nIdx - 1 - k))) := by
        have hshape := pr.hGtyAShape c hc
        rw [hgtyAEq] at hshape
        have hforallInst : ∀ (xs : List (Expr md)) (t : Nat) (A B : Expr md) (bm : BinderMeta),
            xs.length ≤ t + 1 →
            Expr.instSpine xs t (.forallE A B bm) =
              .forallE (Expr.instSpine xs t A) (Expr.instSpine xs (t + 1) B) bm := by
          intro xs; induction xs with
          | nil => intro _ _ _ _ _; rfl
          | cons x xs ih =>
            intro t A B bm hle
            cases xs with
            | nil => rfl
            | cons x' xs' =>
              cases t with
              | zero => simp at hle
              | succ t' => exact ih t' _ _ _ (by simp at hle ⊢; omega)
        let bodyG_raw := abstractRange 0 r.majorIdx 1
          ((Expr.mkAppN (w.g.motVar c) (ifsG ++ [.fvar (w.g.pre.length + ifsG.length) majG])).abstract1 r.majorIdx 0)
        have hbodyInst : Expr.instSpine fvsG (r.majorIdx - 1) (.forallE domG bodyG_raw w.g.bm) =
            .forallE (Expr.instSpine fvsG (r.majorIdx - 1) domG) (Expr.instSpine fvsG r.majorIdx bodyG_raw) w.g.bm := by
          cases hfvs : fvsG with
          | nil => rfl
          | cons x xs =>
            have hmPos : r.majorIdx = xs.length + 1 := by rw [hfvs] at hfvsGLen; simpa using hfvsGLen.symm
            rw [hmPos]; simpa using hforallInst (x :: xs) xs.length domG bodyG_raw w.g.bm (by simp)
        rw [hbodyInst] at hbodyGDen
        obtain ⟨daG, _, hdaG, _, rfl⟩ := denoteMeta_forallE_inv hbodyGDen
        have hlen1 : abG.length = (pr.preBs ++ (cd.idxBs.zipIdx.map fun (p : (Nat × Nat × AnnotTerm) × Nat) =>
            (0, pwBit φC (Ix.Kernel.Level.zeronessOf w.g.elim), p.1.2.2.liftN w.g.slots.length p.2))).length := by
          simp only [List.length_append, List.length_map, List.length_zipIdx, habGLen, hmi, cd.hIdxLen, pr.hPreLen]
        dsimp only at hshape
        rw [mkPisAV_append] at hshape
        have hresEq := (mkPisAV_eq_inv hlen1 hshape).2
        simp only [mkPisAV] at hresEq
        injection hresEq with _ _ hdomEq _
        rw [hdomEq] at hdaG
        exact hdaG
      refine ⟨_, domG, _, hst0, hfnG, hargsGLen, fun i hi => ?_⟩
      have hpwFvs : ∀ (k : Nat) (x y : Expr md),
          fvsG[k]? = some x → (Ix.Kernel.Verify.openFvars (md := md) 0 r.majorIdx)[k]? = some y →
          ExprEqPW x y := by
        intro k x y hx hy
        obtain ⟨d, rfl⟩ := openPisAtFvars_getElem? hopG hx
        have hk : k < r.majorIdx := by rw [← hfvsGLen]; exact (List.getElem?_eq_some_iff.mp hx).1
        rw [Ix.Kernel.Verify.openFvars_getElem? hk, Option.some.injEq] at hy
        subst hy; rfl
      have hpwInst : ∀ (xs ys : List (Expr md)) (t : Nat) (e : Expr md),
          xs.length = ys.length → (∀ (k : Nat) (x y : Expr md), xs[k]? = some x → ys[k]? = some y → ExprEqPW x y) →
          ExprEqPW (Expr.instSpine xs t e) (Expr.instSpine ys t e) := by
        intro xs
        induction xs with
        | nil => intro ys _ e hl _; cases ys with | nil => exact ExprEqPW.refl e | cons _ _ => simp at hl
        | cons x xs ih =>
          intro ys t e hl hxy
          cases ys with
          | nil => simp at hl
          | cons y ys =>
            have hstep : ExprEqPW (e.instantiate1 x t) (e.instantiate1 y t) :=
              ExprEqPW.instantiate1 (ExprEqPW.refl e) (hxy 0 x y rfl rfl) t
            exact ExprEqPW.trans
              (exprEqPW_instSpine xs (t - 1) hstep)
              (ih ys (t - 1) _ (by simpa using hl) (fun k a b ha hb => hxy (k + 1) a b ha hb))
      have hdomGOpenDen' : denoteMeta m.acval env φC r.majorIdx
          (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1) domG) =
          some (AnnotTerm.mkAppN (m.acval cd.ci.ind (Level.substFn φC cd.cvC.levelParams cd.ci.lvls))
            (cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
              (List.range cd.ci.nIdx).map fun k => AnnotTerm.bvar (cd.ci.nIdx - 1 - k))) :=
        (denoteMeta_of_exprEqPW (hpwInst fvsG (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1) domG
          (by simp [hfvsGLen]) hpwFvs)).symm.trans hdomGOpenDen
      rw [show domG = Expr.mkAppN domG.getAppFn domG.getAppArgs from (Ix.Kernel.Expr.mkAppN_getApp domG).symm,
        instSpine_mkAppN] at hdomGOpenDen'
      obtain ⟨_, argsA, _, hArgsSp, hAppEq⟩ := denoteMeta_mkAppN_inv hdomGOpenDen'
      have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
      have hArgsEq : argsA = cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
          (List.range cd.ci.nIdx).map fun k => AnnotTerm.bvar (cd.ci.nIdx - 1 - k) :=
        (AnnotTerm.mkAppN_inj hAppEq.symm (by
          rw [← denoteMetaSpine_length_eq hArgsSp, List.length_map, hargsGLen]; simp [hdsAsLen])).2
      subst hArgsEq
      have hiArg : i < domG.getAppArgs.length := by omega
      obtain ⟨aA, haGet, haDen⟩ := denoteMetaSpine_getElem? hArgsSp i _
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hiArg]; rfl)
      rw [List.getElem?_append_left (by simp [hdsAsLen]; exact hi),
        List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at haGet
      subst haGet
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiArg,
        List.getElem?_eq_getElem (by omega : i < cd.dsAs.length), Option.getD_some] using haDen
  obtain ⟨preG, domG, bodyG, hstripG, hfnG, hargsGLen, hdomGArgDen⟩ := hgtyStrip
  -- Open `r.cv.type` at `r.majorIdx = rP + nIdx`
  obtain ⟨fvsR, hopAllR, hfvsRLen⟩ := openPisAtFvars_of_stripPis r.majorIdx 0 hstripR0
  have hmI_eq : r.numRecParams + cd.ci.nIdx = r.majorIdx := by omega
  obtain ⟨midR, hopRP, hopRK⟩ := openPisAtFvars_add r.numRecParams cd.ci.nIdx 0 (hmI_eq ▸ hopAllR)
  simp only [Nat.zero_add] at hopRK
  let osR := fvsR.take r.numRecParams
  let ifsR := fvsR.drop r.numRecParams
  have hosRLen : osR.length = r.numRecParams := by simp [osR, hfvsRLen, hleRM]
  have hifsRLen : ifsR.length = cd.ci.nIdx := by simp [ifsR, hfvsRLen, hmi, hrp]
  have hfvsRSplit : osR ++ ifsR = fvsR := List.take_append_drop _ _
  have hosRShape : ∀ k, k < r.numRecParams → ∃ dom, osR[k]? = some (.fvar k dom) := by
    intro k hk
    have hget : osR[k]? = some (osR[k]'(hosRLen.symm ▸ hk)) := List.getElem?_eq_getElem (hosRLen.symm ▸ hk)
    obtain ⟨dom, heq⟩ := openPisAtFvars_getElem? hopRP hget
    simp only [Nat.zero_add] at heq
    exact ⟨dom, heq ▸ hget⟩
  have hosROk : ∀ o ∈ osR, Expr.WScoped r.numRecParams o ∧ o.looseBVarsBounded 0 = true := by
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
    have hk' : k < r.numRecParams := hosRLen ▸ hk
    obtain ⟨dom, hEq⟩ := hosRShape k hk'
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hEq
    have hwsAll := (openPisAtFvars_WScoped hopRP (Expr.WScoped.of_not_hasFvar hRnf)).1 k osR[k]
      (List.getElem?_eq_getElem hk)
    rw [hEq] at hwsAll ⊢
    exact ⟨by simp only [Expr.WScoped]; exact ⟨hk', hwsAll.mono (by omega)⟩, rfl⟩
  -- `openFvars` spine helper for pins: `pin` opens to `vpa` and `instSpine`
  have hpinOpenOfDen : ∀ (pin : Expr md) (hpinMem : pin ∈ pins),
      ∃ da vpa,
        denoteMeta m.acval env φC r.numRecParams (Expr.instSpine osR (r.numRecParams - 1) pin) = some da ∧
        denoteMeta m.acval env φC r.numRecParams (Ix.Kernel.Verify.openRev 0 r.numRecParams pin) = some vpa ∧
        da = Ix.Kernel.Model.AnnotTerm.instRevChain
          ((List.range r.numRecParams).map fun k => AnnotTerm.bvar (r.numRecParams - 1 - k)) vpa := by
    intro pin hpinMem
    obtain ⟨hpinF, hpinLps, _, hpinLb⟩ := hpinWF pin hpinMem
    -- Read `r.cv.type` at `r.majorIdx` to get `denoteMeta` of `Expr.instSpine osR (rP - 1) pin`
    obtain ⟨abRAll, bodyRA, _, _, hbodyRDen, _⟩ := openPisAtFvars_denoteMeta hopAllR htyRADen
    simp only [Nat.zero_add] at hbodyRDen
    have hforallInst : ∀ (xs : List (Expr md)) (t : Nat) (A B : Expr md) (bm : BinderMeta),
        xs.length ≤ t + 1 →
        Expr.instSpine xs t (.forallE A B bm) =
          .forallE (Expr.instSpine xs t A) (Expr.instSpine xs (t + 1) B) bm := by
      intro xs; induction xs with
      | nil => intro _ _ _ _ _; rfl
      | cons x xs ih =>
        intro t A B bm hle
        cases xs with
        | nil => rfl
        | cons x' xs' =>
          cases t with
          | zero => simp at hle
          | succ t' => exact ih t' _ _ _ (by simp at hle ⊢; omega)
    have hbodyInst : Expr.instSpine fvsR (r.majorIdx - 1) (.forallE domR bodyR bmR) =
        .forallE (Expr.instSpine fvsR (r.majorIdx - 1) domR) (Expr.instSpine fvsR r.majorIdx bodyR) bmR := by
      cases hfvs : fvsR with
      | nil => rfl
      | cons x xs =>
        have hmPos : r.majorIdx = xs.length + 1 := by rw [hfvs] at hfvsRLen; simpa using hfvsRLen.symm
        rw [hmPos]; simpa using hforallInst (x :: xs) xs.length domR bodyR bmR (by simp)
    rw [hbodyInst] at hbodyRDen
    obtain ⟨domRA, _, hdomRDen, _, _⟩ := denoteMeta_forallE_inv hbodyRDen
    rw [show domR = Expr.mkAppN domR.getAppFn domR.getAppArgs from (Ix.Kernel.Expr.mkAppN_getApp domR).symm,
      instSpine_mkAppN] at hdomRDen
    obtain ⟨_, rArgAs, _, hRArgsSp, _⟩ := denoteMeta_mkAppN_inv hdomRDen
    have hpinLiftMem : pin.liftLooseBVars cd.ci.nIdx 0 ∈ domR.getAppArgs := by
      rw [hargsR, hdiffEq]; exact List.mem_append_left _ (List.mem_map_of_mem hpinMem)
    have hpinOpenEq : Expr.instSpine fvsR (r.majorIdx - 1) (pin.liftLooseBVars cd.ci.nIdx 0) =
        Expr.instSpine osR (r.numRecParams - 1) pin := by
      rw [← hfvsRSplit, ← hmI_eq, ← hosRLen, ← hifsRLen]
      exact instSpine_append_liftLooseBVars (fun x hx => (hosROk x hx).2) (by rwa [hosRLen])
    obtain ⟨idxP, hidxPLt, hidxPEq⟩ := List.mem_iff_getElem.mp hpinLiftMem
    obtain ⟨daLift, _, hdaLiftDen⟩ := denoteMetaSpine_getElem? hRArgsSp idxP _
      (by rw [List.getElem?_map, List.getElem?_eq_getElem hidxPLt, hidxPEq, Option.map_some, hpinOpenEq])
    have hpinOpenWs : Expr.WScoped r.numRecParams (Expr.instSpine osR (r.numRecParams - 1) pin) := by
      have go : ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md),
          (∀ x ∈ xs, Expr.WScoped r.numRecParams x) → Expr.WScoped r.numRecParams e →
          Expr.WScoped r.numRecParams (Expr.instSpine xs t e) := by
        intro xs; induction xs with
        | nil => intro _ _ _ he; exact he
        | cons x xs ih =>
          intro t e hxs he
          exact ih (t - 1) _ (fun z hz => hxs z (.tail _ hz))
            (Expr.WScoped.instantiate1_gen (hxs x (.head _)) t he)
      exact go osR (r.numRecParams - 1) pin (fun x hx => (hosROk x hx).1) (Expr.WScoped.of_not_hasFvar hpinF)
    have hweak := denoteMeta_weaken_add_acval (env := env) (φ := φC) m.acval_closed cd.ci.nIdx hpinOpenWs
    rw [hmI_eq, hdaLiftDen] at hweak
    obtain ⟨da, hdaDen, _⟩ := Option.map_eq_some_iff.mp hweak.symm
    -- Relate `da` to `openRev 0 r.numRecParams pin` via `denoteMeta_openRev` + `denoteMeta_openRev_base`
    have hainst : ∀ (n : Key md) (χ : LevelParam → Nat) (y : AnnotTerm) (k : Nat),
        (m.acval n χ).inst y k = m.acval n χ := fun n χ y k =>
      AnnotTerm.inst_eq_self (m.acval n χ)
        (Term.bvarsBelow.mono (Nat.zero_le k) (m.acval_erase n χ ▸ m.cval_closed n χ)) y
    let vs := (List.range r.numRecParams).map fun k => AnnotTerm.bvar (r.numRecParams - 1 - k)
    have hspVs : DenoteMetaSpine m.acval env φC r.numRecParams osR vs := by
      have go : ∀ (k : Nat) (os' : List (Expr md)) (vs' : List AnnotTerm),
          os'.length = r.numRecParams - k →
          vs' = (List.range (r.numRecParams - k)).map (fun q => AnnotTerm.bvar (r.numRecParams - 1 - (k + q))) →
          (∀ q, q < os'.length → ∃ dom, os'[q]? = some (.fvar (k + q) dom)) →
          DenoteMetaSpine m.acval env φC r.numRecParams os' vs' := by
        intro k os'
        induction os' generalizing k with
        | nil =>
          intro vs' hlen hvs _
          rw [← hlen] at hvs; subst hvs; exact .nil
        | cons o rest ih =>
          intro vs' hlen hvs hsh
          have hlt : k < r.numRecParams := by simp at hlen; omega
          obtain ⟨dom, hoEq⟩ := hsh 0 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hoEq
          subst hoEq
          have hsub : r.numRecParams - k = (r.numRecParams - (k + 1)) + 1 := by omega
          rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map] at hvs
          subst hvs
          refine DenoteMetaSpine.cons (by simp [denoteMeta]) ?_
          refine ih (k + 1) _ (by simp at hlen; omega) ?_ (fun q hq => ?_)
          · apply List.map_congr_left; intro q _; simp only [Function.comp_apply]; congr 1; omega
          · obtain ⟨d', hd'⟩ := hsh (q + 1) (by simp; omega)
            exact ⟨d', by simpa [show k + (q + 1) = k + 1 + q by omega] using hd'⟩
      exact go 0 osR vs (by simp [hosRLen]) (by simp [vs]) (fun q hq => by
        simpa using hosRShape q (hosRLen ▸ hq))
    have hfbPin : pin.fvarsBelow r.numRecParams := by
      have go : ∀ e : Expr md, e.hasFvar = false → e.fvarsBelow r.numRecParams := by
        intro e; induction e with
        | fvar _ _ => intro hf; simp [Expr.hasFvar] at hf
        | app f a ihf iha =>
          intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf; exact ⟨ihf hf.1, iha hf.2⟩
        | lam t b _ iht ihb | forallE t b _ iht ihb =>
          intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf; exact ⟨iht hf.1, ihb hf.2⟩
        | letE t v b _ iht ihv ihb =>
          intro hf; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
          exact ⟨iht hf.1.1, ihv hf.1.2, ihb hf.2⟩
        | proj _ _ e ihe => intro hf; exact ihe hf
        | _ => intro _; trivial
      exact go pin hpinF
    have hrev := Ix.Kernel.Model.Rules.denoteMeta_openRev (env := env) (φ := φC)
      m.acval_closed hainst osR hosROk hfbPin (by simpa [hosRLen] using hpinLb) hspVs
    have hbase := Ix.Kernel.Model.Rules.denoteMeta_openRev_base (env := env) (φ := φC)
      m.acval_closed m.acval_erase m.cval_closed hpinF hpinLb r.numRecParams
    rw [← expr_instSpine_eq_instSeq, hosRLen, hdaDen, hbase] at hrev
    obtain ⟨vpa, hvpaDen, hdaEq⟩ := Option.map_eq_some_iff.mp hrev.symm
    exact ⟨da, vpa, hdaDen, hvpaDen, hdaEq.symm⟩
  -- Outer grading helper (uniform across all 3 Type Arms via `nestedPinGrade_of_infer`!)
  have hPinGrade : ∀ (pin : Expr md) (hpinMem : pin ∈ pins) (vpa : AnnotTerm),
      denoteMeta m.acval env φC r.numRecParams (Ix.Kernel.Verify.openRev 0 r.numRecParams pin) = some vpa →
      denoteMeta m.acval env φ r.numRecParams
        (Ix.Kernel.Verify.openRev 0 r.numRecParams (pin.instantiateLevelParams r.cv.levelParams us)) = some vpa ∧
      ∀ (ρ : Nat → V) (zs : List AnnotTerm) (TVa restR : AnnotTerm),
        zs.length = r.numRecParams →
        (∀ z ∈ zs, WellDenotedV V ρ z) →
        denoteMeta m.acval env φ 0 (r.cv.type.instantiateLevelParams r.cv.levelParams us) = some TVa →
        TeleFitPA V ρ TVa zs restR →
        WellDenotedV V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain zs vpa) := by
    intro pin hpinMem vpa hvpaDen
    obtain ⟨hpinF, hpinLps, _, hpinLb⟩ := hpinWF pin hpinMem
    have hopenLps : (Ix.Kernel.Verify.openRev 0 r.numRecParams pin).allLevelParamsDefined r.cv.levelParams = true := by
      have go : ∀ (n : Nat) (e : Expr md), e.allLevelParamsDefined r.cv.levelParams = true →
          (Ix.Kernel.Verify.openRev 0 n e).allLevelParamsDefined r.cv.levelParams = true := by
        intro n; induction n with
        | zero => intro _ he; exact he
        | succ n ih =>
          intro e he
          exact Ix.Kernel.Expr.allLevelParamsDefined_instantiate1 (by rfl) 0 (ih e he)
      exact go r.numRecParams pin hpinLps
    have hvpaInst : denoteMeta m.acval env φ r.numRecParams
        (Ix.Kernel.Verify.openRev 0 r.numRecParams (pin.instantiateLevelParams r.cv.levelParams us)) = some vpa := by
      rw [openRev_instantiateLevelParams',
        denoteMeta_instLevels (acvalParamsAt_of_core m) φ r.numRecParams,
        denoteMeta_params_ext m hφCAg r.numRecParams _ hopenLps]
      exact hvpaDen
    refine ⟨hvpaInst, fun ρ zs TVa restR hzsLen hzsWd hTVaDen hfit => ?_⟩
    have hTVaEq : TVa = tyRA := Option.some.inj (hTVaDen.symm.trans htyRADenInst)
    subst TVa
    obtain ⟨abRP, bodyRP, habRPLen, htyRAEq, _, _⟩ := openPisAtFvars_denoteMeta hopRP htyRADen
    have htowerP : PiTeleAV r.numRecParams tyRA ((abRP.map (·.2.2)).reverse) bodyRP := by
      have h1 := piTeleAV_mkPisAV abRP bodyRP
      rw [← htyRAEq, habRPLen] at h1; exact h1
    exact nestedPinGrade_of_infer u.mp (φ := φC) hleRM hRnf hRlb hRinf hstripR0 hfnR hargsR
      htyRADen htowerP hpinMem hpinF hpinLb hvpaDen hzsLen hzsWd hfit
  -- Now dispatch the 3 Type Arms for level agreement, `pins.length = ci.nPc`, and pin value agreement!
  rcases htyArm with ⟨cvG, _, _, _, _, hgeArm, _, htyEq⟩ | ⟨_, _, _, _, hWrap, hLf, htyEq⟩
  · rcases hgeArm with hEqPW | ⟨_, hPinsDef⟩
    · -- **Type Arm 1a (`ExprEqPW gty cvG.type`)**
      rw [← htyEq] at hEqPW
      obtain ⟨preG', bodyG', hstripG', _, hEqBody, _⟩ := ExprEqPW.stripPis hEqPW.symm hstripR0
      rw [hstripG, Option.some.injEq, Prod.mk.injEq] at hstripG'
      obtain ⟨_, hbodyEq⟩ := hstripG'
      cases hbodyEq
      have hDomEq : ExprEqPW domR domG := hEqBody.1
      rw [show domR = Expr.mkAppN (.const DR lvls) domR.getAppArgs by
          rw [← hfnR]; exact (Ix.Kernel.Expr.mkAppN_getApp domR).symm,
        show domG = Expr.mkAppN (.const cd.ci.ind cd.ci.lvls) domG.getAppArgs by
          rw [← hfnG]; exact (Ix.Kernel.Expr.mkAppN_getApp domG).symm] at hDomEq
      obtain ⟨hFnEq, hArgsLenEq, hArgsEq⟩ := exprEqPW_mkAppN_inv
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) hDomEq
      obtain ⟨_, hLvlsLen, hLvlsEv⟩ := hFnEq
      have hPinsLen : pins.length = cd.ci.nPc := by
        rw [hargsR, hdiffEq, List.length_append, List.length_map, List.length_map,
          List.length_range, hargsGLen] at hArgsLenEq
        omega
      refine ⟨hLvlsLen, hLvlsEv, hPinsLen, fun i hi => ?_⟩
      have hpinMem : pins.getD i default ∈ pins := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem (by omega)
      obtain ⟨da, vpa, hdaDen, hvpaDen, _⟩ := hpinOpenOfDen _ hpinMem
      obtain ⟨hvpaInst, hgr⟩ := hPinGrade _ hpinMem vpa hvpaDen
      refine ⟨vpa, hvpaInst, hgr, fun ρ xsPre TVa restR hxsLen hTVaDen _ hpreFit => ?_⟩
      -- `ExprEqPW (pins[i].liftLooseBVars nIdx 0) domG.getAppArgs[i]` → `da = cd.dsAs[i].liftN Δ 0`
      have hArgPw : ExprEqPW ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0)
          (domG.getAppArgs.getD i default) := by
        have h1 : domR.getAppArgs[i]? = some ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0) := by
          rw [hargsR, hdiffEq, List.getElem?_append_left (by simp [hPinsLen]; exact hi),
            List.getElem?_map, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]
        have h2 : domG.getAppArgs[i]? = some (domG.getAppArgs.getD i default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        exact hArgsEq i _ _ h1 h2
      have hOpenOpenEq : ExprEqPW (Expr.instSpine osR (r.numRecParams - 1) (pins.getD i default))
          (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1)
            (domG.getAppArgs.getD i default)) := by
        have h1 := exprEqPW_instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1) hArgPw
        have hsplitF : Ix.Kernel.Verify.openFvars (md := md) 0 r.majorIdx =
            Ix.Kernel.Verify.openFvars 0 r.numRecParams ++
              Ix.Kernel.Verify.openFvars r.numRecParams cd.ci.nIdx := by
          have go : ∀ (d a b : Nat),
              Ix.Kernel.Verify.openFvars (md := md) d (a + b) =
                Ix.Kernel.Verify.openFvars d a ++ Ix.Kernel.Verify.openFvars (d + a) b := by
            intro d a; induction a generalizing d with
            | zero => intro _; simp [Ix.Kernel.Verify.openFvars]
            | succ a ih =>
              intro b
              rw [show a + 1 + b = (a + b) + 1 by omega, Ix.Kernel.Verify.openFvars_succ,
                Ix.Kernel.Verify.openFvars_succ, List.cons_append, ih (d + 1) b,
                show d + 1 + a = d + (a + 1) by omega]
          rw [← hmI_eq]; simpa using go 0 r.numRecParams cd.ci.nIdx
        have hliftEq : Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1)
            ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0) =
            Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.numRecParams) (r.numRecParams - 1)
              (pins.getD i default) := by
          rw [hsplitF, ← hmI_eq]
          have := instSpine_append_liftLooseBVars
            (xs := Ix.Kernel.Verify.openFvars (md := md) 0 r.numRecParams)
            (ys := Ix.Kernel.Verify.openFvars (md := md) r.numRecParams cd.ci.nIdx)
            (p := pins.getD i default)
            (Ix.Kernel.Verify.openFvars_bounded 0 r.numRecParams)
            (by rw [Ix.Kernel.Verify.openFvars_length]; exact (hpinWF _ hpinMem).2.2.2)
          simpa only [Ix.Kernel.Verify.openFvars_length] using this
        rw [hliftEq] at h1
        have hpwOs : ExprEqPW (Expr.instSpine osR (r.numRecParams - 1) (pins.getD i default))
            (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.numRecParams) (r.numRecParams - 1)
              (pins.getD i default)) := by
          have go : ∀ (xs ys : List (Expr md)) (t : Nat) (e : Expr md),
              xs.length = ys.length → (∀ (k : Nat) (a b : Expr md), xs[k]? = some a → ys[k]? = some b → ExprEqPW a b) →
              ExprEqPW (Expr.instSpine xs t e) (Expr.instSpine ys t e) := by
            intro xs; induction xs with
            | nil => intro ys _ e hl _; cases ys with | nil => exact ExprEqPW.refl e | cons _ _ => simp at hl
            | cons x xs ih =>
              intro ys t e hl hxy; cases ys with
              | nil => simp at hl
              | cons y ys =>
                exact ExprEqPW.trans
                  (exprEqPW_instSpine xs (t - 1) (ExprEqPW.instantiate1 (ExprEqPW.refl e) (hxy 0 x y rfl rfl) t))
                  (ih ys (t - 1) _ (by simpa using hl) (fun k a b ha hb => hxy (k + 1) a b ha hb))
          exact go osR (Ix.Kernel.Verify.openFvars 0 r.numRecParams) (r.numRecParams - 1) _
            (by simp [hosRLen]) (fun k a b ha hb => by
              obtain ⟨d, rfl⟩ := openPisAtFvars_getElem? hopRP ha
              have hk : k < r.numRecParams := by rw [← hosRLen]; exact (List.getElem?_eq_some_iff.mp ha).1
              rw [Ix.Kernel.Verify.openFvars_getElem? hk, Option.some.injEq] at hb; subst hb; rfl)
        exact ExprEqPW.trans hpwOs h1
      have hdaLiftEq : da.liftN cd.ci.nIdx 0 = (cd.dsAs.getD i default).liftN (w.g.slots.length + cd.ci.nIdx) 0 := by
        have hpinOpenWs : Expr.WScoped r.numRecParams (Expr.instSpine osR (r.numRecParams - 1) (pins.getD i default)) := by
          have go : ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md),
              (∀ x ∈ xs, Expr.WScoped r.numRecParams x) → Expr.WScoped r.numRecParams e →
              Expr.WScoped r.numRecParams (Expr.instSpine xs t e) := by
            intro xs; induction xs with
            | nil => intro _ _ _ he; exact he
            | cons x xs ih =>
              intro t e hxs he
              exact ih (t - 1) _ (fun z hz => hxs z (.tail _ hz))
                (Expr.WScoped.instantiate1_gen (hxs x (.head _)) t he)
          exact go osR (r.numRecParams - 1) _ (fun x hx => (hosROk x hx).1)
            (Expr.WScoped.of_not_hasFvar (hpinWF _ hpinMem).1)
        have hweak := denoteMeta_weaken_add_acval (env := env) (φ := φC) m.acval_closed cd.ci.nIdx hpinOpenWs
        rw [hmI_eq, hdaDen, Option.map_some] at hweak
        have h2 := (denoteMeta_of_exprEqPW hOpenOpenEq).trans (hdomGArgDen i hi)
        exact Option.some.inj (hweak.symm.trans h2)
      rw [interp_instRevChain_eq_instSpine m (hpinWF _ hpinMem).1 (hpinWF _ hpinMem).2.2.2
        hosRLen hosRShape hosROk hvpaDen hdaDen hxsLen]
      let preVals := xsPre.map (interp V ρ)
      have hpreLen : preVals.length = spec.nP + w.g.slots.length := by
        simp [preVals, hxsLen, hrpEq, pr.hPreLenEq]
      have hpreSplit : preVals = preVals.take spec.nP ++ preVals.drop spec.nP :=
        (List.take_append_drop _ _).symm
      have hslotLen : (preVals.drop spec.nP).length = w.g.slots.length := by simp [hpreLen]
      let dummy : List V := List.replicate cd.ci.nIdx pt
      have hdummyLen : dummy.length = cd.ci.nIdx := by simp [dummy]
      have hL := interp_liftN_consList (V := V) da dummy (consList preVals ρ)
      rw [hdummyLen, hdaLiftEq] at hL
      have hR := interp_liftN_consList (V := V) (cd.dsAs.getD i default) (preVals.drop spec.nP ++ dummy)
        (consList (preVals.take spec.nP) ρ)
      rw [List.length_append, hslotLen, hdummyLen, consList_append, ← consList_append (preVals.take spec.nP),
        ← hpreSplit] at hR
      -- `hL : interp (consList dummy (consList preVals ρ)) ... = interp (consList preVals ρ) da`
      -- `hR : interp (consList dummy (consList preVals ρ)) ... = interp (consList (preVals.take spec.nP) ρ) dsAs[i]`
      exact hL.symm.trans (by rw [← hR])
    · -- **Type Arm 1b (`J.defeq env 0 gty cvG.type` with explicit pin witness)**
      obtain ⟨hLvlsLen, hLvlsEv, hPinsLen, osD, restPreD, hosD, hPinRel⟩ :=
        hPinsDef hMemNone rl hrlMem lvls pins hfire
      rw [← htyEq] at hosD
      have hosEq : osD = osR := (Prod.mk.inj (Option.some.inj (hosD.symm.trans hopRP))).1
      subst hosEq
      refine ⟨hLvlsLen, hLvlsEv, hPinsLen, fun i hi => ?_⟩
      obtain ⟨d, pin, hdGet, hpinGet, hrel⟩ := hPinRel i hi
      have hpinEq : pins.getD i default = pin := by
        rw [List.getD_eq_getElem?_getD, hpinGet, Option.getD_some]
      have hpinMem : pin ∈ pins := List.mem_of_getElem? hpinGet
      obtain ⟨da, vpa, hdaDen, hvpaDen, hdaRevEq⟩ := hpinOpenOfDen pin hpinMem
      obtain ⟨hvpaInst, hgr⟩ := hPinGrade pin hpinMem vpa hvpaDen
      refine ⟨vpa, hpinEq.symm ▸ hvpaInst, hgr, fun ρ xsPre TVa restR hxsLen hTVaDen hfitPre hpreFit => ?_⟩
      rw [interp_instRevChain_eq_instSpine m (hpinWF pin hpinMem).1 (hpinWF pin hpinMem).2.2.2
        hosRLen hosRShape hosROk hvpaDen hdaDen hxsLen]
      let preVals := xsPre.map (interp V ρ)
      have hpreLen : preVals.length = spec.nP + w.g.slots.length := by
        simp [preVals, hxsLen, hrpEq, pr.hPreLenEq]
      have hpreSplit : preVals = preVals.take spec.nP ++ preVals.drop spec.nP :=
        (List.take_append_drop _ _).symm
      have hslotLen : (preVals.drop spec.nP).length = w.g.slots.length := by simp [hpreLen]
      have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
      obtain ⟨dA, hdAGet, hdADen0⟩ := denoteMetaSpine_getElem? cd.hDsSp i d hdGet
      have hdAEq : cd.dsAs.getD i default = dA := by
        rw [List.getD_eq_getElem?_getD, hdAGet, Option.getD_some]
      have hdW := cd.hDsW d (List.mem_of_getElem? hdGet)
      have hdADen : denoteMeta m.acval env φC r.numRecParams d = some (dA.liftN w.g.slots.length 0) := by
        have hweak := denoteMeta_weaken_add_acval (env := env) (φ := φC) m.acval_closed w.g.slots.length hdW.1
        rw [show spec.nP + w.g.slots.length = r.numRecParams by have := pr.hPreLenEq; omega, hdADen0, Option.map_some] at hweak
        exact hweak
      have hdaValEq : interp V (consList preVals ρ) da =
          interp V (consList preVals ρ) (dA.liftN w.g.slots.length 0) := by
        rcases hrel with hpw | hdef
        · have heq := Option.some.inj (hdaDen.symm.trans ((denoteMeta_of_exprEqPW hpw).trans hdADen))
          rw [heq]
        · -- Pointwise `Rules.DefEq` soundness at `σ := fun q => preVals.getD q pt`
          let σ : Nat → V := fun q => preVals.getD q pt
          let ρσ : Nat → V := fun q => σ (r.numRecParams - 1 - q)
          have hpreLenRP : preVals.length = r.numRecParams := by simp [preVals, hxsLen]
          have hAgreeRP : AgreeOff (r.numRecParams ≤ ·) (consList preVals ρ) ρσ := fun q hq => by
            have hq' : q < r.numRecParams := Nat.lt_of_not_le hq
            dsimp only [ρσ, σ]
            conv => lhs; rw [show q = preVals.length - 1 - (r.numRecParams - 1 - q) by omega]
            rw [consList_getElem _ _ _ (by omega), List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hPinWs : Expr.WScoped r.numRecParams (Expr.instSpine osR (r.numRecParams - 1) pin) := by
            have go : ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md),
                (∀ x ∈ xs, Expr.WScoped r.numRecParams x) → Expr.WScoped r.numRecParams e →
                Expr.WScoped r.numRecParams (Expr.instSpine xs t e) := by
              intro xs; induction xs with
              | nil => intro _ _ _ he; exact he
              | cons x xs ih =>
                intro t e hxs he
                exact ih (t - 1) _ (fun z hz => hxs z (.tail _ hz))
                  (Expr.WScoped.instantiate1_gen (hxs x (.head _)) t he)
            exact go osR (r.numRecParams - 1) pin (fun x hx => (hosROk x hx).1)
              (Expr.WScoped.of_not_hasFvar (hpinWF pin hpinMem).1)
          have hPinLb : (Expr.instSpine osR (r.numRecParams - 1) pin).looseBVarsBounded 0 = true := by
            have h1 := looseBVarsBounded_instSpine osR pin (fun x hx => (hosROk x hx).2)
              (by rw [hosRLen]; exact (hpinWF pin hpinMem).2.2.2)
            rwa [hosRLen] at h1
          have hPinFlm : FvarLeavesMatch osR (Expr.instSpine osR (r.numRecParams - 1) pin) := by
            have hflm0 : FvarLeavesMatch ([] : List (Expr md)) r.cv.type := by
              intro l hl; rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hRnf] at hl; exact nomatch hl
            have hflmOs := fvarLeavesMatch_openPisAtFvars hopRP hflm0
            have hOsMatch : ∀ o ∈ osR, FvarLeavesMatch osR o := by
              intro o ho l hl
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
              obtain ⟨dom, hEq⟩ := hosRShape k (hosRLen ▸ hk)
              rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hEq
              rw [hEq] at hl
              simp only [Expr.fvarLeaves, List.mem_cons] at hl
              rcases hl with rfl | hl'
              · exact ⟨.fvar k dom, by rw [← hEq]; exact List.getElem?_eq_getElem hk, rfl⟩
              · obtain ⟨fv, hfv, hty⟩ := hflmOs.1 k (.fvar k dom) (by rw [← hEq]; exact List.getElem?_eq_getElem hk) l hl'
                simp only [List.nil_append] at hfv
                have hltK : l.1 < k := by
                  have h0 := (List.getElem?_eq_some_iff.mp hfv).1
                  simp only [List.length_take] at h0; omega
                rw [List.getElem?_take_of_lt hltK] at hfv
                exact ⟨fv, hfv, hty⟩
            have go : ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md),
                (∀ x ∈ xs, FvarLeavesMatch osR x) → FvarLeavesMatch osR e →
                FvarLeavesMatch osR (Expr.instSpine xs t e) := by
              intro xs; induction xs with
              | nil => intro _ _ _ he; exact he
              | cons x xs ih =>
                intro t e hxs he
                refine ih (t - 1) _ (fun z hz => hxs z (.tail _ hz)) fun l hl => ?_
                rcases Expr.fvarLeaves_instantiate1 e t hl with h1 | h2
                · exact he l h1
                · exact hxs x (.head _) l h2
            exact go osR (r.numRecParams - 1) pin hOsMatch (fun l hl => by
              rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar (hpinWF pin hpinMem).1] at hl; exact nomatch hl)
          have hOsLb : ∀ o ∈ osR, o.fvarTypeD.looseBVarsBounded 0 = true :=
            (openPisAtFvars_looseBVarsBounded hopRP hRlb).1
          have hfa : Rules.Frame r.numRecParams (Expr.instSpine osR (r.numRecParams - 1) pin) := by
            refine ⟨hPinWs, hPinLb, fun l hl => ?_⟩
            obtain ⟨fv, hfv, hty⟩ := hPinFlm l hl
            rw [hty]; exact hOsLb fv (List.mem_of_getElem? hfv)
          have hfb : Rules.Frame r.numRecParams d := by
            refine ⟨hdW.1.mono (by omega), hdW.2.1, fun l hl => ?_⟩
            obtain ⟨fv, hfv, hty⟩ := hdW.2.2 l hl
            have hlLt : l.1 < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp hfv).1
            rw [hty]
            exact (rb.hParamsFvs l.1 fv (rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt))
              hfv (List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hlLt))).2.2.1
          have hdaBv : Term.bvarsBelow r.numRecParams da.erase :=
            denoteMeta_bvarsBelow m hPinWs hPinLb hdaDen
          have hdABv : Term.bvarsBelow r.numRecParams (dA.liftN w.g.slots.length 0).erase :=
            denoteMeta_bvarsBelow m (hdW.1.mono (by omega)) hdW.2.1 hdADen
          -- Grade `da` at `consList preVals ρ` using `hgr` at `vs = [bvar (rP-1), ..., bvar 0]`!
          obtain ⟨abRP, bodyRP, habRPLen, htyRAEq, _, habRPDoms⟩ := openPisAtFvars_denoteMeta hopRP htyRADen
          have hTVaEq : TVa = tyRA := Option.some.inj (hTVaDen.symm.trans htyRADenInst)
          have hSpRP : SpineFit ρ (abRP.map (·.2.2)) preVals :=
            (teleFitPA_mkPisAV_inv (ab := abRP) (by omega) ((hTVaEq.trans htyRAEq) ▸ hfitPre)).1
          have hbvRP := (bvarsBelow_mkPisAV (denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hRnf)
            hRlb (htyRAEq ▸ htyRADen))).1
          let vs := (List.range r.numRecParams).map fun k => AnnotTerm.bvar (r.numRecParams - 1 - k)
          have hvsVal : vs.map (interp V (consList preVals ρ)) = preVals := by
            apply List.ext_getElem (by simp [vs, hpreLenRP])
            intro q h1 h2
            rw [List.getElem_map]; dsimp only [vs]; rw [List.getElem_map, List.getElem_range, interp_bvar]
            rw [← hpreLenRP, consList_getElem]
          have hSpRP' : SpineFit (consList preVals ρ) (abRP.map (·.2.2)) (vs.map (interp V (consList preVals ρ))) := by
            rw [hvsVal]
            refine (spineFit_congr_bvarsBelow (pre := []) (ρ₁ := ρ) (ρ₂ := consList preVals ρ) fun q F hF => ?_).mp hSpRP
            rw [List.getElem?_map] at hF
            cases hp : abRP[q]? with
            | none => simp [hp] at hF
            | some pq =>
              simp only [hp, Option.map_some, Option.some.injEq] at hF; subst hF
              simpa using hbvRP q pq hp
          obtain ⟨restVs, hfitVs⟩ := teleFitPA_of_spineFit_mkPisAV (body := bodyRP) (by simp [vs, habRPLen]) hSpRP'
          have hdaWd0 : WellDenotedV V (consList preVals ρ) da := by
            rw [hdaRevEq]
            exact hgr (consList preVals ρ) vs tyRA restVs (by simp [vs])
              (fun z hz => by
                obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
                exact ⟨WellDenoted_bvar V _ _ ▸ trivial, AnnotValid_bvar V _ _ ▸ trivial⟩)
              htyRADenInst (htyRAEq.symm ▸ hfitVs)
          have hdaWd : WellDenotedV V ρσ da :=
            (wellDenotedV_congr_noBVar da (NoBVar_of_bvarsBelow hdaBv fun _ h0 => h0) hAgreeRP).mp hdaWd0
          have hdAWd0 : WellDenotedV V (consList preVals ρ) (dA.liftN w.g.slots.length 0) := by
            have hpFit := spineFit_paramAs_of_pre pr hpreFit
            have h0 := (cd.hDsFit ρ (preVals.take spec.nP) hpFit).1 dA (List.mem_of_getElem? hdAGet)
            rw [hpreSplit, consList_append, ← hslotLen]
            exact (wellDenotedV_liftN_consList _ _ _).mpr h0
          have hdAWd : WellDenotedV V ρσ (dA.liftN w.g.slots.length 0) :=
            (wellDenotedV_congr_noBVar _ (NoBVar_of_bvarsBelow hdABv fun _ h0 => h0) hAgreeRP).mp hdAWd0
          have hctx : ∀ l ∈ (Expr.instSpine osR (r.numRecParams - 1) pin).fvarLeaves ++ d.fvarLeaves,
              ∃ ta, denoteMeta m.acval env φC r.numRecParams l.2 = some ta ∧
                WellDenotedV V ρσ ta ∧ σ l.1 ∈ˢ interp V ρσ ta := by
            intro l hl
            rcases List.mem_append.mp hl with hl1 | hl2
            · obtain ⟨fv, hfv, hty⟩ := hPinFlm l hl1
              have hlLt : l.1 < r.numRecParams := by rw [← hosRLen]; exact (List.getElem?_eq_some_iff.mp hfv).1
              have hwsFv : Expr.WScoped l.1 fv.fvarTypeD := by
                simpa using (openPisAtFvars_WScoped hopRP (Expr.WScoped.of_not_hasFvar hRnf)).1 l.1 fv hfv
              have hdenFv0 : denoteMeta m.acval env φC l.1 fv.fvarTypeD = some (abRP[l.1]'(by omega)).2.2 := by
                simpa using (habRPDoms l.1 fv (abRP[l.1]'(by omega)) hfv (List.getElem?_eq_getElem (by omega))).2
              have hweakFv := denoteMeta_weaken_add_acval (env := env) (φ := φC) m.acval_closed
                (r.numRecParams - l.1) hwsFv
              rw [show l.1 + (r.numRecParams - l.1) = r.numRecParams by omega, hdenFv0, Option.map_some] at hweakFv
              refine ⟨(abRP[l.1]'(by omega)).2.2.liftN (r.numRecParams - l.1) 0, hty ▸ hweakFv, ?_, ?_⟩
              · have htaBv : Term.bvarsBelow r.numRecParams
                    ((abRP[l.1]'(by omega)).2.2.liftN (r.numRecParams - l.1) 0).erase :=
                  denoteMeta_bvarsBelow m (hwsFv.mono (by omega)) (hOsLb fv (List.mem_of_getElem? hfv)) hweakFv
                have hTakeSp : SpineFit ρ ((abRP.take l.1).map (·.2.2)) (preVals.take l.1) := by
                  have h0 := spineFit_take (i := l.1) hSpRP (by rw [List.length_map, habRPLen]; omega)
                  rwa [← List.map_take] at h0
                have hwdPre := (wellDenotedV_mkPisAV_elim (htyRAEq ▸ (htyRAOk ρ).1)).1 l.1 _
                  (List.getElem?_eq_getElem (by omega)) (preVals.take l.1) hTakeSp
                have hwdAll : WellDenotedV V (consList preVals ρ)
                    ((abRP[l.1]'(by omega)).2.2.liftN (r.numRecParams - l.1) 0) := by
                  have hspl : preVals = preVals.take l.1 ++ preVals.drop l.1 := (List.take_append_drop _ _).symm
                  rw [hspl, consList_append,
                    ← show (preVals.drop l.1).length = r.numRecParams - l.1 by simp [hpreLenRP]]
                  exact (wellDenotedV_liftN_consList _ _ _).mpr hwdPre
                exact (wellDenotedV_congr_noBVar _ (NoBVar_of_bvarsBelow htaBv fun _ h0 => h0) hAgreeRP).mp hwdAll
              · have htaBv : Term.bvarsBelow r.numRecParams
                    ((abRP[l.1]'(by omega)).2.2.liftN (r.numRecParams - l.1) 0).erase :=
                  denoteMeta_bvarsBelow m (hwsFv.mono (by omega)) (hOsLb fv (List.mem_of_getElem? hfv)) hweakFv
                have hIntEq : interp V ρσ ((abRP[l.1]'(by omega)).2.2.liftN (r.numRecParams - l.1) 0) =
                    interp V (consList (preVals.take l.1) ρ) (abRP[l.1]'(by omega)).2.2 := by
                  rw [← interp_congr_noBVar _ (NoBVar_of_bvarsBelow htaBv fun _ h0 => h0) hAgreeRP]
                  have hspl : preVals = preVals.take l.1 ++ preVals.drop l.1 := (List.take_append_drop _ _).symm
                  conv => lhs; rw [hspl, consList_append,
                    ← show (preVals.drop l.1).length = r.numRecParams - l.1 by simp [hpreLenRP]]
                  exact interp_liftN_consList _ _ _
                rw [hIntEq]
                have hmem := spineFit_getElem hSpRP l.1 (by omega) (by rw [List.length_map, habRPLen]; exact hlLt)
                have hgetMap : (abRP.map (·.2.2))[l.1]'(by rw [List.length_map, habRPLen]; exact hlLt) =
                    (abRP[l.1]'(by omega)).2.2 := List.getElem_map ..
                rw [hgetMap] at hmem
                simp only [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : l.1 < preVals.length),
                  Option.getD_some]
                exact hmem
            · obtain ⟨fv, hfv, hty⟩ := hdW.2.2 l hl2
              have hlLt : l.1 < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp hfv).1
              have hpInfo := rb.hParamsFvs l.1 fv (rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt))
                hfv (List.getElem?_eq_getElem (rb.hParamAsLen.symm ▸ hlLt))
              have hweakFv := denoteMeta_weaken_add_acval (env := env) (φ := φC) m.acval_closed
                (r.numRecParams - l.1) hpInfo.2.1
              rw [show l.1 + (r.numRecParams - l.1) = r.numRecParams by omega, hpInfo.2.2.2.2.1, Option.map_some] at hweakFv
              have htaBv : Term.bvarsBelow r.numRecParams
                  ((rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt)).liftN (r.numRecParams - l.1) 0).erase :=
                denoteMeta_bvarsBelow m (hpInfo.2.1.mono (by omega)) hpInfo.2.2.1 hweakFv
              have hpFit := spineFit_paramAs_of_pre pr hpreFit
              have hTakeEq : preVals.take l.1 = (preVals.take spec.nP).take l.1 := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlLt)]
              have hTakeSp : SpineFit ρ (rb.paramAs.take l.1) (preVals.take l.1) := by
                rw [hTakeEq]; exact spineFit_take (i := l.1) hpFit (by rw [rb.hParamAsLen]; omega)
              refine ⟨(rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt)).liftN (r.numRecParams - l.1) 0, hty ▸ hweakFv, ?_, ?_⟩
              · have hwdPre := hpInfo.2.2.2.2.2 (consList (preVals.take l.1) ρ) (sat_reverse_of_spineFit hTakeSp)
                have hwdAll : WellDenotedV V (consList preVals ρ)
                    ((rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt)).liftN (r.numRecParams - l.1) 0) := by
                  have hspl : preVals = preVals.take l.1 ++ preVals.drop l.1 := (List.take_append_drop _ _).symm
                  rw [hspl, consList_append,
                    ← show (preVals.drop l.1).length = r.numRecParams - l.1 by simp [hpreLenRP]]
                  exact (wellDenotedV_liftN_consList _ _ _).mpr hwdPre
                exact (wellDenotedV_congr_noBVar _ (NoBVar_of_bvarsBelow htaBv fun _ h0 => h0) hAgreeRP).mp hwdAll
              · have hIntEq : interp V ρσ ((rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt)).liftN (r.numRecParams - l.1) 0) =
                    interp V (consList (preVals.take l.1) ρ) (rb.paramAs[l.1]'(rb.hParamAsLen.symm ▸ hlLt)) := by
                  rw [← interp_congr_noBVar _ (NoBVar_of_bvarsBelow htaBv fun _ h0 => h0) hAgreeRP]
                  have hspl : preVals = preVals.take l.1 ++ preVals.drop l.1 := (List.take_append_drop _ _).symm
                  conv => lhs; rw [hspl, consList_append,
                    ← show (preVals.drop l.1).length = r.numRecParams - l.1 by simp [hpreLenRP]]
                  exact interp_liftN_consList _ _ _
                rw [hIntEq]
                have hmem := spineFit_getElem hpFit l.1 (by simp; omega) (by rw [rb.hParamAsLen]; exact hlLt)
                rw [← hTakeEq, List.getElem_take] at hmem
                simp only [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : l.1 < preVals.length),
                  Option.getD_some]
                exact hmem
          have hDefEq := defeq_pointwise_of_envModelM u.mp (φ := φC) (d := r.numRecParams) (σ := σ)
            hdef hfa hfb hdaDen hdADen hdaWd hdAWd hctx
          have hL := interp_congr_noBVar da (NoBVar_of_bvarsBelow hdaBv fun _ h0 => h0) hAgreeRP
          have hR := interp_congr_noBVar (dA.liftN w.g.slots.length 0)
            (NoBVar_of_bvarsBelow hdABv fun _ h0 => h0) hAgreeRP
          exact hL.trans (hDefEq.trans hR.symm)
      rw [hdaValEq, hdAEq, hpreSplit, consList_append]
      have hlift := interp_liftN_consList (V := V) dA (preVals.drop spec.nP) (consList (preVals.take spec.nP) ρ)
      rwa [hslotLen] at hlift
  · -- **Type Arm 2 (`WrapRel env.find? gty cvRi.type`, `r.cv.type = cvRi.type`)**
    rw [← htyEq] at hWrap hLf
    have hWT : WrapT env.find? gty r.cv.type := hWrap.toWrapT hLf
    obtain ⟨preG', bodyG0, hstripG', hWTbody⟩ := WrapT.stripPis_back r.majorIdx hWT hstripR0
    rw [hstripG, Option.some.injEq, Prod.mk.injEq] at hstripG'
    obtain ⟨_, hbodyG0Eq⟩ := hstripG'
    rw [← hbodyG0Eq] at hWTbody
    cases hWTbody with
    | @forallE _ midDom _ _ _ _ _ _ hCons hWDom _ =>
      -- `domG.getAppFn = .const cd.ci.ind cd.ci.lvls` is an `.indInfo`, so `consumeWrapper = none`!
      have hmidEq : midDom = domG := by
        cases hCons with
        | refl => rfl
        | @step _ a _ hcw _ =>
          obtain ⟨wKey, wUs, _, hdomEq, hwar⟩ := consumeWrapper_inv hcw
          have hfnEq : domG.getAppFn = .const wKey wUs := by
            rw [hdomEq, Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
          rw [hfnG] at hfnEq
          injection hfnEq with hwEq _
          subst hwEq
          unfold wrapperArity at hwar
          rw [cd.hFind] at hwar
          exact nomatch hwar
      rw [hmidEq] at hWDom
      rw [show domG = Expr.mkAppN (.const cd.ci.ind cd.ci.lvls) domG.getAppArgs by
          rw [← hfnG]; exact (Ix.Kernel.Expr.mkAppN_getApp domG).symm,
        show domR = Expr.mkAppN (.const DR lvls) domR.getAppArgs by
          rw [← hfnR]; exact (Ix.Kernel.Expr.mkAppN_getApp domR).symm] at hWDom
      obtain ⟨hFnW, hArgsLenW, hArgsW⟩ := wrapT_mkAppN_inv
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) hWDom
      cases hFnW with
      | const huvs =>
        have hLvlsLen : lvls.length = cd.ci.lvls.length := by
          have go : ∀ {as bs : List Level},
              Forall₂ (fun u v => ∀ φ : LevelParam → Nat, u.eval φ = v.eval φ) as bs → bs.length = as.length := by
            intro as bs hF; induction hF with | nil => rfl | cons _ _ ih => simp [ih]
          exact go huvs
        have hLvlsEv : ∀ χ : LevelParam → Nat, lvls.map (Level.eval χ) = cd.ci.lvls.map (Level.eval χ) := by
          intro χ
          have go : ∀ {as bs : List Level},
              Forall₂ (fun u v => ∀ φ : LevelParam → Nat, u.eval φ = v.eval φ) as bs →
              bs.map (Level.eval χ) = as.map (Level.eval χ) := by
            intro as bs hF; induction hF with
            | nil => rfl
            | cons h1 _ ih => simp [h1 χ, ih]
          exact go huvs
        have hPinsLen : pins.length = cd.ci.nPc := by
          rw [hargsR, hdiffEq, List.length_append, List.length_map, List.length_map,
            List.length_range, hargsGLen] at hArgsLenW
          omega
        refine ⟨hLvlsLen, hLvlsEv, hPinsLen, fun i hi => ?_⟩
        have hpinMem : pins.getD i default ∈ pins := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem (by omega)
        obtain ⟨da, vpa, hdaDen, hvpaDen, _⟩ := hpinOpenOfDen _ hpinMem
        obtain ⟨hvpaInst, hgr⟩ := hPinGrade _ hpinMem vpa hvpaDen
        refine ⟨vpa, hvpaInst, hgr, fun ρ xsPre TVa restR hxsLen _ _ hpreFit => ?_⟩
        have hWArg : WrapT env.find? (domG.getAppArgs.getD i default)
            ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0) := by
          have h1 : domG.getAppArgs[i]? = some (domG.getAppArgs.getD i default) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have h2 : domR.getAppArgs[i]? = some ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0) := by
            rw [hargsR, hdiffEq, List.getElem?_append_left (by simp [hPinsLen]; exact hi),
              List.getElem?_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]
          exact hArgsW i _ _ h1 h2
        have hWOpen : WrapT env.find?
            (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1)
              (domG.getAppArgs.getD i default))
            (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1)
              ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0)) :=
          wrapT_instSpine _ _ (r.majorIdx - 1) rfl (fun k x y hx hy => by
            have hk : k < r.majorIdx := by
              have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
            rw [Ix.Kernel.Verify.openFvars_getElem? hk, Option.some.injEq] at hx hy
            subst hx; subst hy; exact WrapT.fvar (0 + k) _ _) hWArg
        obtain ⟨pinA', hpinA'Den, hAW⟩ := wrapT_read (fun _ _ hf => hf) u.mp.defn_reads _ _ _
          (Nat.lt_succ_self _) hWOpen r.majorIdx _ (hdomGArgDen i hi)
        -- Identify `pinA' = da.liftN cd.ci.nIdx 0`
        have hsplitF : Ix.Kernel.Verify.openFvars (md := md) 0 r.majorIdx =
            Ix.Kernel.Verify.openFvars 0 r.numRecParams ++
              Ix.Kernel.Verify.openFvars r.numRecParams cd.ci.nIdx := by
          have go : ∀ (d a b : Nat),
              Ix.Kernel.Verify.openFvars (md := md) d (a + b) =
                Ix.Kernel.Verify.openFvars d a ++ Ix.Kernel.Verify.openFvars (d + a) b := by
            intro d a; induction a generalizing d with
            | zero => intro _; simp [Ix.Kernel.Verify.openFvars]
            | succ a ih =>
              intro b
              rw [show a + 1 + b = (a + b) + 1 by omega, Ix.Kernel.Verify.openFvars_succ,
                Ix.Kernel.Verify.openFvars_succ, List.cons_append, ih (d + 1) b,
                show d + 1 + a = d + (a + 1) by omega]
          rw [← hmI_eq]; simpa using go 0 r.numRecParams cd.ci.nIdx
        have hliftPin : Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.majorIdx) (r.majorIdx - 1)
            ((pins.getD i default).liftLooseBVars cd.ci.nIdx 0) =
            Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.numRecParams) (r.numRecParams - 1)
              (pins.getD i default) := by
          rw [hsplitF, ← hmI_eq]
          have := instSpine_append_liftLooseBVars
            (xs := Ix.Kernel.Verify.openFvars (md := md) 0 r.numRecParams)
            (ys := Ix.Kernel.Verify.openFvars (md := md) r.numRecParams cd.ci.nIdx)
            (p := pins.getD i default)
            (Ix.Kernel.Verify.openFvars_bounded 0 r.numRecParams)
            (by rw [Ix.Kernel.Verify.openFvars_length]; exact (hpinWF _ hpinMem).2.2.2)
          simpa only [Ix.Kernel.Verify.openFvars_length] using this
        rw [hliftPin] at hpinA'Den
        have hpwOs : ExprEqPW (Expr.instSpine osR (r.numRecParams - 1) (pins.getD i default))
            (Expr.instSpine (Ix.Kernel.Verify.openFvars 0 r.numRecParams) (r.numRecParams - 1)
              (pins.getD i default)) := by
          have go : ∀ (xs ys : List (Expr md)) (t : Nat) (e : Expr md),
              xs.length = ys.length → (∀ (k : Nat) (a b : Expr md), xs[k]? = some a → ys[k]? = some b → ExprEqPW a b) →
              ExprEqPW (Expr.instSpine xs t e) (Expr.instSpine ys t e) := by
            intro xs; induction xs with
            | nil => intro ys _ e hl _; cases ys with | nil => exact ExprEqPW.refl e | cons _ _ => simp at hl
            | cons x xs ih =>
              intro ys t e hl hxy; cases ys with
              | nil => simp at hl
              | cons y ys =>
                exact ExprEqPW.trans
                  (exprEqPW_instSpine xs (t - 1) (ExprEqPW.instantiate1 (ExprEqPW.refl e) (hxy 0 x y rfl rfl) t))
                  (ih ys (t - 1) _ (by simpa using hl) (fun k a b ha hb => hxy (k + 1) a b ha hb))
          exact go osR (Ix.Kernel.Verify.openFvars 0 r.numRecParams) (r.numRecParams - 1) _
            (by simp [hosRLen]) (fun k a b ha hb => by
              obtain ⟨d, rfl⟩ := openPisAtFvars_getElem? hopRP ha
              have hk : k < r.numRecParams := by rw [← hosRLen]; exact (List.getElem?_eq_some_iff.mp ha).1
              rw [Ix.Kernel.Verify.openFvars_getElem? hk, Option.some.injEq] at hb; subst hb; rfl)
        have hpinOpenWs : Expr.WScoped r.numRecParams (Expr.instSpine osR (r.numRecParams - 1) (pins.getD i default)) := by
          have go : ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md),
              (∀ x ∈ xs, Expr.WScoped r.numRecParams x) → Expr.WScoped r.numRecParams e →
              Expr.WScoped r.numRecParams (Expr.instSpine xs t e) := by
            intro xs; induction xs with
            | nil => intro _ _ _ he; exact he
            | cons x xs ih =>
              intro t e hxs he
              exact ih (t - 1) _ (fun z hz => hxs z (.tail _ hz))
                (Expr.WScoped.instantiate1_gen (hxs x (.head _)) t he)
          exact go osR (r.numRecParams - 1) _ (fun x hx => (hosROk x hx).1)
            (Expr.WScoped.of_not_hasFvar (hpinWF _ hpinMem).1)
        have hweak := denoteMeta_weaken_add_acval (env := env) (φ := φC) m.acval_closed cd.ci.nIdx hpinOpenWs
        rw [hmI_eq, hdaDen, Option.map_some] at hweak
        have hpinA'Eq : pinA' = da.liftN cd.ci.nIdx 0 :=
          Option.some.inj (hpinA'Den.symm.trans ((denoteMeta_of_exprEqPW hpwOs).symm.trans hweak))
        subst hpinA'Eq
        -- Apply `AW.sem` at `τ = consList (List.replicate cd.ci.nIdx pt) (consList preVals ρ)`!
        rw [interp_instRevChain_eq_instSpine m (hpinWF _ hpinMem).1 (hpinWF _ hpinMem).2.2.2
          hosRLen hosRShape hosROk hvpaDen hdaDen hxsLen]
        let preVals := xsPre.map (interp V ρ)
        have hpreLen : preVals.length = spec.nP + w.g.slots.length := by
          simp [preVals, hxsLen, hrpEq, pr.hPreLenEq]
        have hpreSplit : preVals = preVals.take spec.nP ++ preVals.drop spec.nP :=
          (List.take_append_drop _ _).symm
        have hslotLen : (preVals.drop spec.nP).length = w.g.slots.length := by simp [hpreLen]
        let dummy : List V := List.replicate cd.ci.nIdx pt
        have hdummyLen : dummy.length = cd.ci.nIdx := by simp [dummy]
        let τ := consList dummy (consList preVals ρ)
        have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
        have hdsWd0 : WellDenotedV V (consList (preVals.take spec.nP) ρ) (cd.dsAs.getD i default) := by
          have hpFit := spineFit_paramAs_of_pre pr hpreFit
          have hmemDs : cd.dsAs.getD i default ∈ cd.dsAs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact List.getElem_mem (by omega)
          exact (cd.hDsFit ρ (preVals.take spec.nP) hpFit).1 _ hmemDs
        have hτEq : τ = consList (preVals.drop spec.nP ++ dummy) (consList (preVals.take spec.nP) ρ) := by
          dsimp only [τ]; rw [consList_append, ← consList_append (preVals.take spec.nP), ← hpreSplit]
        have hdsWdτ : WellDenotedV V τ ((cd.dsAs.getD i default).liftN (w.g.slots.length + cd.ci.nIdx) 0) := by
          rw [hτEq, ← show (preVals.drop spec.nP ++ dummy).length = w.g.slots.length + cd.ci.nIdx by
            simp [hslotLen, hdummyLen]]
          exact (wellDenotedV_liftN_consList _ _ _).mpr hdsWd0
        have hAWEq := (hAW.sem τ hdsWdτ).2
        have hL := interp_liftN_consList (V := V) da dummy (consList preVals ρ)
        rw [hdummyLen] at hL
        have hR := interp_liftN_consList (V := V) (cd.dsAs.getD i default) (preVals.drop spec.nP ++ dummy)
          (consList (preVals.take spec.nP) ρ)
        rw [List.length_append, hslotLen, hdummyLen, ← hτEq] at hR
        exact hL.symm.trans (hAWEq.symm.trans hR)


end MainSoundness

end Ix.Kernel.Model.Uniform
