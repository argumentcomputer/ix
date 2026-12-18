module

import IxCK.Kernel.Model.Inductives.NestPosOut
public import IxCK.Kernel.Verify.Inductives.PosDeriv
public import IxCK.Kernel.Semantics.Inductives.FieldsEqOn
public import IxCK.Kernel.Model.Rules.Inputs
public import IxCK.Kernel.Model.CtxOkP
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Model.Rules.InferSoundKit
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitRename
import IxCK.Kernel.Semantics.Frame
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.InferLeaves
public import IxCK.Kernel.Model.JudgeRules

public section

/-!
# The positivity walk's normal form READS like its input

The install stores a constructor type AS DECLARED; the positivity walk
(`nestPos`, `Kernel/Inductives/Positivity.lean`) reduces each field with
the kernel's `whnf` and returns the field's NORMAL FORM.  The model reads
the fields with holes off that normal form (where the flat shape, the
applied holes and U4 are syntactic facts the walk checked), and ties it
to the declared type SEMANTICALLY: `whnf`'s denotation lemma (`red_sound`,
`RedSem`) at every step, so the normal form reads, at every frame
satisfying the walk's context, as the declared term does.

* `FieldsEqOn V Δ As Bs`: two field lists read alike along every prefix
  satisfying `Δ` extended by the earlier fields;
* `posD_red`, by induction on the positivity DERIVATION (never
  on the run): one field — the output is framed, its leaves the
  input's, and it reads graded and equal to the input at every
  satisfying frame; the telescope — the input reads as a Π-tower over
  `abD`, the closed normal form as a Π-tower over `abN` with the same
  binder bits and the same body, and `FieldsEqOn Δ abD abN`;
* `memberCtorD_red`: a member constructor's normal form.

Everything else about the two towers follows from `FieldsEqOn`: fitting
spines agree (`FieldsEqOn.spineFit_iff`), and so does field-wise
positivity (`FieldsEqOn.teleMonoOn`).
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Model.Rules
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Key Level LevelParam NestCtx NestCtorNf NestHole BinderMeta closeTelescope PosD
  PosJ NestFieldKind PosTree MemberCtorD)
open Ix.Kernel.Rules (Red)

universe w

variable {V : Type w} [SetTheory V]

/-- A Π-type is graded when its domain is, its codomain is under it, and
its bit is honest. -/
theorem graded_pi_intro {Δ : List AnnotTerm} {u v : Nat} {A B : AnnotTerm}
    (hA : Graded V Δ A) (hB : Graded V (A :: Δ) B)
    (hbit : v = 0 → ∀ ρ : Nat → V, Sat V Δ ρ → ∀ x, x ∈ˢ interp V ρ A →
      interp V (cons x ρ) B ∈ˢ (univZero : V)) :
    Graded V Δ (.pi u v A B) := by
  intro ρ hρ
  refine ⟨?_, ?_⟩
  · rw [WellDenoted_pi]
    exact ⟨(hA ρ hρ).1, fun x hx => (hB _ (Sat_cons V hρ hx)).1⟩
  · rw [AnnotValid_pi]
    exact ⟨(hA ρ hρ).2, fun x hx => (hB _ (Sat_cons V hρ hx)).2,
      fun hv x hx => hbit hv ρ hρ x hx⟩

/-- A grading under a binder moves to a binder reading alike. -/
theorem graded_cons_congr {Δ : List AnnotTerm} {A B e : AnnotTerm}
    (h : ∀ ρ : Nat → V, Sat V Δ ρ → interp V ρ A = interp V ρ B)
    (hg : Graded V (A :: Δ) e) : Graded V (B :: Δ) e :=
  fun ρ hρ => hg ρ (sat_cons_congr (fun σ hσ => (h σ hσ).symm) hρ)

/-! ## A reading names only stored constants -/

/-- Instantiating a bound variable only adds constants. -/
private theorem constsBound_of_instantiate1 {env₀ : Env md} {v : Expr md} :
    ∀ (e : Expr md) (k : Nat), ConstsBound env₀ (e.instantiate1 v k) → ConstsBound env₀ e := by
  intro e
  induction e with
  | bvar i => intro _ _; simp
  | fvar i ty _ => intro k h; simpa [Expr.instantiate1] using h
  | sort u => intro _ _; simp
  | lit l => intro _ _; simp
  | const n us => intro k h; simpa [Expr.instantiate1] using h
  | app f a ihf iha =>
    intro k h; simp only [Expr.instantiate1, constsBound_app] at h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam ty b m iht ihb =>
    intro k h; simp only [Expr.instantiate1, constsBound_lam] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE ty b m iht ihb =>
    intro k h; simp only [Expr.instantiate1, constsBound_forallE] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE ty v' b _ iht ihv ihb =>
    intro k h; simp only [Expr.instantiate1, constsBound_letE] at h ⊢
    exact ⟨iht k h.1, ihv k h.2.1, ihb (k + 1) h.2.2⟩
  | proj s i x ih =>
    intro k h; simp only [Expr.instantiate1, constsBound_proj] at h ⊢
    exact ih k h


omit [SetTheory V] in
/-- **A term that reads names only stored constants**, once its free
variables' annotations do (`denoteMeta` looks every constant up). -/
theorem constsBound_of_read {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : Env md}
    {φ : LevelParam → Nat} :
    ∀ (d : Nat) (e : Expr md) {ea : AnnotTerm}, denoteMeta acval env φ d e = some ea →
      (∀ l ∈ e.fvarLeaves, ConstsBound env l.2) → ConstsBound env e := by
  intro d e
  induction d, e using denoteMeta.induct (env := env) with
  | case1 d u => intro _ _ _; simp
  | case2 d idx ty => intro _ _ hl; simpa using hl (idx, ty) (by simp [Expr.fvarLeaves])
  | case3 d n us ci hf hlen => intro _ _ _; simp [hf]
  | case4 d n us ci hf hlen =>
    intro _ h _
    rw [denoteMeta, hf] at h
    dsimp only at h
    rw [if_neg hlen] at h
    exact nomatch h
  | case5 d n us hf => intro _ h _; rw [denoteMeta, hf] at h; exact nomatch h
  | case6 d ty body m ihty ihbody =>
    intro _ h hl
    obtain ⟨ta, ba, hta, hba, -⟩ := denoteMeta_forallE_inv h
    have hty := ihty hta fun l h' => hl l (by simp [Expr.fvarLeaves, h'])
    refine constsBound_forallE.mpr ⟨hty, constsBound_of_instantiate1 _ 0 (ihbody hba fun l h' => ?_)⟩
    rcases Expr.fvarLeaves_instantiate1 body 0 h' with h3 | h3
    · exact hl l (by simp [Expr.fvarLeaves, h3])
    · simp only [Expr.fvarLeaves, List.mem_cons] at h3
      rcases h3 with rfl | h3
      · exact hty
      · exact hl l (by simp [Expr.fvarLeaves, h3])
  | case7 d ty body m ihty ihbody =>
    intro _ h hl
    obtain ⟨ta, ba, hta, hba, -⟩ := denoteMeta_lam_inv h
    have hty := ihty hta fun l h' => hl l (by simp [Expr.fvarLeaves, h'])
    refine constsBound_lam.mpr ⟨hty, constsBound_of_instantiate1 _ 0 (ihbody hba fun l h' => ?_)⟩
    rcases Expr.fvarLeaves_instantiate1 body 0 h' with h3 | h3
    · exact hl l (by simp [Expr.fvarLeaves, h3])
    · simp only [Expr.fvarLeaves, List.mem_cons] at h3
      rcases h3 with rfl | h3
      · exact hty
      · exact hl l (by simp [Expr.fvarLeaves, h3])
  | case8 d f a ihf iha =>
    intro _ h hl
    obtain ⟨fa, aa, hfa, haa, -⟩ := denoteMeta_app_inv h
    exact constsBound_app.mpr ⟨ihf hfa fun l h' => hl l (by simp [Expr.fvarLeaves, h']),
      iha haa fun l h' => hl l (by simp [Expr.fvarLeaves, h'])⟩
  | case9 d ty val body => intro _ h _; rw [denoteMeta] at h; exact nomatch h
  | case10 d sn j e ihe =>
    intro _ h hl
    obtain ⟨ea', hea', -⟩ := denoteMeta_proj_inv h
    exact constsBound_proj.mpr (ihe hea' fun l h' => hl l (by simpa [Expr.fvarLeaves] using h'))
  | case15 d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    intro _ _ _
    cases e with
    | bvar => simp
    | sort => exact (h1 _ rfl).elim
    | fvar => exact (h2 _ _ rfl).elim
    | const => exact (h3 _ _ rfl).elim
    | forallE => exact (h4 _ _ _ rfl).elim
    | lam => exact (h5 _ _ _ rfl).elim
    | app => exact (h6 _ _ rfl).elim
    | letE => exact (h7 _ _ _ _ rfl).elim
    | proj => exact (h8 _ _ _ rfl).elim
    | lit l => exact constsBound_lit
  | _ => intro _ _ _; exact constsBound_lit

/-! ## The derivation's outputs read like its inputs -/

variable {env : (Env md)} {m : EnvModel V env} {φ : LevelParam → Nat}

section Motive

variable (m φ)

/-- **What a derivation proves of its outputs** (see the module
docstring): a field's output framed, with the input's leaves, reading
graded and equal to the input at every satisfying frame; a telescope's
closed normal form a Π-tower reading like the input's field by field. -/
@[expose] def RedJ : (PosJ md) → Prop
  | .field _ dep _ e _ nd =>
    Frame dep e → ∀ {Δa : List AnnotTerm} {ea : AnnotTerm},
      CtxOkP m φ dep Δa e → denoteMeta m.acval env φ dep e = some ea → Graded V Δa ea →
      Frame dep nd ∧ LeavesSub nd e ∧ ∃ nda, denoteMeta m.acval env φ dep nd = some nda ∧
        Graded V Δa nda ∧ ∀ ρ : Nat → V, Sat V Δa ρ → interp V ρ ea = interp V ρ nda
  | .tele _ base n j cur _ nds res =>
    Frame (base + j) cur → ∀ {Δa : List AnnotTerm} {ca : AnnotTerm},
      CtxOkP m φ (base + j) Δa cur → denoteMeta m.acval env φ (base + j) cur = some ca →
      Graded V Δa ca →
      ∃ (abD abN : List (Nat × Nat × AnnotTerm)) (B : AnnotTerm),
        ca = mkPisAV abD B ∧
        denoteMeta m.acval env φ (base + j) (closeTelescope nds (base + j) res)
          = some (mkPisAV abN B) ∧
        abD.length = n ∧ abN.length = n ∧
        abD.map (fun x => (x.1, x.2.1)) = abN.map (fun x => (x.1, x.2.1)) ∧
        FieldsEqOn V Δa (abD.map (·.2.2)) (abN.map (·.2.2)) ∧
        Graded V Δa (mkPisAV abN B) ∧
        Frame (base + j) (closeTelescope nds (base + j) res) ∧
        LeavesSub (closeTelescope nds (base + j) res) cur
  | _ => True

end Motive

/-- **The whnf step reads like its input** (`red_sound`). -/
theorem red_whnf (hin : ∀ ψ, RulesInputs V m ψ) {dep : Nat} {e w : (Expr md)}
    (hw : (rulesJ (md := md)).whnf env dep e w) (hfr : Frame dep e)
    {Δa : List AnnotTerm} {ea : AnnotTerm} (hC : CtxOkP m φ dep Δa e)
    (hea : denoteMeta m.acval env φ dep e = some ea) (hgr : Graded V Δa ea) :
    Frame dep w ∧ LeavesSub w e ∧ ∃ nda, denoteMeta m.acval env φ dep w = some nda ∧
      Graded V Δa nda ∧ ∀ ρ : Nat → V, Sat V Δa ρ → interp V ρ ea = interp V ρ nda := by
  obtain ⟨hfrw, hsub, wa, hwa, hgw, heq⟩ := red_sound (φ := φ) hin (show Red env dep e w from hw) hfr
    hC.toCtxOk hea hgr
  exact ⟨hfrw, hsub, wa, hwa, hgw, heq⟩

/-- **The derivation's outputs read like its inputs** (see the module
docstring), by induction on the derivation. -/
theorem posD_red (hin : ∀ ψ, RulesInputs V m ψ) {ctx : (NestCtx md)} {R : NestCtorNf md → Prop} :
    ∀ {J : (PosJ md)} {ts : List (PosTree md)}, PosD (rulesJ (md := md)) env ctx R J ts → RedJ m φ J := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro hfr Δa ea hC hea hgr
    split
    · exact red_whnf hin hw hfr hC hea hgr
    · exact ⟨hfr, fun _ h => h, ea, hea, hgr, fun _ _ => rfl⟩
  | @pi prog dep kb e a b mb k nb ts hw hocc ha hb ihb =>
    intro hfr Δa ea hC hea hgr
    obtain ⟨hfrw, hsub, wa, hwa, hgw, heq⟩ := red_whnf hin hw hfr hC hea hgr
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv hwa
    obtain ⟨hws, hb, hLb⟩ := hfrw
    simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hLa : Expr.LeavesBounded a := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hLbd : Expr.LeavesBounded b := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    obtain ⟨hgA, hgB⟩ := WellDenotedV.hoist_pi (V := V) hgw
    have hCw : CtxOkP m φ dep Δa (.forallE a b mb) := hC.of_subset hsub
    have hCop := CtxOkP.openS hCw.forallE_ty hCw.forallE_body hta hgA
    obtain ⟨hfrn, hsubn, nba, hnba, hgn, heqn⟩ :=
      ihb (frame_open2 hws.1 hb.1 hws.2 hb.2 hLa hLbd) hCop hba hgB
    obtain ⟨hwsn, hbn, hLn⟩ := hfrn
    have hbnd : nb.looseBVarsBounded 0 = true := hbn
    refine ⟨⟨?_, ?_, ?_⟩, ?_, .pi 0 (pwBit φ mb.pw) ta nba, ?_, ?_, ?_⟩
    · simp only [Expr.WScoped]
      exact ⟨hws.1, WScoped.abstract1 0 hwsn⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hb.1, looseBVarsBounded_abstract1 nb 0 hbnd⟩
    · intro l hl
      simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hLa l hl
      · exact hLn l (Expr.fvarLeaves_abstract1_lt nb 0 hwsn l hl).1
    · -- the leaves: the domain's, and the body's below the binder
      intro l hl
      simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hsub l (by simp [Expr.fvarLeaves, hl])
      · obtain ⟨hl₁, hl₂⟩ := Expr.fvarLeaves_abstract1_lt nb 0 hwsn l hl
        rcases Expr.fvarLeaves_instantiate1 b 0 (hsubn l hl₁) with h3 | h3
        · exact hsub l (by simp [Expr.fvarLeaves, h3])
        · simp only [Expr.fvarLeaves, List.mem_cons] at h3
          rcases h3 with rfl | h3
          · exact absurd hl₂ (by simp)
          · exact hsub l (by simp [Expr.fvarLeaves, h3])
    · rw [denoteMeta_forallE, hta]
      simp only [bind, Option.bind]
      rw [denoteMeta_erasedEq (erasedEq_abstract1_instantiate1 nb 0 hbnd), hnba]
    · refine graded_pi_intro hgA hgn fun hv0 ρ hρ x hx => ?_
      rw [← heqn _ (Sat_cons V hρ hx)]
      have hgw' := hgw ρ hρ
      have hval := ((AnnotValid_pi V ρ 0 (pwBit φ mb.pw) ta ba) ▸ hgw'.2).2.2 hv0 x hx
      exact hval
    · intro ρ hρ
      rw [heq ρ hρ]
      simp only [interp_pi]
      exact piR_congr fun x hx => heqn _ (Sat_cons V hρ hx)
  | hole hw => intro hfr _ _ hC hea hgr; exact red_whnf hin hw hfr hC hea hgr
  | frameHole hw => intro hfr _ _ hC hea hgr; exact red_whnf hin hw hfr hC hea hgr
  | contNew hw => intro hfr _ _ hC hea hgr; exact red_whnf hin hw hfr hC hea hgr
  | contHit hw => intro hfr _ _ hC hea hgr; exact red_whnf hin hw hfr hC hea hgr
  | teleNil =>
    intro hfr Δa ca hC hca hgr
    exact ⟨[], [], ca, rfl, by simpa [closeTelescope, mkPisAV] using hca, rfl, rfl, rfl, trivial,
      by simpa [mkPisAV] using hgr, by simpa [closeTelescope] using hfr,
      fun l hl => by simpa [closeTelescope] using hl⟩
  | @teleCons prog base n j a b bm k nd ks nds res ts ts' _ _ iha ihb =>
    intro hfr Δa ca hC hca hgr
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv hca
    obtain ⟨hws, hb, hLb⟩ := hfr
    simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hLa : Expr.LeavesBounded a := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hLbd : Expr.LeavesBounded b := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    obtain ⟨hgA, hgB⟩ := WellDenotedV.hoist_pi (V := V) hgr
    -- the field
    obtain ⟨hfrn, hsubn, nda, hnda, hgn, heqn⟩ := iha ⟨hws.1, hb.1, hLa⟩ hC.forallE_ty hta hgA
    -- the rest, one binder down
    have hCop := CtxOkP.openS hC.forallE_ty hC.forallE_body hta hgA
    have hfr' := frame_open2 hws.1 hb.1 hws.2 hb.2 hLa hLbd
    rw [show base + j + 1 = base + (j + 1) by omega] at hCop hfr' hba
    obtain ⟨abD, abN, B, hbaE, hrd, hlD, hlN, hbits, hEq, hgN, hfrc, hsubc⟩ :=
      ihb hfr' hCop hba hgB
    subst hbaE
    rw [show base + (j + 1) = base + j + 1 by omega] at hrd hfrc hsubc
    obtain ⟨hwsc, hbc, hLc⟩ := hfrc
    have hbnd : (closeTelescope nds (base + j + 1) res).looseBVarsBounded 0 = true := hbc
    obtain ⟨hwsn, hbn, hLn⟩ := hfrn
    refine ⟨(0, pwBit φ bm.pw, ta) :: abD, (0, pwBit φ bm.pw, nda) :: abN, B, rfl, ?_,
      by simp [hlD], by simp [hlN], by simp [hbits], ⟨heqn, hEq⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- the reading
      simp only [closeTelescope]
      rw [denoteMeta_forallE, hnda]
      simp only [bind, Option.bind]
      rw [denoteMeta_erasedEq (erasedEq_abstract1_instantiate1 _ 0 hbnd), hrd]
      rfl
    · -- the grading
      refine graded_pi_intro hgn (graded_cons_congr heqn hgN) fun hv0 ρ hρ x hx => ?_
      have hx' : x ∈ˢ interp V ρ ta := (heqn ρ hρ).symm ▸ hx
      rw [← interp_mkPisAV_congr abD abN B hbits hEq _ (Sat_cons V hρ hx')]
      have hval := ((AnnotValid_pi V ρ 0 (pwBit φ bm.pw) ta (mkPisAV abD B)) ▸
        (hgr ρ hρ).2).2.2 hv0 x hx'
      exact hval
    · simp only [closeTelescope, Expr.WScoped]
      exact ⟨hwsn, WScoped.abstract1 0 hwsc⟩
    · simp only [closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hbn, looseBVarsBounded_abstract1 _ 0 hbnd⟩
    · intro l hl
      simp only [closeTelescope, Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hLn l hl
      · exact hLc l (Expr.fvarLeaves_abstract1_lt _ 0 hwsc l hl).1
    · intro l hl
      simp only [closeTelescope, Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact (by simp [Expr.fvarLeaves, hsubn l hl] : l ∈ (Expr.forallE a b bm).fvarLeaves)
      · obtain ⟨hl₁, hl₂⟩ := Expr.fvarLeaves_abstract1_lt _ 0 hwsc l hl
        rcases Expr.fvarLeaves_instantiate1 b 0 (hsubc l hl₁) with h3 | h3
        · simp [Expr.fvarLeaves, h3]
        · simp only [Expr.fvarLeaves, List.mem_cons] at h3
          rcases h3 with rfl | h3
          · exact absurd hl₂ (by simp)
          · simp [Expr.fvarLeaves, h3]
  | _ => trivial

/-! ## One constructor -/

/-- **A member constructor's normal form reads like it** (its
derivation's telescope, at the block's depth; the normal form is the
closing of the outputs). -/
theorem memberCtorD_red (hin : ∀ ψ, RulesInputs V m ψ) {ctx : (NestCtx md)} {R : NestCtorNf md → Prop}
    {nF : Nat} {crest : (Expr md)} {ks : List NestFieldKind} {tyN : (Expr md)} {ts : List (PosTree md)}
    (hd : MemberCtorD (rulesJ (md := md)) env ctx R nF crest ks tyN ts)
    (hfr : Frame (ctx.hiAt 0) crest) {Δa : List AnnotTerm} {ca : AnnotTerm}
    (hC : CtxOkP m φ (ctx.hiAt 0) Δa crest)
    (hca : denoteMeta m.acval env φ (ctx.hiAt 0) crest = some ca) (hgr : Graded V Δa ca) :
    ∃ (abD abN : List (Nat × Nat × AnnotTerm)) (B : AnnotTerm),
      ca = mkPisAV abD B ∧ denoteMeta m.acval env φ (ctx.hiAt 0) tyN = some (mkPisAV abN B) ∧
      abD.length = nF ∧ abN.length = nF ∧
      abD.map (fun x => (x.1, x.2.1)) = abN.map (fun x => (x.1, x.2.1)) ∧
      FieldsEqOn V Δa (abD.map (·.2.2)) (abN.map (·.2.2)) ∧
      Graded V Δa (mkPisAV abN B) ∧ Frame (ctx.hiAt 0) tyN ∧ LeavesSub tyN crest := by
  obtain ⟨nds, cur, htele, htyN, -⟩ := hd
  subst htyN
  have := posD_red hin htele (by simpa using hfr) (by simpa using hC) (by simpa using hca) hgr
  simpa using this

end Ix.Kernel.Model
