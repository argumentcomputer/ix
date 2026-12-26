module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecClassGen
public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecKit
public import IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep
public import IxCK.Kernel.Model.Inductives.Uniform.NestRecCls
public import IxCK.Kernel.Model.Inductives.WrapModel
public import IxCK.Kernel.Model.Open.Denotes
import IxCK.Kernel.Model.Open.Sound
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

section SyntaxAndDenoteTail
variable {md : Mode}

/-- `denoteMeta` is preserved when consing fresh bare recursors onto `env` for any
expression whose constants already resolve in `env`. -/
theorem denoteMeta_consInfos_recs_some {ac : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} (recs : List (UniformRecSpec md))
    (leaves : UniformRecSpec md → (LevelParam → Nat) → AnnotTerm)
    (hfr : ∀ r ∈ recs, env.find? r.cv.name = none)
    (hnd : (recs.map (·.cv.name)).Nodup)
    {φ : LevelParam → Nat} {d : Nat} {e : Expr md} {ea : AnnotTerm}
    (hres : e.constsResolve env = true)
    (hden : denoteMeta ac env φ d e = some ea) :
    denoteMeta (acvalWithList ac (recs.map fun r => (r.cv.name, leaves r)))
      (consInfos env (recs.map fun r => UniformBlockSpec.recInfo { r with rules := [] })) φ d e =
    some ea := by
  induction recs generalizing env ac with
  | nil => exact hden
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? r.cv.name = none := hfr r (.head _)
    have hcb : ConstsBound env e := constsBound_of_constsResolve e hres
    have hcc : ConsCrossAt (UniformBlockSpec.recInfo { r with rules := [] }) e :=
      fun tbl ht _ => nomatch ht
    have hden1 : denoteMeta (acvalWith ac r.cv.name (leaves r))
        ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env.consts⟩ φ d e = some ea :=
      denoteMeta_cons_mono hfr0 hcc φ d hcb hden
    have hres' : e.constsResolve ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env.consts⟩ = true :=
      Ix.Kernel.Expr.constsResolve_mono hres
    simp only [List.map_cons, acvalWithList, consInfos]
    exact ih (ac := acvalWith ac r.cv.name (leaves r))
      (env := ⟨UniformBlockSpec.recInfo { r with rules := [] } :: env.consts⟩)
      (fun r' hr' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          change r.cv.name = r'.cv.name at heq
          exact absurd (heq ▸ List.mem_map_of_mem hr') hnd.1
        · exact hfr r' (.tail _ hr'))
      hnd.2 hres' hden1

end SyntaxAndDenoteTail

/-! ## Section 5.0: Pointwise `Open.defeq_sound` bridge, `closeTelescope` scoping & `PosFieldD` monotonicity -/

section OpenDefEqBridge

variable {V : Type w} [SetTheory V] {md : Mode}

/-- `Denotes` on `closeN d e k` at `ρ' := fun i => if i < k then ρ i else σ (d - 1 - (i - k))`
is equivalent to open `DenotesO` on `e` at `(σ, ρ)`. -/
theorem DenotesO_iff_denotes_closeN {cval : Key md → (LevelParam → Nat) → V} {env : Env md}
    {φ : LevelParam → Nat} {σ : Nat → V} {d : Nat} :
    ∀ {e : Expr md} {k : Nat} {ρ : Ix.Kernel.BVarIdx → V} {v : V},
      e.fvarsBelow d → e.looseBVarsBounded k = true →
      (Ix.Kernel.Denotes cval env φ (fun i => if i < k then ρ i else σ (d - 1 - (i - k)))
        (Ix.Kernel.Expr.closeN d e k) v ↔
       Ix.Kernel.DenotesO cval env φ σ ρ e v) := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ v _ hlb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Ix.Kernel.Expr.closeN]
    constructor
    · intro h; cases h; simp only [hlb, ↓reduceIte]; exact .bvar
    · intro h; cases h
      have h1 : (if i < k then ρ i else σ (d - 1 - (i - k))) = ρ i := by simp [hlb]
      rw [← h1]; exact .bvar
  | fvar idx ty =>
    intro k ρ v hfb _
    simp only [Expr.fvarsBelow] at hfb
    simp only [Ix.Kernel.Expr.closeN]
    have hnot : ¬ (k + (d - 1 - idx) < k) := by omega
    have hsub : d - 1 - (k + (d - 1 - idx) - k) = idx := by omega
    constructor
    · intro h; cases h
      simp only [hnot, ↓reduceIte]
      rw [show d - 1 - (k + (d - 1 - idx) - k) = idx by omega]
      exact .fvar
    · intro h; cases h
      have h1 : (if k + (d - 1 - idx) < k then ρ (k + (d - 1 - idx))
          else σ (d - 1 - (k + (d - 1 - idx) - k))) = σ idx := by
        simp only [hnot, ↓reduceIte]; rw [hsub]
      rw [← h1]; exact .bvar
  | sort u =>
    intro k ρ v _ _
    simp only [Ix.Kernel.Expr.closeN]
    exact ⟨fun h => by cases h; exact .sort, fun h => by cases h; exact .sort⟩
  | const n us =>
    intro k ρ v _ _
    simp only [Ix.Kernel.Expr.closeN]
    exact ⟨fun h => by cases h with | const hf hl => exact .const hf hl,
           fun h => by cases h with | const hf hl => exact .const hf hl⟩
  | app f a ihf iha =>
    intro k ρ v hfb hlb
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Expr.closeN]
    constructor
    · intro h; cases h with
      | app hf ha => exact .app ((ihf hfb.1 hlb.1).mp hf) ((iha hfb.2 hlb.2).mp ha)
    · intro h; cases h with
      | app hf ha => exact .app ((ihf hfb.1 hlb.1).mpr hf) ((iha hfb.2 hlb.2).mpr ha)
  | lam ty body m ihty ihb =>
    intro k ρ v hfb hlb
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Expr.closeN]
    have hpush : ∀ x : V,
        Ix.Kernel.push x (fun i => if i < k then ρ i else σ (d - 1 - (i - k))) =
        (fun i => if i < k + 1 then Ix.Kernel.push x ρ i else σ (d - 1 - (i - (k + 1)))) := by
      intro x; funext i
      cases i with
      | zero => simp [Ix.Kernel.push]
      | succ i' =>
        simp only [Ix.Kernel.push, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    constructor
    · intro h; cases h with
      | lam hA hF hP =>
        refine .lam ((ihty hfb.1 hlb.1).mp hA) (fun x hx => ?_) hP
        have h1 := hF x hx
        rw [hpush x] at h1
        exact (ihb hfb.2 hlb.2).mp h1
    · intro h; cases h with
      | lam hA hF hP =>
        refine .lam ((ihty hfb.1 hlb.1).mpr hA) (fun x hx => ?_) hP
        rw [hpush x]
        exact (ihb hfb.2 hlb.2).mpr (hF x hx)
  | forallE ty body m ihty ihb =>
    intro k ρ v hfb hlb
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Expr.closeN]
    have hpush : ∀ x : V,
        Ix.Kernel.push x (fun i => if i < k then ρ i else σ (d - 1 - (i - k))) =
        (fun i => if i < k + 1 then Ix.Kernel.push x ρ i else σ (d - 1 - (i - (k + 1)))) := by
      intro x; funext i
      cases i with
      | zero => simp [Ix.Kernel.push]
      | succ i' =>
        simp only [Ix.Kernel.push, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    constructor
    · intro h; cases h with
      | pi hA hB hP =>
        refine .pi ((ihty hfb.1 hlb.1).mp hA) (fun x hx => ?_) hP
        have h1 := hB x hx
        rw [hpush x] at h1
        exact (ihb hfb.2 hlb.2).mp h1
    · intro h; cases h with
      | pi hA hB hP =>
        refine .pi ((ihty hfb.1 hlb.1).mpr hA) (fun x hx => ?_) hP
        rw [hpush x]
        exact (ihb hfb.2 hlb.2).mpr (hB x hx)
  | letE ty val body lmeta _ _ _ =>
    intro k ρ v _ _
    simp only [Ix.Kernel.Expr.closeN]
    constructor <;> intro h <;> cases h
  | lit l =>
    intro k ρ v _ _
    simp only [Ix.Kernel.Expr.closeN]
    cases l with
    | natVal n =>
      constructor
      · intro h; cases h with
        | natLit hn =>
          exact .natLit ((Ix.Kernel.DenotesO.of_denotes hn).congr_env
            (k := 0) (fun _ h0 => nomatch h0) (Ix.Kernel.natLitToConstructor_looseBVarsBounded n 0))
      · intro h; cases h with
        | natLit hn =>
          exact .natLit ((hn.congr_env (k := 0) (fun _ h0 => nomatch h0)
            (Ix.Kernel.natLitToConstructor_looseBVarsBounded n 0)).to_denotes
            (Ix.Kernel.natLitToConstructor_hasFvar n))
    | strVal s =>
      constructor
      · intro h; cases h with
        | strLit hs =>
          exact .strLit ((Ix.Kernel.DenotesO.of_denotes hs).congr_env
            (k := 0) (fun _ h0 => nomatch h0) (Ix.Kernel.strLitToConstructor_looseBVars s 0))
      · intro h; cases h with
        | strLit hs =>
          exact .strLit ((hs.congr_env (k := 0) (fun _ h0 => nomatch h0)
            (Ix.Kernel.strLitToConstructor_looseBVars s 0)).to_denotes
            (Ix.Kernel.strLitToConstructor_hasFvar s))
  | proj s i e ih =>
    intro k ρ v hfb hlb
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded] at hlb
    simp only [Ix.Kernel.Expr.closeN]
    constructor
    · intro h; cases h with
      | proj_table ht he => exact .proj_table ht ((ih hfb hlb).mp he)
      | proj_fst ht he => exact .proj_fst ht ((ih hfb hlb).mp he)
      | proj_snd ht he => exact .proj_snd ht ((ih hfb hlb).mp he)
    · intro h; cases h with
      | proj_table ht he => exact .proj_table ht ((ih hfb hlb).mpr he)
      | proj_fst ht he => exact .proj_fst ht ((ih hfb hlb).mpr he)
      | proj_snd ht he => exact .proj_snd ht ((ih hfb hlb).mpr he)

/-- `GradedBy Denotes` on `closeN d e k` transfers to `GradedBy DenotesO` on `e`. -/
theorem GradedByO_of_gradedBy_closeN {cval : Key md → (LevelParam → Nat) → V} {env : Env md}
    {φ : LevelParam → Nat} {σ : Nat → V} {d : Nat} :
    ∀ {e : Expr md} {k : Nat} {ρ : Ix.Kernel.BVarIdx → V},
      e.fvarsBelow d → e.looseBVarsBounded k = true →
      Ix.Kernel.GradedBy (Ix.Kernel.Denotes cval env φ)
        (fun i => if i < k then ρ i else σ (d - 1 - (i - k)))
        (Ix.Kernel.Expr.closeN d e k) →
      Ix.Kernel.GradedBy (Ix.Kernel.DenotesO cval env φ σ) ρ e := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | const _ _ | letE _ _ _ _ | lit _ =>
    intro _ _ _ _ _; exact True.intro
  | app f a ihf iha =>
    intro k ρ hfb hlb h
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Expr.closeN, Ix.Kernel.GradedBy] at h ⊢
    obtain ⟨hgf, hga, r, A, F, X, B, hF, hX, hm, hx, h0⟩ := h
    exact ⟨ihf hfb.1 hlb.1 hgf, iha hfb.2 hlb.2 hga, r, A, F, X, B,
      (DenotesO_iff_denotes_closeN hfb.1 hlb.1).mp hF,
      (DenotesO_iff_denotes_closeN hfb.2 hlb.2).mp hX, hm, hx, h0⟩
  | lam ty body m ihty ihb =>
    intro k ρ hfb hlb h
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Expr.closeN, Ix.Kernel.GradedBy] at h ⊢
    have hpush : ∀ x : V,
        Ix.Kernel.push x (fun i => if i < k then ρ i else σ (d - 1 - (i - k))) =
        (fun i => if i < k + 1 then Ix.Kernel.push x ρ i else σ (d - 1 - (i - (k + 1)))) := by
      intro x; funext i
      cases i with
      | zero => simp [Ix.Kernel.push]
      | succ i' =>
        simp only [Ix.Kernel.push, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    refine ⟨ihty hfb.1 hlb.1 h.1, fun A hA x hx => ?_⟩
    have h1 := h.2 A ((DenotesO_iff_denotes_closeN hfb.1 hlb.1).mpr hA) x hx
    rw [hpush x] at h1
    exact ihb hfb.2 hlb.2 h1
  | forallE ty body m ihty ihb =>
    intro k ρ hfb hlb h
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Expr.closeN, Ix.Kernel.GradedBy] at h ⊢
    have hpush : ∀ x : V,
        Ix.Kernel.push x (fun i => if i < k then ρ i else σ (d - 1 - (i - k))) =
        (fun i => if i < k + 1 then Ix.Kernel.push x ρ i else σ (d - 1 - (i - (k + 1)))) := by
      intro x; funext i
      cases i with
      | zero => simp [Ix.Kernel.push]
      | succ i' =>
        simp only [Ix.Kernel.push, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    refine ⟨ihty hfb.1 hlb.1 h.1, fun A hA x hx => ?_⟩
    have h1 := h.2 A ((DenotesO_iff_denotes_closeN hfb.1 hlb.1).mpr hA) x hx
    rw [hpush x] at h1
    exact ihb hfb.2 hlb.2 h1
  | proj s i e ih =>
    intro k ρ hfb hlb h
    simp only [Expr.fvarsBelow] at hfb
    simp only [Expr.looseBVarsBounded] at hlb
    simp only [Ix.Kernel.Expr.closeN, Ix.Kernel.GradedBy] at h ⊢
    exact ih hfb hlb h

/-- Transparent `Ix.Kernel.Model V env` wrapper with exposed `.cval = cvalOf mp.base2.acval`. -/
private noncomputable def openModelOfEnvModelM {μ : CheckMode} {env : Env md}
    (m : EnvModelM V μ env) : Ix.Kernel.Model V env where
  cval := cvalOf m.base2.acval
  mem := by
    intro c hc φ ρ
    obtain ⟨ta, hta⟩ := m.type_reads c hc φ
    have hwf := m.base2.wf c hc
    have hnf : c.toConstantVal.type.hasFvar = false := hwf.1
    have hlb : c.toConstantVal.type.looseBVarsBounded 0 = true := hwf.2.2.2.1
    have hbr := Denotes_of_denoteMeta (V := V) m.base2.cval_closedL 0
      c.toConstantVal.type hta (Ix.Kernel.fvarsBelow_zero_of_hasFvar_false hnf) hlb ρ
      (m.type_wellDenotedV c hc φ ta hta ρ)
    rw [Ix.Kernel.Expr.closeN_of_hasFvar _ 0 0 hnf] at hbr
    refine ⟨interp V ρ ta, hbr, ?_⟩
    rw [← interp_cvalOf m.base2.cval_closedL]
    exact m.mem_type c hc φ ta hta ρ
  false_empty := by
    intro φ ρ F h
    suffices hs : ∀ (ψ : LevelParam → Nat) (ci : ConstantInfo md),
        env.find? Ix.Kernel.falseName = some ci →
        cvalOf (V := V) m.base2.acval Ix.Kernel.falseName ψ = SetTheory.empty by
      cases h with
      | const hf _ => exact hs _ _ hf
    intro ψ ci hf
    have hpd : Ix.Kernel.Verify.pinnedStructT (md := md) Ix.Kernel.falseName ψ
        = some (Term.const .empty [0]) := by
      cases md <;> simp +decide [Ix.Kernel.Verify.pinnedStructT]
    have he : (m.base2.acval Ix.Kernel.falseName ψ).erase = Term.const .empty [0] :=
      m.base2.cvalE_pinned (n := Ix.Kernel.falseName) (by (cases md <;> decide)) (by rw [hf]; rfl) ψ hpd
    rw [cvalOf, erase_eq_const he, interp_const]
    rfl
  eq_equality := by
    intro u φ ρ E A a b h hA ha hb
    cases h with
    | const hf _ =>
      have hpin := (m.base2.basis_pinned _ _ hf (by (cases md <;> decide))).1
      rw [show Ix.Kernel.pinnedInfo Ix.Kernel.eqName = Ix.Kernel.eqA from rfl] at hpin
      subst hpin
      rw [show (Ix.Kernel.eqA : ConstantInfo md).toConstantVal.levelParams = [Ix.Kernel.uN] from rfl]
      have hψ : Level.substFn φ [Ix.Kernel.uN] [u] Ix.Kernel.uN = Level.eval φ u := by
        simp [Level.substFn]
      have hlaw := (m.eq_law hf (Level.substFn φ [Ix.Kernel.uN] [u])).1 ρ A a b
        (by rw [hψ]; exact hA) ha hb
      rw [interp_cvalOf m.base2.cval_closedL] at hlaw
      exact hlaw
  punit_unit := fun _ _ _ _ _ _ _ _ _ _ hP hQ hx hy =>
    (punit_pt_of_envModelM m hP hx).trans (punit_pt_of_envModelM m hQ hy).symm
  defn_value := by
    intro cv value hint hmem φ ρ
    have hr := m.defn_reads φ cv value ⟨hint, hmem⟩
    have hv := (m.base2.wf _ hmem).2.2.2.2.1 cv value hint rfl
    have hb := Denotes_of_denoteMeta (V := V) m.base2.cval_closedL 0 value hr
      (Ix.Kernel.fvarsBelow_zero_of_hasFvar_false hv.1) hv.2.2.2 ρ
      ⟨m.base2.acval_wellDenoted _ φ ρ, m.acval_validV _ φ ρ⟩
    rw [Ix.Kernel.Expr.closeN_of_hasFvar _ 0 0 hv.1, interp_cvalOf m.base2.cval_closedL] at hb
    exact hb
  iota_rule := iotaLaw_of_envModelM m
  unit_like := unitLikeLaw_of_envModelM m
  proj_law := projLaw_of_envModelM m
  proj_type := projTypeLaw_of_envModelM m
  eta_fn := etaFnLaw_of_envModelM m
  lit_ops := natLitLaw_of_envModelM m
  nat_add := natAddLaw_of_envModelM m
  graded := by
    intro c hc φ ρ
    refine ⟨?_, ?_⟩
    · obtain ⟨ta, hta⟩ := m.type_reads c hc φ
      have hwf := m.base2.wf c hc
      have hnf : c.toConstantVal.type.hasFvar = false := hwf.1
      have hlb : c.toConstantVal.type.looseBVarsBounded 0 = true := hwf.2.2.2.1
      have hg := GradedBy_of_denoteMeta (V := V) m.base2.cval_closedL 0
        c.toConstantVal.type hta (Ix.Kernel.fvarsBelow_zero_of_hasFvar_false hnf) hlb ρ
        (m.type_wellDenotedV c hc φ ta hta ρ)
      rwa [Ix.Kernel.Expr.closeN_of_hasFvar _ 0 0 hnf] at hg
    · intro cv value hint hceq
      subst hceq
      have hr := m.defn_reads φ cv value ⟨hint, hc⟩
      have hv := (m.base2.wf _ hc).2.2.2.2.1 cv value hint rfl
      have hg := GradedBy_of_denoteMeta (V := V) m.base2.cval_closedL 0 value hr
        (Ix.Kernel.fvarsBelow_zero_of_hasFvar_false hv.1) hv.2.2.2 ρ
        ⟨m.base2.acval_wellDenoted _ φ ρ, m.acval_validV _ φ ρ⟩
      rwa [Ix.Kernel.Expr.closeN_of_hasFvar _ 0 0 hv.1] at hg
  cval_params := fun n ci h φ₁ φ₂ agree => by
    unfold cvalOf
    rw [m.base2.acval_params n ci h φ₁ φ₂ agree]

/-- Bridge from `denoteMeta` + `WellDenotedV` at `ρ = fun i => σ (d - 1 - i)` to `Open.Den` & `Open.Gr`. -/
private theorem Open_Den_Gr_of_denoteMeta {μ : CheckMode} {env : Env md} (mp : EnvModelM V μ env)
    {φ : LevelParam → Nat} {d : Nat} {e : Expr md} {ea : AnnotTerm} {σ : Nat → V}
    (hden : denoteMeta mp.base2.acval env φ d e = some ea)
    (hfb : e.fvarsBelow d) (hlb : e.looseBVarsBounded 0 = true)
    (hwd : WellDenotedV V (fun i => σ (d - 1 - i)) ea) :
    Ix.Kernel.Open.Den (openModelOfEnvModelM mp) φ σ e (interp V (fun i => σ (d - 1 - i)) ea) ∧
    Ix.Kernel.Open.Gr (openModelOfEnvModelM mp) φ σ e := by
  have hρEq : (fun i => if i < 0 then Ix.Kernel.Open.ρ₀ i else σ (d - 1 - (i - 0))) =
      (fun i => σ (d - 1 - i)) := by funext i; simp
  have h1 := Denotes_of_denoteMeta (V := V) mp.base2.cval_closedL d e hden hfb hlb
    (fun i => σ (d - 1 - i)) hwd
  have h2 := GradedBy_of_denoteMeta (V := V) mp.base2.cval_closedL d e hden hfb hlb
    (fun i => σ (d - 1 - i)) hwd
  rw [← hρEq] at h1 h2
  refine ⟨?_, GradedByO_of_gradedBy_closeN hfb hlb h2⟩
  have h1' := (DenotesO_iff_denotes_closeN hfb hlb).mp h1
  rwa [hρEq] at h1'

omit [SetTheory V] in
theorem fvarLeaves_snd_wscoped :
    ∀ {e : Expr md} {d : Nat}, Expr.WScoped d e → ∀ l ∈ e.fvarLeaves, Expr.WScoped l.1 l.2 := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hw.2
    · exact ih hw.2 l hl
  | app f a ihf iha =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf hw.1 l hl
    · exact iha hw.2 l hl
  | lam ty body _ ihty ihbody | forallE ty body _ ihty ihbody =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihty hw.1 l hl
    · exact ihbody hw.2 l hl
  | letE ty val body _ ihty ihval ihbody =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact ihty hw.1 l hl
    · exact ihval hw.2.1 l hl
    · exact ihbody hw.2.2 l hl
  | proj _ _ e ih =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves] at hl
    exact ih hw l hl
  | _ => intro d hw l hl; simp [Expr.fvarLeaves] at hl

/-- **Pointwise `Rules.DefEq` soundness at a SINGLE free-variable assignment `σ : Nat → V`**:
does NOT require global `Graded V Δa` on arbitrary valuations — only `WellDenotedV` and
context membership at the single `ρ := fun i => σ (d - 1 - i)`! -/
theorem defeq_pointwise_of_envModelM {μ : CheckMode} {env : Env md} (mp : EnvModelM V μ env)
    {φ : LevelParam → Nat} {d : Nat} {a b : Expr md} {aa ba : AnnotTerm} {σ : Nat → V}
    (hde : Ix.Kernel.Rules.DefEq env d a b)
    (hfa : Rules.Frame d a) (hfb : Rules.Frame d b)
    (hda : denoteMeta mp.base2.acval env φ d a = some aa)
    (hdb : denoteMeta mp.base2.acval env φ d b = some ba)
    (hwa : WellDenotedV V (fun i => σ (d - 1 - i)) aa)
    (hwb : WellDenotedV V (fun i => σ (d - 1 - i)) ba)
    (hctx : ∀ l ∈ a.fvarLeaves ++ b.fvarLeaves,
      ∃ ta, denoteMeta mp.base2.acval env φ d l.2 = some ta ∧
        WellDenotedV V (fun i => σ (d - 1 - i)) ta ∧
        σ l.1 ∈ˢ interp V (fun i => σ (d - 1 - i)) ta) :
    interp V (fun i => σ (d - 1 - i)) aa = interp V (fun i => σ (d - 1 - i)) ba := by
  have hse := Ix.Kernel.Open.EnvModelM.storedEnv mp
  have hds := Ix.Kernel.Open.defeq_sound (M := openModelOfEnvModelM mp) (φ := φ) hse hde hfa hfb
  obtain ⟨hdenA, hgrA⟩ := Open_Den_Gr_of_denoteMeta mp hda hfa.1.fvarsBelow hfa.2.1 hwa
  obtain ⟨hdenB, hgrB⟩ := Open_Den_Gr_of_denoteMeta mp hdb hfb.1.fvarsBelow hfb.2.1 hwb
  have hCtxOf : ∀ (e : Expr md), Rules.Frame d e →
      (∀ l ∈ e.fvarLeaves, ∃ ta, denoteMeta mp.base2.acval env φ d l.2 = some ta ∧
        WellDenotedV V (fun i => σ (d - 1 - i)) ta ∧
        σ l.1 ∈ˢ interp V (fun i => σ (d - 1 - i)) ta) →
      Ix.Kernel.Open.Ctx (openModelOfEnvModelM mp) φ σ e := by
    intro e hfe hle l hl
    obtain ⟨ta, hta, hwta, hmem⟩ := hle l hl
    have hlWs : Expr.WScoped d l.2 :=
      (fvarLeaves_snd_wscoped hfe.1 l hl).mono (Nat.le_of_lt (Expr.fvarLeaves_fst_lt hfe.1 l hl))
    have hlLb : l.2.looseBVarsBounded 0 = true := hfe.2.2 l hl
    obtain ⟨hdenL, hgrL⟩ := Open_Den_Gr_of_denoteMeta mp hta hlWs.fvarsBelow hlLb hwta
    exact ⟨⟨interp V (fun i => σ (d - 1 - i)) ta, hdenL, hmem⟩, hgrL⟩
  exact hds σ
    (hCtxOf a hfa fun l hl => hctx l (List.mem_append_left _ hl))
    (hCtxOf b hfb fun l hl => hctx l (List.mem_append_right _ hl))
    _ _ hdenA hdenB hgrA hgrB

/-- Helper: `interp V (fun i => σ (d - 1 - i)) e = interp V (consList ((List.range d).map σ) ρ) e`
whenever `e` has `bvarsBelow d`. -/
theorem interp_fvar_frame_eq_consList {d : Nat} {e : AnnotTerm} (hbv : Term.bvarsBelow d e.erase)
    (σ : Nat → V) (ρ : Nat → V) :
    interp V (fun i => σ (d - 1 - i)) e = interp V (consList ((List.range d).map σ) ρ) e := by
  refine interp_congr_noBVar e (NoBVar_of_bvarsBelow hbv (fun i hi => hi)) fun i hi => ?_
  have hilt : i < d := by omega
  have h1 := consList_range_map_get σ ρ d (d - 1 - i) (by omega)
  rw [show d - 1 - (d - 1 - i) = i by omega] at h1
  exact h1.symm

/-- Helper: `WellDenotedV V (fun i => σ (d - 1 - i)) e ↔ WellDenotedV V (consList ((List.range d).map σ) ρ) e`
whenever `e` has `bvarsBelow d`. -/
theorem wellDenotedV_fvar_frame_iff_consList {d : Nat} {e : AnnotTerm}
    (hbv : Term.bvarsBelow d e.erase) (σ : Nat → V) (ρ : Nat → V) :
    WellDenotedV V (fun i => σ (d - 1 - i)) e ↔
      WellDenotedV V (consList ((List.range d).map σ) ρ) e := by
  have hnb : NoBVar (fun i => d ≤ i) e := NoBVar_of_bvarsBelow hbv (fun i hi => hi)
  have hag : ∀ i, ¬ d ≤ i → (fun j => σ (d - 1 - j)) i = consList ((List.range d).map σ) ρ i := by
    intro i hnot
    have hilt : i < d := by omega
    have h1 := consList_range_map_get σ ρ d (d - 1 - i) (by omega)
    rw [show d - 1 - (d - 1 - i) = i by omega] at h1
    exact h1.symm
  unfold WellDenotedV
  rw [WellDenoted_congr_noBVar e hnb hag, AnnotValid_congr_noBVar e hnb hag]

omit [SetTheory V] in
/-- If `(e.abstract1 k 0).fvarsBelow k`, then `e.fvarsBelow (k + 1)`. -/
theorem fvarsBelow_of_abstract1 {k : Nat} :
    ∀ {e : Expr md} {c : Nat}, (e.abstract1 k c).fvarsBelow k → e.fvarsBelow (k + 1)
  | .bvar _, _, _ => trivial
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .fvar j ty, c, h => by
    unfold Expr.abstract1 at h
    split at h
    · rename_i heq
      subst heq; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt h
  | .app f a, c, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2⟩
  | .letE t v b _, c, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2.1, fvarsBelow_of_abstract1 h.2.2⟩
  | .proj _ _ e, c, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact fvarsBelow_of_abstract1 h

omit [SetTheory V] in
/-- Every binder `bs[i].1` in a `closeTelescope` with `fvarsBelow k` satisfies `fvarsBelow (k + i)`. -/
theorem closeTelescope_fvarsBelow :
    ∀ {bs : List (Expr md × BinderMeta)} {k : Nat} {body : Expr md},
      (Ix.Kernel.closeTelescope bs k body).fvarsBelow k →
      (∀ (i : Nat) (b : Expr md × BinderMeta), bs[i]? = some b → b.1.fvarsBelow (k + i)) ∧
      body.fvarsBelow (k + bs.length)
  | [], k, body, h => ⟨(fun _ _ hi => nomatch hi), by simpa [Ix.Kernel.closeTelescope] using h⟩
  | b :: bs, k, body, h => by
    simp only [Ix.Kernel.closeTelescope, Expr.fvarsBelow] at h
    have hrest := closeTelescope_fvarsBelow (bs := bs) (k := k + 1) (body := body)
      (fvarsBelow_of_abstract1 h.2)
    refine ⟨fun i b' hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using hrest.2⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi; simpa using h.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      have hr := hrest.1 i' b' hi
      rwa [show k + (i' + 1) = k + 1 + i' by omega]

omit [SetTheory V] in
/-- If `(closeTelescope bs 0 body).hasFvar = false`, then every binder `bs[i].1` has `fvarsBelow i`
and `body` has `fvarsBelow bs.length`. -/
theorem closeTelescope_hasFvar_false_fvarsBelow {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (h : (Ix.Kernel.closeTelescope bs 0 body).hasFvar = false) :
    (∀ (i : Nat) (b : Expr md × BinderMeta), bs[i]? = some b → b.1.fvarsBelow i) ∧
    body.fvarsBelow bs.length := by
  have h0 : (Ix.Kernel.closeTelescope bs 0 body).fvarsBelow 0 :=
    Ix.Kernel.fvarsBelow_zero_of_hasFvar_false h
  obtain ⟨h1, h2⟩ := closeTelescope_fvarsBelow h0
  exact ⟨fun i b hb => by simpa using h1 i b hb, by simpa using h2⟩

end OpenDefEqBridge


section BlockRecDefs
variable {V : Type w} [SetTheory V] {md : Mode}

/-- Canonical `LfpDatum` lookup in `u.lfpBlocks` keyed by `capsC.all`, guaranteeing that
every mutual container node and every `ClassDatum` for the same inductive block select the
exact same `LfpDatum`. -/
theorem findLfpFor_exists {μ : CheckMode} {env : Env md}
    (u : EnvModelU V μ env) {C : Key md} {cvC : ConstantVal md} {capsC : IndCaps md}
    (hFind : env.find? C = some (.indInfo cvC capsC))
    (hneQ : C ≠ Ix.Kernel.quotName) :
    ∃ (D : LfpDatum V md) (mc : Nat),
      u.lfpBlocks.find? (fun D' => D'.names == capsC.all) = some D ∧
      D ∈ u.lfpBlocks ∧
      D.names = capsC.all ∧
      mc < D.k ∧
      D.member mc = C := by
  obtain ⟨D₀, hD₀in, m₀, hm₀, hmem₀⟩ :=
    u.lfpCover.cover C cvC capsC hFind (fun h0 => nomatch h0) hneQ
  have hAll₀ : capsC.all = D₀.names :=
    u.lfpCover.all D₀ hD₀in m₀ hm₀ cvC capsC (hmem₀.symm ▸ hFind)
  have hSome : (u.lfpBlocks.find? (fun D' => D'.names == capsC.all)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨D₀, hD₀in, by simp [hAll₀]⟩
  cases hF : u.lfpBlocks.find? (fun D' => D'.names == capsC.all) with
  | none => rw [hF] at hSome; exact nomatch hSome
  | some D =>
    have hDin : D ∈ u.lfpBlocks := List.mem_of_find?_eq_some hF
    have hBeq : (D.names == capsC.all) = true := List.find?_some (p := fun D' : LfpDatum V md => D'.names == capsC.all) hF
    have hNames : D.names = capsC.all := eq_of_beq hBeq
    have hDlen : D.names.length = D.k := u.lfpCover.len D hDin
    have hCmem : C ∈ D.names := by
      rw [hNames, hAll₀, ← hmem₀]
      unfold LfpDatum.member
      have hlen₀ : D₀.names.length = D₀.k := u.lfpCover.len D₀ hD₀in
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m₀ < D₀.names.length)]
      exact List.getElem_mem (by omega)
    obtain ⟨mc, hmcLen, hmcEq⟩ := List.mem_iff_getElem.mp hCmem
    refine ⟨D, mc, rfl, hDin, hNames, hDlen ▸ hmcLen, ?_⟩
    unfold LfpDatum.member
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmcLen, Option.getD_some, hmcEq]

/-- Root block data extracted from `u : EnvModelU V μ env` and `UniformRecsProof`. -/
structure RootBlockData {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) where
  D₀ : LfpDatum V md
  hD₀Canon : u.lfpBlocks.find? (fun D' => D'.names == spec.memberNames) = some D₀
  hD₀in : D₀ ∈ u.lfpBlocks
  hClause₀ : LfpClause u.mp.base2.acval D₀
  hStored₀ : LfpStored env D₀
  hReads₀ : LfpReads u.mp.base2.acval env D₀
  hCtorReads₀ : LfpCtorReads u.mp.base2.acval env D₀
  hOwn₀ : LfpOwn env D₀
  hNames : D₀.names = spec.memberNames
  hK : D₀.k = spec.members.length
  hN : D₀.N = D₀.k
  hParamsLen : (D₀.params φ).length = spec.nP
  /-- Syntactic former reading for every member `m < k` (handles both direct and alias formers). -/
  synOk : ∀ m, m < spec.members.length →
    ∃ (mem : UniformMemberSpec md) (synTy : Expr md) (abSyn : List (Nat × Nat × AnnotTerm)),
    spec.members[m]? = some mem ∧
    w.memberSynTys[m]? = some synTy ∧
    synTy.hasFvar = false ∧
    synTy.looseBVarsBounded 0 = true ∧
    abSyn.length = spec.nP + mem.nIdx ∧
    (∀ d ∈ abSyn, d.2.1 ≠ 0) ∧
    denoteMeta u.mp.base2.acval env φ 0 synTy = some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) ∧
    (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ)))) ∧
    (∀ ρ : Nat → V,
      interp V ρ (u.mp.base2.acval mem.cv.name φ) ∈ˢ
        interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ)))) ∧
    (∀ ρ : Nat → V, ∀ ps : List V,
      SpineFit ρ ((abSyn.take spec.nP).map (·.2.2)) ps ↔ SpineFit ρ (D₀.params φ) ps) ∧
    (∀ ρ : Nat → V, ∀ ps : List V, SpineFit ρ (D₀.params φ) ps →
      (∀ is : List V,
        SpineFit (consList ps ρ) ((abSyn.drop spec.nP).map (·.2.2)) is ↔
          SpineFit (consList ps ρ) (D₀.ids m φ) is) ∧
      (∀ is : List V, SpineFit (consList ps ρ) (D₀.ids m φ) is →
        mem.nIdx = (D₀.ids m φ).length ∧ D₀.w φ = spec.resSort.eval φ))
  /-- Dropped index telescope of `synTy` at fitting params equals `piTeleR 1` over `D₀.ids`. -/
  synDropPi : ∀ (m : Nat), m < spec.members.length →
      {synTy : Expr md} → {abSyn : List (Nat × Nat × AnnotTerm)} →
      w.memberSynTys[m]? = some synTy →
      denoteMeta u.mp.base2.acval env φ 0 synTy = some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) →
      ∀ (ρ : Nat → V) (ps : List V), SpineFit ρ (D₀.params φ) ps →
        interp V (consList ps ρ) (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) =
          piTeleR 1 (teleOfFields (consList ps ρ) (D₀.ids m φ)) (fun _ => (univ (D₀.w φ) : V))
  /-- Parameter telescope readings from `w.g.params` (length `spec.nP`). -/
  paramAs : List AnnotTerm
  hParamAsLen : paramAs.length = spec.nP
  hParamsFvs : ∀ (i : Nat) (fv : Expr md) (pA : AnnotTerm),
    w.g.params[i]? = some fv → paramAs[i]? = some pA →
    (∃ dom, fv = .fvar i dom) ∧
    Expr.WScoped i fv.fvarTypeD ∧
    fv.fvarTypeD.looseBVarsBounded 0 = true ∧
    FvarLeavesMatch w.g.params fv.fvarTypeD ∧
    denoteMeta u.mp.base2.acval env φ i fv.fvarTypeD = some pA ∧
    (∀ σ : Nat → V, Sat V (paramAs.take i).reverse σ → WellDenotedV V σ pA)
  hParamFit : ∀ (ρ : Nat → V) (ps : List V),
    SpineFit ρ paramAs ps ↔ SpineFit ρ (D₀.params φ) ps


/-- Pointwise soundness of `RecClassMatchJ` at any root parameter spine `pVals` fitting `D₀.params φ`. -/
theorem recClassMatchJ_interp_eq {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat)
    (rb : RootBlockData u h φ)
    {lvls₁ lvls₂ : List Level} {ds₁ ds₂ : List (Expr md)}
    {dsA₁ dsA₂ : List AnnotTerm} {ρ : Nat → V} {pVals : List V}
    (hmatch : RecClassMatchJ (rulesJW (md := md)) env spec w.memberSynTys w.g.params lvls₁ ds₁ lvls₂ ds₂)
    (hfit : SpineFit ρ rb.paramAs pVals)
    (hsp₁ : DenoteMetaSpine u.mp.base2.acval env φ spec.nP ds₁ dsA₁)
    (hsp₂ : DenoteMetaSpine u.mp.base2.acval env φ spec.nP ds₂ dsA₂)
    (hwd₁ : ∀ a ∈ dsA₁, WellDenotedV V (consList pVals ρ) a)
    (hwd₂ : ∀ a ∈ dsA₂, WellDenotedV V (consList pVals ρ) a) :
    lvls₁.map (Level.eval φ) = lvls₂.map (Level.eval φ) ∧
    dsA₁.map (interp V (consList pVals ρ)) = dsA₂.map (interp V (consList pVals ρ)) := by
  obtain ⟨_, hlvlsEq, hdsLen, hper⟩ := hmatch
  refine ⟨hlvlsEq φ, ?_⟩
  have hlen₁ : dsA₁.length = ds₁.length := (denoteMetaSpine_length_eq hsp₁).symm
  have hlen₂ : dsA₂.length = ds₂.length := (denoteMetaSpine_length_eq hsp₂).symm
  have hpValsLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
  refine List.ext_getElem (by simp [hlen₁, hlen₂, hdsLen]) fun p hp1 hp2 => ?_
  have hpLt : p < ds₁.length := by simp at hp1; omega
  obtain ⟨d₁, d₂, hd₁, hd₂, hrel⟩ := hper p hpLt
  obtain ⟨a₁, ha₁, hden₁⟩ := denoteMetaSpine_getElem? hsp₁ p d₁ hd₁
  obtain ⟨a₂, ha₂, hden₂⟩ := denoteMetaSpine_getElem? hsp₂ p d₂ hd₂
  simp only [List.getElem_map]
  have ha₁Eq : dsA₁[p] = a₁ := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha₁)
  have ha₂Eq : dsA₂[p] = a₂ := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha₂)
  rw [ha₁Eq, ha₂Eq]
  rcases hrel with heqPW | ⟨d₂', heq₂, hlb₁, hfm₁, hlb₂', hfm₂', hde⟩
  · rw [← denoteMeta_of_exprEqPW heqPW, hden₁] at hden₂
    cases hden₂; rfl
  · have hden₂' : denoteMeta u.mp.base2.acval env φ spec.nP d₂' = some a₂ := by
      rw [← denoteMeta_of_exprEqPW heq₂]; exact hden₂
    -- Build single valuation `σ : Nat → V` with `pVals` on `< nP` and true formers on `nP ..< nP + k`
    let k := spec.members.length
    let holes := Ix.Kernel.targetHoles w.memberSynTys spec.nP
    let σ : Nat → V := fun i =>
      if i < spec.nP then pVals.getD i pt
      else if i < spec.nP + k then
        interp V (fun _ => empty) (u.mp.base2.acval (spec.memberNames.getD (i - spec.nP) default) φ)
      else empty
    have hσP : (List.range spec.nP).map σ = pVals := by
      refine List.ext_getElem (by simp [hpValsLen]) fun i hi1 hi2 => ?_
      have hilt : i < spec.nP := by simp at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_range, σ, hilt, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < pVals.length),
        Option.getD_some]
    have hσM : ∀ t, t < spec.memberNames.length →
        σ (spec.nP + t) = interp V (fun _ => empty) (u.mp.base2.acval (spec.memberNames.getD t default) φ) := by
      intro t ht
      have htk : t < k := by simpa [k, UniformBlockSpec.memberNames] using ht
      simp only [σ, show ¬ (spec.nP + t < spec.nP) by omega, ↓reduceIte,
        show spec.nP + t < spec.nP + k by omega, Nat.add_sub_cancel_left]
    have hFindM : ∀ t, t < spec.memberNames.length → ∃ cv caps,
        env.find? (spec.memberNames.getD t default) = some (.indInfo cv caps) ∧
        cv.levelParams = spec.lps := by
      intro t ht
      have htk : t < k := by simpa [k, UniformBlockSpec.memberNames] using ht
      obtain ⟨mem, hmem, _, _, _, _, hfm, _⟩ := h.members_stored t htk
      have hkey : spec.memberNames.getD t default = mem.cv.name := by
        simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, hmem]
      rw [hkey]
      exact ⟨mem.cv, mem.caps, hfm, h.member_lps mem (List.mem_of_getElem? hmem)⟩
    have hHolesLen : holes.length = spec.memberNames.length := by
      simp [holes, Ix.Kernel.targetHoles, h.memberSynTys_len, UniformBlockSpec.memberNames]
    have hHolesGet : ∀ t, t < spec.memberNames.length → ∃ ty, holes[t]? = some (.fvar (spec.nP + t) ty) := by
      intro t ht
      have hts : t < w.memberSynTys.length := by
        rw [h.memberSynTys_len]; simpa [UniformBlockSpec.memberNames] using ht
      exact ⟨w.memberSynTys.getD t default, by
        simp [holes, Ix.Kernel.targetHoles, hts]⟩
    have hFvsParam : ∀ (i : Nat) (fv : Expr md), w.g.params[i]? = some fv →
        Expr.WScoped i fv.fvarTypeD ∧ fv.fvarTypeD.looseBVarsBounded 0 = true := by
      intro i fv hfv
      have hilt : i < spec.nP := h.g_params_len ▸ (List.getElem?_eq_some_iff.mp hfv).1
      have hiltP : i < rb.paramAs.length := by rw [rb.hParamAsLen]; exact hilt
      have hpA : rb.paramAs[i]? = some rb.paramAs[i] := List.getElem?_eq_getElem hiltP
      obtain ⟨_, hws, hlb, _, _, _⟩ := rb.hParamsFvs i fv rb.paramAs[i] hfv hpA
      exact ⟨hws, hlb⟩
    have hFvsAll : ∀ (i : Nat) (fv : Expr md), (w.g.params ++ holes)[i]? = some fv →
        Expr.WScoped i fv.fvarTypeD ∧ fv.fvarTypeD.looseBVarsBounded 0 = true := by
      intro i fv hfv
      by_cases hi : i < spec.nP
      · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact hi)] at hfv
        exact hFvsParam i fv hfv
      · rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len] at hfv
        have ht : i - spec.nP < w.memberSynTys.length := by
          have h1 := (List.getElem?_eq_some_iff.mp hfv).1
          simp only [holes, Ix.Kernel.targetHoles, List.length_map, List.length_range] at h1
          exact h1
        simp only [holes, Ix.Kernel.targetHoles, List.getElem?_map, List.getElem?_range ht,
          Option.map_some, Option.some.injEq] at hfv
        subst hfv
        obtain ⟨_, synTy, _, _, hsyn, hnf, hlb, _, _, _, _, _, _, _⟩ :=
          rb.synOk (i - spec.nP) (by rw [← h.memberSynTys_len]; exact ht)
        have hsynEq : w.memberSynTys.getD (i - spec.nP) default = synTy := by
          simp [List.getD_eq_getElem?_getD, hsyn]
        simp only [Expr.fvarTypeD, hsynEq]
        exact ⟨(Expr.WScoped.of_not_hasFvar hnf).mono (Nat.zero_le _), hlb⟩
    have hSynNf : ∀ s ∈ w.memberSynTys, s.hasFvar = false := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨_, synTy, _, _, hsyn, hnf, _, _, _, _, _, _, _, _⟩ :=
        rb.synOk j (by rw [← h.memberSynTys_len]; exact hj)
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hsyn
      exact hsyn ▸ hnf
    have hSynLb : ∀ s ∈ holes, s.looseBVarsBounded 0 = true := by
      intro s hs
      simp only [holes, Ix.Kernel.targetHoles, List.mem_map] at hs
      obtain ⟨_, _, rfl⟩ := hs; rfl
    have hNamesSyn : spec.memberNames.length = w.memberSynTys.length := by
      rw [h.memberSynTys_len]; simp [UniformBlockSpec.memberNames]
    have hAllLen : (w.g.params ++ holes).length = spec.nP + k := by
      simp [holes, Ix.Kernel.targetHoles, h.g_params_len, h.memberSynTys_len, k]
    have hws₁ : Expr.WScoped spec.nP d₁ := by
      rw [← h.g_params_len]; exact fvarLeavesMatch_wscoped (fun i fv hf => (hFvsParam i fv hf).1) hfm₁
    have hws₂' : Expr.WScoped spec.nP d₂' := by
      rw [← h.g_params_len]; exact fvarLeavesMatch_wscoped (fun i fv hf => (hFvsParam i fv hf).1) hfm₂'
    have hfb₁ : d₁.fvarsBelow spec.nP := hws₁.fvarsBelow
    have hfb₂' : d₂'.fvarsBelow spec.nP := hws₂'.fvarsBelow
    have hfr₁ : Rules.Frame (spec.nP + k) (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param) holes d₁) := by
      rw [← hAllLen]
      refine fvarLeavesMatch_frame hFvsAll ?_ (looseBVarsBounded_targetAbs hSynLb hlb₁)
      simpa [holes, h.g_params_len] using fvarLeavesMatch_targetAbs hSynNf hNamesSyn hfm₁
    have hfr₂ : Rules.Frame (spec.nP + k) (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param) holes d₂') := by
      rw [← hAllLen]
      refine fvarLeavesMatch_frame hFvsAll ?_ (looseBVarsBounded_targetAbs hSynLb hlb₂')
      simpa [holes, h.g_params_len] using fvarLeavesMatch_targetAbs hSynNf hNamesSyn hfm₂'
    obtain ⟨a₁Abs, hden₁Abs, hwd₁Abs, heq₁Abs⟩ :=
      denoteMeta_targetAbs_wd_interp u.mp hHolesLen hHolesGet hFindM hσM hfb₁ hlb₁ hden₁
    obtain ⟨a₂Abs, hden₂Abs, hwd₂Abs, heq₂Abs⟩ :=
      denoteMeta_targetAbs_wd_interp u.mp hHolesLen hHolesGet hFindM hσM hfb₂' hlb₂' hden₂'
    have hbv₁ : Term.bvarsBelow spec.nP a₁.erase := denoteMeta_bvarsBelow u.mp.base2 hws₁ hlb₁ hden₁
    have hbv₂ : Term.bvarsBelow spec.nP a₂.erase := denoteMeta_bvarsBelow u.mp.base2 hws₂' hlb₂' hden₂'
    have hwd₁σ : WellDenotedV V (fun i => σ (spec.nP - 1 - i)) a₁ :=
      (wellDenotedV_fvar_frame_iff_consList hbv₁ σ ρ).mpr (by rw [hσP]; exact hwd₁ a₁ (List.mem_of_getElem? ha₁))
    have hwd₂σ : WellDenotedV V (fun i => σ (spec.nP - 1 - i)) a₂ :=
      (wellDenotedV_fvar_frame_iff_consList hbv₂ σ ρ).mpr (by rw [hσP]; exact hwd₂ a₂ (List.mem_of_getElem? ha₂))
    have hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat),
        (u.mp.base2.acval n ψ).liftN 1 j = u.mp.base2.acval n ψ :=
      fun n ψ j => liftN_eq_self_of_closed (u.mp.base2.cval_closed n ψ) j
    have hctx : ∀ l ∈ (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param) holes d₁).fvarLeaves ++
          (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param) holes d₂').fvarLeaves,
        ∃ ta, denoteMeta u.mp.base2.acval env φ (spec.nP + k) l.2 = some ta ∧
          WellDenotedV V (fun i => σ (spec.nP + k - 1 - i)) ta ∧
          σ l.1 ∈ˢ interp V (fun i => σ (spec.nP + k - 1 - i)) ta := by
      intro l hl
      have hfmL : ∃ fv, (w.g.params ++ holes)[l.1]? = some fv ∧ l.2 = fv.fvarTypeD := by
        have hfm1' : FvarLeavesMatch (w.g.params ++ holes)
            (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param) holes d₁) := by
          simpa [holes, h.g_params_len] using fvarLeavesMatch_targetAbs hSynNf hNamesSyn hfm₁
        have hfm2' : FvarLeavesMatch (w.g.params ++ holes)
            (Ix.Kernel.targetAbs spec.memberNames (spec.lps.map .param) holes d₂') := by
          simpa [holes, h.g_params_len] using fvarLeavesMatch_targetAbs hSynNf hNamesSyn hfm₂'
        rcases List.mem_append.mp hl with hl1 | hl2
        · exact hfm1' l hl1
        · exact hfm2' l hl2
      obtain ⟨fv, hfv, htyEq⟩ := hfmL
      by_cases hi : l.1 < spec.nP
      · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact hi)] at hfv
        have hiP : l.1 < rb.paramAs.length := by rw [rb.hParamAsLen]; exact hi
        have hpA : rb.paramAs[l.1]? = some rb.paramAs[l.1] := List.getElem?_eq_getElem hiP
        obtain ⟨_, hws, hlb, _, hdenP, hwdP⟩ := rb.hParamsFvs l.1 fv rb.paramAs[l.1] hfv hpA
        have hdenLift : denoteMeta u.mp.base2.acval env φ (spec.nP + k) fv.fvarTypeD =
            some (rb.paramAs[l.1].liftN (spec.nP + k - l.1) 0) := by
          have h1 := denoteMeta_weaken_add_acval hacl (spec.nP + k - l.1) hws (env := env) (φ := φ)
          rw [show l.1 + (spec.nP + k - l.1) = spec.nP + k by omega, hdenP] at h1
          exact h1
        refine ⟨rb.paramAs[l.1].liftN (spec.nP + k - l.1) 0, htyEq ▸ hdenLift, ?_, ?_⟩
        · have hsh : shiftE (spec.nP + k - l.1) 0 (fun i => σ (spec.nP + k - 1 - i)) =
              fun i => σ (l.1 - 1 - i) := by
            funext j; simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega
          have hbvP : Term.bvarsBelow l.1 rb.paramAs[l.1].erase :=
            denoteMeta_bvarsBelow u.mp.base2 hws hlb hdenP
          have hσTake : (List.range l.1).map σ = pVals.take l.1 := by
            refine List.ext_getElem (by simp [hpValsLen]; omega) fun j hj1 hj2 => ?_
            have hjlt : j < l.1 := by simp at hj1; exact hj1
            simp only [List.getElem_map, List.getElem_range, List.getElem_take, σ,
              show j < spec.nP by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j < pVals.length), Option.getD_some]
          have hspTake : SpineFit ρ (rb.paramAs.take l.1) (pVals.take l.1) := by
            have h1 := hfit
            rw [← List.take_append_drop l.1 rb.paramAs, ← List.take_append_drop l.1 pVals] at h1
            exact (spineFit_append_inv (by simp [hpValsLen, rb.hParamAsLen]) h1).1
          have hwdAt : WellDenotedV V (consList (pVals.take l.1) ρ) rb.paramAs[l.1] :=
            hwdP _ (sat_reverse_of_spineFit hspTake)
          unfold WellDenotedV
          rw [WellDenoted_liftN, AnnotValid_liftN, hsh]
          exact (wellDenotedV_fvar_frame_iff_consList hbvP σ ρ).mpr (by rw [hσTake]; exact hwdAt)
        · have hsh : shiftE (spec.nP + k - l.1) 0 (fun i => σ (spec.nP + k - 1 - i)) =
              fun i => σ (l.1 - 1 - i) := by
            funext j; simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega
          have hbvP : Term.bvarsBelow l.1 rb.paramAs[l.1].erase :=
            denoteMeta_bvarsBelow u.mp.base2 hws hlb hdenP
          have hσTake : (List.range l.1).map σ = pVals.take l.1 := by
            refine List.ext_getElem (by simp [hpValsLen]; omega) fun j hj1 hj2 => ?_
            have hjlt : j < l.1 := by simp at hj1; exact hj1
            simp only [List.getElem_map, List.getElem_range, List.getElem_take, σ,
              show j < spec.nP by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : j < pVals.length), Option.getD_some]
          rw [interp_liftN, hsh, interp_fvar_frame_eq_consList hbvP σ ρ, hσTake]
          simp only [σ, hi, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : l.1 < pVals.length), Option.getD_some]
          have hspSplit := hfit
          rw [← List.take_append_drop l.1 rb.paramAs, ← List.take_append_drop l.1 pVals] at hspSplit
          have hdrop := (spineFit_append_inv (by simp [hpValsLen, rb.hParamAsLen]) hspSplit).2
          rw [List.drop_eq_getElem_cons (by rw [rb.hParamAsLen]; exact hi),
              List.drop_eq_getElem_cons (by omega : l.1 < pVals.length)] at hdrop
          exact hdrop.1
      · rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len] at hfv
        have ht : l.1 - spec.nP < w.memberSynTys.length := by
          have h1 := (List.getElem?_eq_some_iff.mp hfv).1
          simp only [holes, Ix.Kernel.targetHoles, List.length_map, List.length_range] at h1
          exact h1
        simp only [holes, Ix.Kernel.targetHoles, List.getElem?_map, List.getElem?_range ht,
          Option.map_some, Option.some.injEq] at hfv
        subst hfv
        have htk : l.1 - spec.nP < k := by dsimp only [k]; rw [← h.memberSynTys_len]; exact ht
        obtain ⟨mem, synTy, abSyn, hmem, hsyn, hnf, _, _, _, hdenSyn, hwdSyn, hmemSyn, _, _⟩ :=
          rb.synOk (l.1 - spec.nP) htk
        have hsynEq : w.memberSynTys.getD (l.1 - spec.nP) default = synTy := by
          simp [List.getD_eq_getElem?_getD, hsyn]
        have hdenLift : denoteMeta u.mp.base2.acval env φ (spec.nP + k) synTy =
            some ((mkPisAV abSyn (.sort (spec.resSort.eval φ))).liftN (spec.nP + k) 0) := by
          have h1 := denoteMeta_weaken_add_acval (d₀ := 0) hacl (spec.nP + k)
            (Expr.WScoped.of_not_hasFvar hnf) (env := env) (φ := φ)
          simpa [Nat.zero_add, hdenSyn] using h1
        refine ⟨(mkPisAV abSyn (.sort (spec.resSort.eval φ))).liftN (spec.nP + k) 0,
          by rw [htyEq, Expr.fvarTypeD, hsynEq]; exact hdenLift, ?_, ?_⟩
        · unfold WellDenotedV
          rw [WellDenoted_liftN, AnnotValid_liftN]
          exact hwdSyn _
        · rw [interp_liftN]
          have hkey : spec.memberNames.getD (l.1 - spec.nP) default = mem.cv.name := by
            simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, hmem]
          simp only [σ, hi, ↓reduceIte, show l.1 < spec.nP + k by omega, hkey]
          have hclM := interp_eq_of_closed (u.mp.base2.cval_closed mem.cv.name φ)
            (fun _ => empty) (shiftE (spec.nP + k) 0 (fun i => σ (spec.nP + k - 1 - i)))
          rw [hclM]
          exact hmemSyn _
    have hEqAbs := defeq_pointwise_of_envModelM u.mp hde hfr₁ hfr₂
      (by simpa [k, UniformBlockSpec.memberNames] using hden₁Abs)
      (by simpa [k, UniformBlockSpec.memberNames] using hden₂Abs)
      (by simpa [k, UniformBlockSpec.memberNames] using hwd₁Abs.mpr hwd₁σ)
      (by simpa [k, UniformBlockSpec.memberNames] using hwd₂Abs.mpr hwd₂σ)
      hctx
    have hEqσ : interp V (fun i => σ (spec.nP - 1 - i)) a₁ = interp V (fun i => σ (spec.nP - 1 - i)) a₂ := by
      have h1 : interp V (fun i => σ (spec.nP + k - 1 - i)) a₁Abs = interp V (fun i => σ (spec.nP - 1 - i)) a₁ := by
        simpa [k, UniformBlockSpec.memberNames] using heq₁Abs
      have h2 : interp V (fun i => σ (spec.nP + k - 1 - i)) a₂Abs = interp V (fun i => σ (spec.nP - 1 - i)) a₂ := by
        simpa [k, UniformBlockSpec.memberNames] using heq₂Abs
      rw [← h1, ← h2]; exact hEqAbs
    rw [interp_fvar_frame_eq_consList hbv₁ σ ρ, hσP] at hEqσ
    rw [interp_fvar_frame_eq_consList hbv₂ σ ρ, hσP] at hEqσ
    exact hEqσ

/-! ### 5.1.6: Frame-separated `mkPisAV` inversion, `instSeq`, and per-class `ClassDatum` -/

/-- Two-frame length-free inversion of `interp V ρ₁ (mkPisAV ab₁ (.sort w₁)) =
interp V ρ₂ (mkPisAV ab₂ (.sort w₂))`. -/
theorem mkPisAV_sort_eq_inv_gen_frames :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {w₁ w₂ : Nat} {ρ₁ ρ₂ : Nat → V},
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ₁ (mkPisAV ab₁ (.sort w₁)) = interp V ρ₂ (mkPisAV ab₂ (.sort w₂)) →
      (∀ xs : List V, SpineFit ρ₁ (ab₁.map (·.2.2)) xs ↔ SpineFit ρ₂ (ab₂.map (·.2.2)) xs) ∧
      (∀ xs : List V, SpineFit ρ₁ (ab₁.map (·.2.2)) xs →
        ab₁.length = ab₂.length ∧ w₁ = w₂)
  | [], [], w₁, w₂, _, _, _, _, h => by
    refine ⟨fun xs => by cases xs <;> exact Iff.rfl, fun _ _ => ⟨rfl, univ_inj (by simpa [mkPisAV] using h)⟩⟩
  | [], (_, v₂, _) :: _, _, _, _, _, _, hv₂, h => by
    have hv : v₂ ≠ 0 := hv₂ _ (.head _)
    simp only [mkPisAV, interp_sort, interp_pi, piR_pos hv] at h
    exact False.elim (univ_ne_piSet h)
  | (_, v₁, _) :: _, [], _, _, _, _, hv₁, _, h => by
    have hv : v₁ ≠ 0 := hv₁ _ (.head _)
    simp only [mkPisAV, interp_sort, interp_pi, piR_pos hv] at h
    exact False.elim (univ_ne_piSet h.symm)
  | (b₁, v₁, A₁) :: rest₁, (_, v₂, A₂) :: rest₂, w₁, w₂, ρ₁, ρ₂, hv₁, hv₂, h => by
    have h1 : v₁ ≠ 0 := hv₁ _ (.head _)
    have h2 : v₂ ≠ 0 := hv₂ _ (.head _)
    simp only [mkPisAV, interp_pi, piR_pos h1, piR_pos h2] at h
    have hne : ∃ f, f ∈ˢ piSet (interp V ρ₁ A₁)
        (fun x => interp V (cons x ρ₁) (mkPisAV rest₁ (.sort w₁))) := by
      simpa [mkPisAV, interp_pi, piR_pos h1] using
        mkPisAV_sort_inhabited ((b₁, v₁, A₁) :: rest₁) w₁ ρ₁ hv₁
    obtain ⟨hA, hB⟩ := piSet_eq_inv h hne
    have hih : ∀ x, x ∈ˢ interp V ρ₁ A₁ →
        (∀ xs, SpineFit (cons x ρ₁) (rest₁.map (·.2.2)) xs ↔
          SpineFit (cons x ρ₂) (rest₂.map (·.2.2)) xs) ∧
        (∀ xs, SpineFit (cons x ρ₁) (rest₁.map (·.2.2)) xs →
          rest₁.length = rest₂.length ∧ w₁ = w₂) := fun x hx =>
      mkPisAV_sort_eq_inv_gen_frames (fun d hd => hv₁ d (.tail _ hd))
        (fun d hd => hv₂ d (.tail _ hd)) (hB x hx)
    refine ⟨fun xs => ?_, fun xs hxs => ?_⟩
    · cases xs with
      | nil => exact Iff.rfl
      | cons x xs =>
        simp only [List.map_cons, SpineFit]
        constructor
        · rintro ⟨hx, hrest⟩
          exact ⟨hA ▸ hx, (hih x hx).1 xs |>.mp hrest⟩
        · rintro ⟨hx, hrest⟩
          have hx' : x ∈ˢ interp V ρ₁ A₁ := hA.symm ▸ hx
          exact ⟨hx', (hih x hx').1 xs |>.mpr hrest⟩
    · cases xs with
      | nil => exact hxs.elim
      | cons x xs =>
        obtain ⟨hx, hrest⟩ := hxs
        obtain ⟨hlen, hw⟩ := (hih x hx).2 xs hrest
        exact ⟨congrArg Nat.succ hlen, hw⟩

/-- Two-frame prefix peeling of `interp V ρ₁ (mkPisAV ab₁ (.sort w₁)) =
interp V ρ₂ (mkPisAV ab₂ (.sort w₂))`. -/
theorem mkPisAV_sort_eq_inv_take_frames :
    ∀ {n : Nat} {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {w₁ w₂ : Nat} {ρ₁ ρ₂ : Nat → V},
      n ≤ ab₁.length → n ≤ ab₂.length →
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ₁ (mkPisAV ab₁ (.sort w₁)) = interp V ρ₂ (mkPisAV ab₂ (.sort w₂)) →
      (∀ ps : List V,
        SpineFit ρ₁ ((ab₁.take n).map (·.2.2)) ps ↔ SpineFit ρ₂ ((ab₂.take n).map (·.2.2)) ps) ∧
      ∀ ps : List V, SpineFit ρ₁ ((ab₁.take n).map (·.2.2)) ps →
        interp V (consList ps ρ₁) (mkPisAV (ab₁.drop n) (.sort w₁)) =
          interp V (consList ps ρ₂) (mkPisAV (ab₂.drop n) (.sort w₂))
  | 0, _, _, _, _, _, _, _, _, _, _, h => by
    refine ⟨fun ps => by cases ps <;> exact Iff.rfl, fun ps hps => ?_⟩
    cases ps with
    | nil => simpa [consList] using h
    | cons _ _ => exact hps.elim
  | _ + 1, [], _, _, _, _, _, hle₁, _, _, _, _ => by simp at hle₁
  | _ + 1, _ :: _, [], _, _, _, _, _, hle₂, _, _, _ => by simp at hle₂
  | n + 1, (b₁, v₁, A₁) :: rest₁, (_, v₂, A₂) :: rest₂, w₁, w₂, ρ₁, ρ₂, hle₁, hle₂, hv₁, hv₂, h => by
    have h1 : v₁ ≠ 0 := hv₁ _ (.head _)
    have h2 : v₂ ≠ 0 := hv₂ _ (.head _)
    simp only [mkPisAV, interp_pi, piR_pos h1, piR_pos h2] at h
    have hne : ∃ f, f ∈ˢ piSet (interp V ρ₁ A₁)
        (fun x => interp V (cons x ρ₁) (mkPisAV rest₁ (.sort w₁))) := by
      simpa [mkPisAV, interp_pi, piR_pos h1] using
        mkPisAV_sort_inhabited ((b₁, v₁, A₁) :: rest₁) w₁ ρ₁ hv₁
    obtain ⟨hA, hB⟩ := piSet_eq_inv h hne
    have hih : ∀ x, x ∈ˢ interp V ρ₁ A₁ →
        (∀ ps, SpineFit (cons x ρ₁) ((rest₁.take n).map (·.2.2)) ps ↔
          SpineFit (cons x ρ₂) ((rest₂.take n).map (·.2.2)) ps) ∧
        ∀ ps, SpineFit (cons x ρ₁) ((rest₁.take n).map (·.2.2)) ps →
          interp V (consList ps (cons x ρ₁)) (mkPisAV (rest₁.drop n) (.sort w₁)) =
            interp V (consList ps (cons x ρ₂)) (mkPisAV (rest₂.drop n) (.sort w₂)) := fun x hx =>
      mkPisAV_sort_eq_inv_take_frames (by simpa using hle₁) (by simpa using hle₂)
        (fun d hd => hv₁ d (.tail _ hd)) (fun d hd => hv₂ d (.tail _ hd)) (hB x hx)
    refine ⟨fun ps => ?_, fun ps hps => ?_⟩
    · cases ps with
      | nil => exact Iff.rfl
      | cons x ps =>
        simp only [List.take_succ_cons, List.map_cons, SpineFit]
        constructor
        · rintro ⟨hx, hrest⟩
          exact ⟨hA ▸ hx, (hih x hx).1 ps |>.mp hrest⟩
        · rintro ⟨hx, hrest⟩
          have hx' : x ∈ˢ interp V ρ₁ A₁ := hA.symm ▸ hx
          exact ⟨hx', (hih x hx').1 ps |>.mpr hrest⟩
    · cases ps with
      | nil => exact hps.elim
      | cons x ps =>
        obtain ⟨hx, hrest⟩ := hps
        simpa [consList] using (hih x hx).2 ps hrest

/-- Frame independence of `D.params ψ` and `D.ids mc ψ` for any recorded `LfpDatum`. -/
theorem lfp_closed_params_ids {env : Env md} (m : EnvModel V env)
    {D : LfpDatum V md} (hReads : LfpReads m.acval env D) (hClause : LfpClause m.acval D)
    {mc : Nat} (hmc : mc < D.k) (ψ : LevelParam → Nat) :
    (∀ (σ₁ σ₂ : Nat → V) (ps : List V),
      SpineFit σ₁ (D.params ψ) ps ↔ SpineFit σ₂ (D.params ψ) ps) ∧
    (∀ (σ₁ σ₂ : Nat → V) (ps : List V), SpineFit σ₁ (D.params ψ) ps →
      ∀ is : List V,
        SpineFit (consList ps σ₁) (D.ids mc ψ) is ↔
          SpineFit (consList ps σ₂) (D.ids mc ψ) is) := by
  obtain ⟨cv, caps, hfm, hψ⟩ := hReads mc hmc
  obtain ⟨ta, ab, hta, htaEq, habMap, habPos, _⟩ := hψ ψ
  have hwf := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfm)
  have hcl : Term.Closed ta.erase :=
    denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hwf.1) hwf.2.2.2.1 hta
  have habLen : ab.length = (D.params ψ).length + (D.ids mc ψ).length := by
    have h1 : (ab.map (·.2.2)).length = (D.pars mc ψ ++ D.ids mc ψ).length :=
      congrArg List.length habMap
    simp only [List.length_map, List.length_append, hClause.parsLen mc hmc ψ] at h1
    exact h1
  have hTakeMap : (ab.take (D.params ψ).length).map (·.2.2) = D.pars mc ψ := by
    rw [List.map_take, habMap,
      List.take_append_of_le_length (by rw [hClause.parsLen mc hmc ψ]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [hClause.parsLen mc hmc ψ]; exact Nat.le_refl _)]
  have hDropMap : (ab.drop (D.params ψ).length).map (·.2.2) = D.ids mc ψ := by
    rw [List.map_drop, habMap,
      List.drop_append_of_le_length (by rw [hClause.parsLen mc hmc ψ]; exact Nat.le_refl _)]
    simp [hClause.parsLen mc hmc ψ]
  have hEqF : ∀ (σ₁ σ₂ : Nat → V),
      interp V σ₁ (mkPisAV ab (.sort (D.w ψ))) = interp V σ₂ (mkPisAV ab (.sort (D.w ψ))) := by
    intro σ₁ σ₂
    rw [← htaEq σ₁, ← htaEq σ₂]
    exact interp_eq_of_closed hcl σ₁ σ₂
  have hParIff : ∀ (σ : Nat → V) (ps : List V),
      SpineFit σ (D.pars mc ψ) ps ↔ SpineFit σ (D.params ψ) ps := by
    intro σ ps
    constructor
    · intro hps
      have hsat := hClause.parsSatInv mc hmc ψ _ (sat_reverse_of_spineFit hps)
      exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hps, hClause.parsLen mc hmc ψ]) hsat
    · intro hps
      have hsat := hClause.parsSat mc hmc ψ _ (sat_reverse_of_spineFit hps)
      exact spineFit_of_sat_reverse (by rw [SpineFit.length_eq hps, ← hClause.parsLen mc hmc ψ]) hsat
  refine ⟨fun σ₁ σ₂ ps => ?_, fun σ₁ σ₂ ps hps is => ?_⟩
  · have htk := (mkPisAV_sort_eq_inv_take_frames (n := (D.params ψ).length) (by omega) (by omega)
      habPos habPos (hEqF σ₁ σ₂)).1 ps
    rw [hTakeMap] at htk
    exact (hParIff σ₁ ps).symm.trans (htk.trans (hParIff σ₂ ps))
  · have hpsPar : SpineFit σ₁ ((ab.take (D.params ψ).length).map (·.2.2)) ps := by
      rw [hTakeMap]; exact (hParIff σ₁ ps).mpr hps
    have hdrop := (mkPisAV_sort_eq_inv_take_frames (n := (D.params ψ).length) (by omega) (by omega)
      habPos habPos (hEqF σ₁ σ₂)).2 ps hpsPar
    have hgen := (mkPisAV_sort_eq_inv_gen_frames
      (fun d hd => habPos d (List.mem_of_mem_drop hd))
      (fun d hd => habPos d (List.mem_of_mem_drop hd)) hdrop).1 is
    rwa [hDropMap] at hgen

omit [SetTheory V] in
/-- If `e.stripPis (args.length + k) = some (bs, res)`, then `uInstPisWith args e` succeeds. -/
theorem uInstPisWith_exists_of_stripPis :
    ∀ (args : List (Expr md)) {k : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {res : Expr md},
      e.stripPis (args.length + k) = some (bs, res) →
      ∃ instTy : Expr md, uInstPisWith args e = some instTy
  | [], _, e, _, _, _ => ⟨e, rfl⟩
  | a :: rest, k, .forallE _ bd _, _, _, h => by
    simp only [List.length_cons, Nat.succ_add, Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs0, res0⟩, h0, _⟩ := h
    have hinst := stripPis_instantiate1_exact (k := 0) (v := a) h0
    exact uInstPisWith_exists_of_stripPis rest hinst
  | _ :: rest, k, .bvar _, _, _, h | _ :: rest, k, .fvar _ _, _, _, h | _ :: rest, k, .sort _, _, _, h
  | _ :: rest, k, .const _ _, _, _, h | _ :: rest, k, .app _ _, _, _, h | _ :: rest, k, .lam _ _ _, _, _, h
  | _ :: rest, k, .letE _ _ _ _, _, _, h | _ :: rest, k, .lit _, _, _, h | _ :: rest, k, .proj _ _ _, _, _, h => by
    simp only [List.length_cons, Nat.succ_add, Ix.Kernel.Expr.stripPis] at h
    exact nomatch h

/-- Semantic datum for a single class `c < w.g.cls.length` (both block members `c < k` and
auxiliary outside container classes `k ≤ c < K`). -/
structure ClassDatum {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ) (c : Nat) where
  ci : TargetMajor md
  hci : w.g.cls[c]? = some ci
  D : LfpDatum V md
  hDin : D ∈ u.lfpBlocks
  hClause : LfpClause u.mp.base2.acval D
  hStored : LfpStored env D
  hReads : LfpReads u.mp.base2.acval env D
  hCtorReads : LfpCtorReads u.mp.base2.acval env D
  hOwn : LfpOwn env D
  hDlen : D.names.length = D.k
  hDwid : D.N = D.k
  mc : Nat
  hmc : mc < D.k
  hInd : D.member mc = ci.ind
  cvC : ConstantVal md
  capsC : IndCaps md
  hFind : env.find? ci.ind = some (.indInfo cvC capsC)
  hLvlsLen : ci.lvls.length = cvC.levelParams.length
  hNParams : ci.nPc = capsC.nparams
  hDsLen : ci.ds.length = ci.nPc
  hDsW : ∀ d ∈ ci.ds, Expr.WScoped spec.nP d ∧ d.looseBVarsBounded 0 = true ∧
    FvarLeavesMatch w.g.params d
  dsAs : List AnnotTerm
  hDsSp : DenoteMetaSpine u.mp.base2.acval env φ spec.nP ci.ds dsAs
  hDsFit : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
    (∀ a ∈ dsAs, WellDenotedV V (consList pVals ρ) a) ∧
    SpineFit ρ (D.params (Level.substFn φ cvC.levelParams ci.lvls))
      (dsAs.map (interp V (consList pVals ρ)))
  formerTy : Expr md
  hFormerTy : w.g.formerTys[c]? = some formerTy
  instTy : Expr md
  hInstTy : uInstPisWith ci.ds formerTy = some instTy
  hInstTyW : Expr.WScoped spec.nP instTy
  hInstTyLb : instTy.looseBVarsBounded 0 = true
  idxBs : List (Nat × Nat × AnnotTerm)
  hIdxLen : idxBs.length = ci.nIdx
  hInstDen : denoteMeta u.mp.base2.acval env φ spec.nP instTy =
    some (mkPisAV idxBs (.sort (spec.resSort.eval φ)))
  hIdxOk : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
    let ψ := Level.substFn φ cvC.levelParams ci.lvls
    let psC := dsAs.map (interp V (consList pVals ρ))
    WellDenotedV V (consList pVals ρ) (mkPisAV idxBs (.sort (spec.resSort.eval φ))) ∧
    (∀ is : List V,
      SpineFit (consList pVals ρ) (idxBs.map (·.2.2)) is ↔
        SpineFit (consList psC ρ) (D.ids mc ψ) is) ∧
    (∀ is : List V, SpineFit (consList psC ρ) (D.ids mc ψ) is →
      ci.nIdx = (D.ids mc ψ).length ∧
      D.w ψ = spec.resSort.eval φ ∧
      appList (interp V (consList pVals ρ)
        (AnnotTerm.mkAppN (u.mp.base2.acval ci.ind ψ) dsAs)) is =
        app (D.carrier ψ (consList psC ρ) mc) (tupW (D.u mc ψ) is))
  hRoot : c < spec.members.length →
    D = rb.D₀ ∧ mc = c ∧
    Level.substFn φ cvC.levelParams ci.lvls = φ ∧
    (∀ (ρ : Nat → V) (pVals : List V), pVals.length = spec.nP →
      dsAs.map (interp V (consList pVals ρ)) = pVals)
  hAux : spec.members.length ≤ c →
    ci.nIdx = (D.ids mc (Level.substFn φ cvC.levelParams ci.lvls)).length ∧
    D.w (Level.substFn φ cvC.levelParams ci.lvls) = spec.resSort.eval φ
  hCtorsLen : ci.ctors.length = D.nctors mc
  hCtorsAlign : ∀ j, j < ci.ctors.length → ∃ cA,
    ci.ctors[j]? = some cA ∧ cA.1.name = D.ctorName mc j ∧
    env.find? cA.1.name = some (.ctorInfo cA.1 ci.nPc cA.2)
  mSlot : Nat
  hMSlot : Ix.Kernel.ClassRead.motiveSlot ⟨w.g.slots, []⟩ c = some mSlot
  hMSlotLt : mSlot < w.g.slots.length
  hDCanon : u.lfpBlocks.find? (fun D' => D'.names == capsC.all) = some D

/-- Construct `ClassDatum` for root member classes `c < spec.members.length`. -/
theorem classDatum_root_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c : Nat} (hck : c < spec.members.length) :
    Nonempty (ClassDatum u h φ rb c) := by
  let m := u.mp.base2
  obtain ⟨mSlot, hMSlot, hMSlotLt, _⟩ := h.motive_slots c (Nat.lt_of_lt_of_le hck h.g_cls_ge)
  obtain ⟨mem, synTy, ci, hmem, hsyn, hci, _, hind, hlvls, hds, hnPc, hnIdx, hctors, hFT⟩ :=
    h.member_classes c hck
  obtain ⟨mem', hmem', _, hall, hnP, hcapsCtors, hFind, hCtorsFind⟩ := h.members_stored c hck
  rw [hmem] at hmem'; cases hmem'
  obtain ⟨mem2, synTy2, abSyn, hmem2, hsyn2, hnfSyn, hlbSyn, habSynLen, habSynPos,
    hsynDen, hsynWd, _, hTakeEq, hDropEq⟩ := rb.synOk c hck
  rw [hmem] at hmem2; cases hmem2
  rw [hsyn] at hsyn2; cases hsyn2
  obtain ⟨mem3, synTy3, bs3, s3, hmem3, hsyn3, hstrip3, _, _⟩ := h.member_syn_ok c hck
  rw [hmem] at hmem3; cases hmem3
  rw [hsyn] at hsyn3; cases hsyn3
  have hcK : c < rb.D₀.k := by rw [rb.hK]; exact hck
  have hDlen : rb.D₀.names.length = rb.D₀.k := u.lfpCover.len rb.D₀ rb.hD₀in
  have hIndD : rb.D₀.member c = ci.ind := by
    rw [hind]
    show rb.D₀.names.getD c default = mem.cv.name
    rw [rb.hNames]
    simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, hmem]
  have hMemLps : mem.cv.levelParams = spec.lps :=
    h.member_lps mem (List.mem_of_getElem? hmem)
  have hψEq : Level.substFn φ mem.cv.levelParams ci.lvls = φ := by
    rw [hMemLps, hlvls]
    exact Ix.Kernel.Level.substFn_param_self φ spec.lps
  have hDsLen : ci.ds.length = ci.nPc := by rw [hds, hnPc, h.g_params_len]
  have hDsW : ∀ d ∈ ci.ds, Expr.WScoped spec.nP d ∧ d.looseBVarsBounded 0 = true ∧
      FvarLeavesMatch w.g.params d := by
    intro d hd
    rw [hds] at hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    have hiN : i < spec.nP := by rw [← h.g_params_len]; exact hi
    have hpA : rb.paramAs[i]? = some (rb.paramAs[i]'(by rw [rb.hParamAsLen]; exact hiN)) :=
      List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hiN)
    obtain ⟨⟨dom, hfvEq⟩, hws, _, hfm, _, _⟩ :=
      rb.hParamsFvs i w.g.params[i] _ (List.getElem?_eq_getElem hi) hpA
    have hdomEq : w.g.params[i].fvarTypeD = dom := by rw [hfvEq]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hfvEq]; simp [Expr.WScoped, hiN, hdomEq ▸ hws]
    · rw [hfvEq]; rfl
    · intro l hl
      rw [hfvEq] at hl
      simp only [Expr.fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl'
      · exact ⟨w.g.params[i], List.getElem?_eq_getElem hi, by rw [hfvEq]; rfl⟩
      · exact hfm l (by rw [hdomEq]; exact hl')
  let dsAs : List AnnotTerm := (List.range spec.nP).map fun i => .bvar (spec.nP - 1 - i)
  have hDsSp : DenoteMetaSpine m.acval env φ spec.nP ci.ds dsAs := by
    rw [hds]
    have hgo : ∀ (k : Nat), k ≤ spec.nP →
        DenoteMetaSpine m.acval env φ spec.nP (w.g.params.drop (spec.nP - k))
          (((List.range spec.nP).drop (spec.nP - k)).map fun i => AnnotTerm.bvar (spec.nP - 1 - i)) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_of_length_le (by rw [h.g_params_len]; exact Nat.le_refl _),
            List.drop_of_length_le (by simp)]
        exact .nil
      | succ k ih =>
        intro hle
        have hidx : spec.nP - (k + 1) < spec.nP := by omega
        have hfvGet : w.g.params[spec.nP - (k + 1)]? = some (w.g.params[spec.nP - (k + 1)]'(by rw [h.g_params_len]; exact hidx)) :=
          List.getElem?_eq_getElem (by rw [h.g_params_len]; exact hidx)
        have hpA : rb.paramAs[spec.nP - (k + 1)]? = some (rb.paramAs[spec.nP - (k + 1)]'(by rw [rb.hParamAsLen]; exact hidx)) :=
          List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hidx)
        obtain ⟨⟨dom, hfvEq⟩, _, _, _, _, _⟩ := rb.hParamsFvs _ _ _ hfvGet hpA
        have hdropR : (List.range spec.nP).drop (spec.nP - (k + 1)) =
            (spec.nP - (k + 1)) :: (List.range spec.nP).drop (spec.nP - (k + 1) + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [List.length_range]; exact hidx), List.getElem_range]
        rw [List.drop_eq_getElem_cons (by rw [h.g_params_len]; exact hidx), hdropR, List.map_cons]
        refine .cons ?_ ?_
        · rw [hfvEq]; simp [denoteMeta]
        · have hsub : spec.nP - (k + 1) + 1 = spec.nP - k := by omega
          rw [hsub]; exact ih (by omega)
    simpa using hgo spec.nP (Nat.le_refl _)
  have hDsEval : ∀ (ρ : Nat → V) (pVals : List V), pVals.length = spec.nP →
      dsAs.map (interp V (consList pVals ρ)) = pVals := by
    intro ρ pVals hpLen
    refine List.ext_getElem (by simp [dsAs, hpLen]) fun i hi1 hi2 => ?_
    have hiN : i < spec.nP := by simp [dsAs] at hi1; exact hi1
    simp only [dsAs, List.getElem_map, List.getElem_range, interp_bvar]
    rw [← hpLen]
    exact consList_getElem pVals ρ i hi2
  have hDsFit : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      (∀ a ∈ dsAs, WellDenotedV V (consList pVals ρ) a) ∧
      SpineFit ρ (rb.D₀.params (Level.substFn φ mem.cv.levelParams ci.lvls))
        (dsAs.map (interp V (consList pVals ρ))) := by
    intro ρ pVals hfit
    have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      unfold WellDenotedV; simp
    · rw [hψEq, hDsEval ρ pVals hpLen]
      exact (rb.hParamFit ρ pVals).mp hfit
  obtain ⟨instTy, hInstTy⟩ := uInstPisWith_exists_of_stripPis
    ci.ds (k := mem.nIdx) (by rw [hDsLen, hnPc]; exact hstrip3)
  have hInstTyW : Expr.WScoped spec.nP instTy := by
    have hfr := uInstPisWith_frame (d := spec.nP) ci.ds hInstTy
      ⟨Expr.WScoped.of_not_hasFvar hnfSyn, hlbSyn, fun l hl => by
        rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfSyn] at hl; exact nomatch hl⟩
      (fun a ha => ⟨(hDsW a ha).1, (hDsW a ha).2.1,
        fvarLeavesMatch_leavesBounded (fun i fv hfv => by
          have hi : i < spec.nP := by rw [← h.g_params_len]; exact (List.getElem?_eq_some_iff.mp hfv).1
          exact (rb.hParamsFvs i fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi))).2.2.1)
          (hDsW a ha).2.2⟩)
    exact hfr.1
  have hInstTyLb : instTy.looseBVarsBounded 0 = true :=
    uInstPisWith_looseBVarsBounded ci.ds (fun a ha => (hDsW a ha).2.1) hlbSyn hInstTy
  have hdenInst0 : denoteMeta m.acval env φ spec.nP instTy =
      some (Ix.Kernel.Model.AnnotTerm.instSeq dsAs (dsAs.length - 1)
        (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ)))) := by
    have hsynD : denoteMeta m.acval env φ spec.nP synTy =
        some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) :=
      denoteMeta_depth_of_closed m.acval_closed hnfSyn
        (fun k => denoteMeta_closed m.acval_erase m.cval_closed hnfSyn hlbSyn hsynDen 1 k)
        hsynDen spec.nP
    obtain ⟨dsPis, hinstAt⟩ := uInstPisWith_eq_instPisAt ci.ds hInstTy
    obtain ⟨restA, hrestDen, hpeel⟩ :=
      Rules.denoteMeta_instPisAt_peel m.acval_closed (acval_inst_self_of m) ci.ds hinstAt
        (Expr.WScoped.of_not_hasFvar hnfSyn)
        (fun a ha => ⟨(hDsW a ha).1, (hDsW a ha).2.1⟩)
        hsynD hDsSp
    have hsplit : abSyn = abSyn.take spec.nP ++ abSyn.drop spec.nP :=
      (List.take_append_drop _ _).symm
    have htele : PiTeleAV spec.nP (mkPisAV abSyn (.sort (spec.resSort.eval φ)))
        (((abSyn.take spec.nP).map (·.2.2)).reverse)
        (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
      have h1 := piTeleAV_mkPisAV (abSyn.take spec.nP)
        (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ)))
      rw [← mkPisAV_append, ← hsplit, List.length_take, habSynLen,
        show min spec.nP (spec.nP + mem.nIdx) = spec.nP by omega] at h1
      exact h1
    have hdsLen : dsAs.length = spec.nP := by simp [dsAs]
    have hpeel' := peelPis_of_piTeleAV spec.nP htele hdsLen
    rw [hpeel] at hpeel'
    have hrestEq : restA = Ix.Kernel.Model.AnnotTerm.instSeq dsAs (dsAs.length - 1)
        (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
      rw [hdsLen]
      exact Option.some.inj hpeel'
    rw [← hrestEq]; exact hrestDen
  let idxBs : List (Nat × Nat × AnnotTerm) :=
    (abSyn.drop spec.nP).zipIdx.map fun p =>
      (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq dsAs (dsAs.length - 1 + p.2) p.1.2.2)
  obtain ⟨hIdxLen0, hInstSeqEq, hIdxSpEq⟩ :=
    mkPisAV_instSeq_sort (V := V) dsAs (abSyn.drop spec.nP) (spec.resSort.eval φ)
  have hIdxLen : idxBs.length = ci.nIdx := by
    dsimp only [idxBs]; rw [hIdxLen0, List.length_drop, habSynLen, hnIdx]; omega
  have hInstDen : denoteMeta m.acval env φ spec.nP instTy =
      some (mkPisAV idxBs (.sort (spec.resSort.eval φ))) := by
    rw [hdenInst0, hInstSeqEq]
  have hIdxOk : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      let ψ := Level.substFn φ mem.cv.levelParams ci.lvls
      let psC := dsAs.map (interp V (consList pVals ρ))
      WellDenotedV V (consList pVals ρ) (mkPisAV idxBs (.sort (spec.resSort.eval φ))) ∧
      (∀ is : List V,
        SpineFit (consList pVals ρ) (idxBs.map (·.2.2)) is ↔
          SpineFit (consList psC ρ) (rb.D₀.ids c ψ) is) ∧
      (∀ is : List V, SpineFit (consList psC ρ) (rb.D₀.ids c ψ) is →
        ci.nIdx = (rb.D₀.ids c ψ).length ∧
        rb.D₀.w ψ = spec.resSort.eval φ ∧
        appList (interp V (consList pVals ρ)
          (AnnotTerm.mkAppN (m.acval ci.ind ψ) dsAs)) is =
          app (rb.D₀.carrier ψ (consList psC ρ) c) (tupW (rb.D₀.u c ψ) is)) := by
    intro ρ pVals hfit
    dsimp only
    have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
    have hpsC : dsAs.map (interp V (consList pVals ρ)) = pVals := hDsEval ρ pVals hpLen
    have hDfit : SpineFit ρ (rb.D₀.params φ) pVals := (rb.hParamFit ρ pVals).mp hfit
    have hDfit' : SpineFit (consList pVals ρ) (rb.D₀.params φ) pVals :=
      ((lfp_closed_params_ids m rb.hReads₀ rb.hClause₀ hcK φ).1 ρ (consList pVals ρ) pVals).mp hDfit
    have hSynTake : SpineFit (consList pVals ρ) ((abSyn.take spec.nP).map (·.2.2)) pVals :=
      (hTakeEq (consList pVals ρ) pVals).mpr hDfit'
    have hWdDrop : WellDenotedV V (chain V (consList pVals ρ) dsAs)
        (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
      rw [chain_eq_consList, hpsC]
      have h1 := wellDenotedV_mkPisAV_drop (as := pVals) (by rw [hpLen, habSynLen]; omega)
        (hsynWd (consList pVals ρ)) (by rw [hpLen]; exact hSynTake)
      rwa [hpLen] at h1
    have hWdIdx : WellDenotedV V (consList pVals ρ) (mkPisAV idxBs (.sort (spec.resSort.eval φ))) := by
      rw [← hInstSeqEq]
      exact wellDenotedV_instSeq dsAs (hDsFit ρ pVals hfit).1 hWdDrop
    refine ⟨hWdIdx, fun is => ?_, fun is his => ?_⟩
    · rw [hIdxSpEq (consList pVals ρ) is, hpsC, hψEq]
      refine (hDropEq (consList pVals ρ) pVals hDfit').1 is |>.trans ?_
      exact (lfp_closed_params_ids m rb.hReads₀ rb.hClause₀ hcK φ).2 (consList pVals ρ) ρ pVals hDfit' is
    · rw [hψEq, hpsC] at his ⊢
      obtain ⟨hnI, hwEq⟩ := (hDropEq ρ pVals hDfit).2 is his
      refine ⟨hnIdx.trans hnI, hwEq, ?_⟩
      rw [interp_mkAppN,
        ← List.foldl_map (f := interp V (consList pVals ρ)) (g := app), hpsC]
      show is.foldl app (pVals.foldl app (interp V (consList pVals ρ) (m.acval ci.ind φ))) = _
      rw [← List.foldl_append,
        interp_eq_of_closed (m.cval_closed ci.ind φ) (consList pVals ρ) ρ, ← hIndD]
      exact rb.hClause₀.leaf c hcK φ ρ pVals is hDfit his
  have hCaps := rb.hOwn₀.capsCtors c hcK mem.cv mem.caps ((hIndD.trans hind).symm ▸ hFind)
  have hCtorsLen : ci.ctors.length = rb.D₀.nctors c := by
    rw [hctors, List.length_map, ← List.length_map (f := fun x : UniformCtorSpec md => x.cv.name),
        ← hcapsCtors, hCaps.1]
  have hCtorsAlign : ∀ j, j < ci.ctors.length → ∃ cA,
      ci.ctors[j]? = some cA ∧ cA.1.name = rb.D₀.ctorName c j ∧
      env.find? cA.1.name = some (.ctorInfo cA.1 ci.nPc cA.2) := by
    intro j hj
    have hjM : j < mem.ctors.length := by rw [hctors, List.length_map] at hj; exact hj
    refine ⟨(mem.ctors[j].cv, mem.ctors[j].nF), ?_, ?_, ?_⟩
    · rw [hctors, List.getElem?_map, List.getElem?_eq_getElem hjM]; rfl
    · have h1 := hCaps.2.1 j (hCtorsLen ▸ hj)
      rw [hcapsCtors, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hjM] at h1
      exact h1
    · rw [hnPc]; exact hCtorsFind mem.ctors[j] (List.getElem_mem hjM)
  exact ⟨⟨ci, hci, rb.D₀, rb.hD₀in, rb.hClause₀, rb.hStored₀, rb.hReads₀, rb.hCtorReads₀,
    rb.hOwn₀, hDlen, rb.hN, c, hcK, hIndD, mem.cv, mem.caps, hind.symm ▸ hFind,
    by rw [hMemLps, hlvls, List.length_map], hnPc.trans hnP.symm, hDsLen, hDsW, dsAs, hDsSp,
    hDsFit, synTy, hFT, instTy, hInstTy, hInstTyW, hInstTyLb, idxBs, hIdxLen, hInstDen, hIdxOk,
    fun _ => ⟨rfl, rfl, hψEq, hDsEval⟩, fun hge => absurd hck (Nat.not_lt.mpr hge),
    hCtorsLen, hCtorsAlign, mSlot, hMSlot, hMSlotLt, hall.symm ▸ rb.hD₀Canon⟩⟩

/-! ### 5.1.7: `denoteMeta_uReplaceFVars_wd_interp`, canonical crest equality, and `CtorDatum` -/


/-- Full reading, `WellDenotedV`, and `interp` transport across `uReplaceFVars` +
`instantiateLevelParams`. Allows `f i = none` (identity on `i < d`) as well as `f i = some r`. -/
theorem denoteMeta_uReplaceFVars_wd_interp {μ : CheckMode} {env : Env md}
    (mp : EnvModelM V μ env) {φ : LevelParam → Nat}
    {lps : List LevelParam} {us : List Level}
    (e : Expr md) (M d : Nat) (f : Nat → Option (Expr md)) (ra : Nat → AnnotTerm)
    (ea : AnnotTerm)
    (hfv : ∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M)
    (hf : ∀ i, i < M →
      (f i = none ∧ i < d ∧ ra i = .bvar (d - 1 - i)) ∨
      (∃ r, f i = some r ∧ Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta mp.base2.acval env φ d r = some (ra i)))
    (hfall : ∀ i r, f i = some r → r.looseBVarsBounded 0 = true)
    (hA : denoteMeta mp.base2.acval env (Level.substFn φ lps us) M e = some ea) :
    ∃ eb : AnnotTerm,
      denoteMeta mp.base2.acval env φ d (uReplaceFVars f (e.instantiateLevelParams lps us)) = some eb ∧
      ∀ (σ_A σ_B : Nat → V),
        (∀ i, i < M → WellDenotedV V σ_B (ra i) ∧ σ_A (M - 1 - i) = interp V σ_B (ra i)) →
        (WellDenotedV V σ_B eb ↔ WellDenotedV V σ_A ea) ∧
        interp V σ_B eb = interp V σ_A ea := by
  let m := mp.base2
  match e with
  | .bvar _ | .letE _ _ _ _ =>
    rw [denoteMeta.eq_def] at hA; exact nomatch hA
  | .sort u =>
    simp only [denoteMeta, Option.some.injEq] at hA
    subst hA
    refine ⟨.sort ((u.subst lps us).eval φ), by simp [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta],
      fun _ _ _ => ⟨by simp [WellDenotedV, Level.eval_subst], by simp [interp_sort, Level.eval_subst]⟩⟩
  | .const n vs =>
    have hA' : denoteMeta m.acval env φ M ((Expr.const n vs).instantiateLevelParams lps us) = some ea := by
      rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ M (.const n vs)]; exact hA
    have hB : denoteMeta m.acval env φ d (uReplaceFVars f ((Expr.const n vs).instantiateLevelParams lps us)) = some ea := by
      simpa [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta] using hA'
    have h0 : denoteMeta m.acval env φ 0 ((Expr.const n vs).instantiateLevelParams lps us) = some ea := by
      simpa [Expr.instantiateLevelParams, denoteMeta] using hA'
    have hcl : Term.Closed ea.erase :=
      denoteMeta_bvarsBelow m (by simp [Expr.instantiateLevelParams, Expr.WScoped]) rfl h0
    have hnb : NoBVar (fun _ => True) ea := NoBVar_of_bvarsBelow hcl (fun _ _ => Nat.zero_le _)
    refine ⟨ea, hB, fun σ_A σ_B _ => ⟨?_, interp_eq_of_closed hcl σ_B σ_A⟩⟩
    unfold WellDenotedV
    rw [WellDenoted_congr_noBVar ea hnb (fun _ h => absurd trivial h),
        AnnotValid_congr_noBVar ea hnb (fun _ h => absurd trivial h)]
  | .lit l =>
    have hA' : denoteMeta m.acval env φ M ((Expr.lit l).instantiateLevelParams lps us) = some ea := by
      rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ M (.lit l)]; exact hA
    have hB : denoteMeta m.acval env φ d (uReplaceFVars f ((Expr.lit l).instantiateLevelParams lps us)) = some ea := by
      cases l <;> simpa [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta] using hA'
    have h0 : denoteMeta m.acval env φ 0 (.lit l) = some ea := by
      cases l <;> simpa [Expr.instantiateLevelParams, denoteMeta] using hA'
    have hcl : Term.Closed ea.erase :=
      denoteMeta_bvarsBelow m (by simp [Expr.WScoped]) rfl h0
    have hnb : NoBVar (fun _ => True) ea := NoBVar_of_bvarsBelow hcl (fun _ _ => Nat.zero_le _)
    refine ⟨ea, hB, fun σ_A σ_B _ => ⟨?_, interp_eq_of_closed hcl σ_B σ_A⟩⟩
    unfold WellDenotedV
    rw [WellDenoted_congr_noBVar ea hnb (fun _ h => absurd trivial h),
        AnnotValid_congr_noBVar ea hnb (fun _ h => absurd trivial h)]
  | .fvar i ty =>
    simp only [denoteMeta, Option.some.injEq] at hA
    subst hA
    have hi : i < M := hfv i ty (by simp [Expr.fvarLeaves])
    rcases hf i hi with ⟨hfn, hid, hra⟩ | ⟨r, hfi, _, _, hden⟩
    · refine ⟨ra i, by simp [Expr.instantiateLevelParams, uReplaceFVars, hfn, hra, denoteMeta],
        fun σ_A σ_B hσ => ?_⟩
      refine ⟨⟨fun _ => by unfold WellDenotedV; simp, fun _ => (hσ i hi).1⟩, ?_⟩
      rw [interp_bvar, (hσ i hi).2]
    · refine ⟨ra i, by simp [Expr.instantiateLevelParams, uReplaceFVars, hfi, hden],
        fun σ_A σ_B hσ => ?_⟩
      refine ⟨⟨fun _ => by unfold WellDenotedV; simp, fun _ => (hσ i hi).1⟩, ?_⟩
      rw [interp_bvar, (hσ i hi).2]
  | .app fn arg =>
    obtain ⟨fa, aa, hfa, haa, rfl⟩ := denoteMeta_app_inv hA
    obtain ⟨fb, hfb, ihf⟩ := denoteMeta_uReplaceFVars_wd_interp mp fn M d f ra fa
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall hfa
    obtain ⟨ab, hab, iha⟩ := denoteMeta_uReplaceFVars_wd_interp mp arg M d f ra aa
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall haa
    refine ⟨.app fb ab,
      by simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, hfb, hab]; rfl,
      fun σ_A σ_B hσ => ?_⟩
    obtain ⟨hwf, heqf⟩ := ihf σ_A σ_B hσ
    obtain ⟨hwa, heqa⟩ := iha σ_A σ_B hσ
    refine ⟨?_, by simp only [interp_app, heqf, heqa]⟩
    simp only [WellDenotedV, WellDenoted_app, AnnotValid_app, heqf, heqa]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨⟨(hwf.mp ⟨h1, h4⟩).1, (hwa.mp ⟨h2, h5⟩).1, h3⟩,
            (hwf.mp ⟨h1, h4⟩).2, (hwa.mp ⟨h2, h5⟩).2⟩,
           fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨⟨(hwf.mpr ⟨h1, h4⟩).1, (hwa.mpr ⟨h2, h5⟩).1, h3⟩,
            (hwf.mpr ⟨h1, h4⟩).2, (hwa.mpr ⟨h2, h5⟩).2⟩⟩
  | .lam ty b mb =>
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_lam_inv hA
    obtain ⟨tb, htb, iht⟩ := denoteMeta_uReplaceFVars_wd_interp mp ty M d f ra ta
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall hta
    let tyB : Expr md := uReplaceFVars f (ty.instantiateLevelParams lps us)
    let f' : Nat → Option (Expr md) := fun i => if i = M then some (.fvar d (.sort .zero)) else f i
    let ra' : Nat → AnnotTerm := fun i => if i = M then .bvar 0 else (ra i).liftN 1 0
    have hfall' : ∀ i r, f' i = some r → r.looseBVarsBounded 0 = true := by
      intro i r hfi
      by_cases heq : i = M
      · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi; subst hfi; rfl
      · simp only [f', heq, ↓reduceIte] at hfi; exact hfall i r hfi
    have hf' : ∀ i, i < M + 1 →
        (f' i = none ∧ i < d + 1 ∧ ra' i = .bvar (d + 1 - 1 - i)) ∨
        (∃ r, f' i = some r ∧ Expr.WScoped (d + 1) r ∧ r.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ (d + 1) r = some (ra' i)) := by
      intro i hi
      by_cases heq : i = M
      · subst heq
        exact Or.inr ⟨.fvar d (.sort .zero), by simp [f'], by simp [Expr.WScoped], rfl,
          by simp [ra', denoteMeta]⟩
      · rcases hf i (by omega) with ⟨hfn, hid, hra⟩ | ⟨r, hfi, hws, hlb, hden⟩
        · refine Or.inl ⟨by simp [f', heq, hfn], by omega, ?_⟩
          simp only [ra', heq, ↓reduceIte, hra, AnnotTerm.liftN, Nat.not_lt_zero, ↓reduceIte]
          congr 1; omega
        · exact Or.inr ⟨r, by simp [f', heq, hfi], hws.mono (Nat.le_succ d), hlb,
            by simp only [ra', heq, ↓reduceIte]; exact denoteMeta_liftN_of_wscoped hws hden⟩
    have hfvBody : ∀ i t, (i, t) ∈ (b.instantiate1 (.fvar M ty)).fvarLeaves → i < M + 1 := by
      intro i t hm
      rcases Expr.fvarLeaves_instantiate1 b 0 hm with h1 | h1
      · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
      · simp only [Expr.fvarLeaves, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
        · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
    obtain ⟨bb, hbb, ihb⟩ := denoteMeta_uReplaceFVars_wd_interp mp (b.instantiate1 (.fvar M ty))
      (M + 1) (d + 1) f' ra' ba hfvBody hf' hfall' hba
    have hbodyEq : uReplaceFVars f' ((b.instantiate1 (.fvar M ty)).instantiateLevelParams lps us) =
        (uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d (.sort .zero)) 0 := by
      rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1, ← uReplaceFVars_instantiate1 hfall']
      have harg : uReplaceFVars f' (.fvar M (ty.instantiateLevelParams lps us)) = .fvar d (.sort .zero) := by
        simp [uReplaceFVars, f']
      rw [harg]
      congr 1
      refine uReplaceFVars_congr fun i t hm => ?_
      have hi : i < M := fvarLeaves_instantiateLevelParams_lt
        (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
      simp [f', Nat.ne_of_lt hi]
    have hbb' : denoteMeta m.acval env φ (d + 1)
        ((uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0) = some bb := by
      rw [hbodyEq] at hbb
      have hpwEq : ExprEqPW
          ((uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d (.sort .zero)) 0)
          ((uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0) :=
        (ExprEqPW.refl _).instantiate1 (show ExprEqPW (.fvar d (.sort .zero)) (.fvar d tyB) from rfl) 0
      exact (denoteMeta_of_exprEqPW hpwEq).symm.trans hbb
    have hpw : Ix.Kernel.Model.pwBit (Level.substFn φ lps us) mb.pw =
        Ix.Kernel.Model.pwBit φ (Ix.Kernel.Level.substPW lps us mb.pw) :=
      (Ix.Kernel.Model.pwBit_substPW φ lps us mb.pw).symm
    refine ⟨.lam (Ix.Kernel.Model.pwBit φ (Ix.Kernel.Level.substPW lps us mb.pw)) tb bb,
      by simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, htb, Option.bind_some]; rw [hbb']; rfl,
      fun σ_A σ_B hσ => ?_⟩
    obtain ⟨hwt, heqt⟩ := iht σ_A σ_B hσ
    have ihb' : ∀ x : V, (WellDenotedV V (cons x σ_B) bb ↔ WellDenotedV V (cons x σ_A) ba) ∧
        interp V (cons x σ_B) bb = interp V (cons x σ_A) ba := fun x =>
      ihb (cons x σ_A) (cons x σ_B) fun i hi => by
        by_cases heq : i = M
        · subst heq; exact ⟨by unfold WellDenotedV; simp [ra'], by simp [ra', interp_bvar]⟩
        · simp only [ra', heq, ↓reduceIte]
          obtain ⟨hwi, heqi⟩ := hσ i (by omega)
          refine ⟨?_, ?_⟩
          · unfold WellDenotedV
            rw [WellDenoted_liftN, AnnotValid_liftN, shiftE_succ_cons, shiftE_zero_zero]
            exact hwi
          · rw [show M + 1 - 1 - i = (M - 1 - i) + 1 by omega, cons_succ,
                interp_liftN, shiftE_succ_cons, shiftE_zero_zero]
            exact heqi
    refine ⟨?_, ?_⟩
    · simp only [WellDenotedV, WellDenoted_lam, AnnotValid_lam, hpw, heqt]
      constructor
      · rintro ⟨⟨htw, hbw, B, hB, hz⟩, htv, hbv⟩
        refine ⟨⟨(hwt.mp ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).1,
          B, fun x hx => by rw [← (ihb' x).2]; exact hB x hx, hz⟩,
          (hwt.mp ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).2⟩
      · rintro ⟨⟨htw, hbw, B, hB, hz⟩, htv, hbv⟩
        refine ⟨⟨(hwt.mpr ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).1,
          B, fun x hx => by rw [(ihb' x).2]; exact hB x hx, hz⟩,
          (hwt.mpr ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).2⟩
    · simp only [interp_lam, hpw, heqt]
      exact lamR_congr fun x _ => (ihb' x).2
  | .forallE ty b mb =>
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv hA
    obtain ⟨tb, htb, iht⟩ := denoteMeta_uReplaceFVars_wd_interp mp ty M d f ra ta
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall hta
    let tyB : Expr md := uReplaceFVars f (ty.instantiateLevelParams lps us)
    let f' : Nat → Option (Expr md) := fun i => if i = M then some (.fvar d (.sort .zero)) else f i
    let ra' : Nat → AnnotTerm := fun i => if i = M then .bvar 0 else (ra i).liftN 1 0
    have hfall' : ∀ i r, f' i = some r → r.looseBVarsBounded 0 = true := by
      intro i r hfi
      by_cases heq : i = M
      · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi; subst hfi; rfl
      · simp only [f', heq, ↓reduceIte] at hfi; exact hfall i r hfi
    have hf' : ∀ i, i < M + 1 →
        (f' i = none ∧ i < d + 1 ∧ ra' i = .bvar (d + 1 - 1 - i)) ∨
        (∃ r, f' i = some r ∧ Expr.WScoped (d + 1) r ∧ r.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ (d + 1) r = some (ra' i)) := by
      intro i hi
      by_cases heq : i = M
      · subst heq
        exact Or.inr ⟨.fvar d (.sort .zero), by simp [f'], by simp [Expr.WScoped], rfl,
          by simp [ra', denoteMeta]⟩
      · rcases hf i (by omega) with ⟨hfn, hid, hra⟩ | ⟨r, hfi, hws, hlb, hden⟩
        · refine Or.inl ⟨by simp [f', heq, hfn], by omega, ?_⟩
          simp only [ra', heq, ↓reduceIte, hra, AnnotTerm.liftN, Nat.not_lt_zero, ↓reduceIte]
          congr 1; omega
        · exact Or.inr ⟨r, by simp [f', heq, hfi], hws.mono (Nat.le_succ d), hlb,
            by simp only [ra', heq, ↓reduceIte]; exact denoteMeta_liftN_of_wscoped hws hden⟩
    have hfvBody : ∀ i t, (i, t) ∈ (b.instantiate1 (.fvar M ty)).fvarLeaves → i < M + 1 := by
      intro i t hm
      rcases Expr.fvarLeaves_instantiate1 b 0 hm with h1 | h1
      · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
      · simp only [Expr.fvarLeaves, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
        · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
    obtain ⟨bb, hbb, ihb⟩ := denoteMeta_uReplaceFVars_wd_interp mp (b.instantiate1 (.fvar M ty))
      (M + 1) (d + 1) f' ra' ba hfvBody hf' hfall' hba
    have hbodyEq : uReplaceFVars f' ((b.instantiate1 (.fvar M ty)).instantiateLevelParams lps us) =
        (uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d (.sort .zero)) 0 := by
      rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1, ← uReplaceFVars_instantiate1 hfall']
      have harg : uReplaceFVars f' (.fvar M (ty.instantiateLevelParams lps us)) = .fvar d (.sort .zero) := by
        simp [uReplaceFVars, f']
      rw [harg]
      congr 1
      refine uReplaceFVars_congr fun i t hm => ?_
      have hi : i < M := fvarLeaves_instantiateLevelParams_lt
        (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
      simp [f', Nat.ne_of_lt hi]
    have hbb' : denoteMeta m.acval env φ (d + 1)
        ((uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0) = some bb := by
      rw [hbodyEq] at hbb
      have hpwEq : ExprEqPW
          ((uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d (.sort .zero)) 0)
          ((uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0) :=
        (ExprEqPW.refl _).instantiate1 (show ExprEqPW (.fvar d (.sort .zero)) (.fvar d tyB) from rfl) 0
      exact (denoteMeta_of_exprEqPW hpwEq).symm.trans hbb
    have hpw : Ix.Kernel.Model.pwBit (Level.substFn φ lps us) mb.pw =
        Ix.Kernel.Model.pwBit φ (Ix.Kernel.Level.substPW lps us mb.pw) :=
      (Ix.Kernel.Model.pwBit_substPW φ lps us mb.pw).symm
    refine ⟨.pi 0 (Ix.Kernel.Model.pwBit φ (Ix.Kernel.Level.substPW lps us mb.pw)) tb bb,
      by simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, htb, Option.bind_some]; rw [hbb']; rfl,
      fun σ_A σ_B hσ => ?_⟩
    obtain ⟨hwt, heqt⟩ := iht σ_A σ_B hσ
    have ihb' : ∀ x : V, (WellDenotedV V (cons x σ_B) bb ↔ WellDenotedV V (cons x σ_A) ba) ∧
        interp V (cons x σ_B) bb = interp V (cons x σ_A) ba := fun x =>
      ihb (cons x σ_A) (cons x σ_B) fun i hi => by
        by_cases heq : i = M
        · subst heq; exact ⟨by unfold WellDenotedV; simp [ra'], by simp [ra', interp_bvar]⟩
        · simp only [ra', heq, ↓reduceIte]
          obtain ⟨hwi, heqi⟩ := hσ i (by omega)
          refine ⟨?_, ?_⟩
          · unfold WellDenotedV
            rw [WellDenoted_liftN, AnnotValid_liftN, shiftE_succ_cons, shiftE_zero_zero]
            exact hwi
          · rw [show M + 1 - 1 - i = (M - 1 - i) + 1 by omega, cons_succ,
                interp_liftN, shiftE_succ_cons, shiftE_zero_zero]
            exact heqi
    refine ⟨?_, ?_⟩
    · simp only [WellDenotedV, WellDenoted_pi, AnnotValid_pi, hpw, heqt]
      constructor
      · rintro ⟨⟨htw, hbw⟩, htv, hbv, h0⟩
        refine ⟨⟨(hwt.mp ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).1⟩,
          (hwt.mp ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mp ⟨hbw x hx, hbv x hx⟩).2,
          fun hz x hx => by rw [← (ihb' x).2]; exact h0 hz x hx⟩
      · rintro ⟨⟨htw, hbw⟩, htv, hbv, h0⟩
        refine ⟨⟨(hwt.mpr ⟨htw, htv⟩).1, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).1⟩,
          (hwt.mpr ⟨htw, htv⟩).2, fun x hx => ((ihb' x).1.mpr ⟨hbw x hx, hbv x hx⟩).2,
          fun hz x hx => by rw [(ihb' x).2]; exact h0 hz x hx⟩
    · simp only [interp_pi, hpw, heqt]
      exact piR_congr fun x _ => (ihb' x).2
  | .proj sn idx s =>
    obtain ⟨sa, hsa, hcase⟩ := denoteMeta_proj_inv hA
    obtain ⟨sb, hsb, ihs⟩ := denoteMeta_uReplaceFVars_wd_interp mp s M d f ra sa
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall hsa
    rcases hcase with ⟨entry, hfp, hproj⟩ | ⟨hfp, hproj⟩
    · simp only [projNodeAV?] at hproj
      split at hproj
      · rename_i hle
        simp only [Option.some.injEq] at hproj
        subst hproj
        refine ⟨projAV (idx + entry.off) sb, ?_, fun σ_A σ_B hσ => ?_⟩
        · simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, hsb, hfp,
            projNodeAV?, hle, ↓reduceIte]; rfl
        · exact projAV_wd_interp (ihs σ_A σ_B hσ).1 (ihs σ_A σ_B hσ).2
      · rename_i hgt
        split at hproj
        · rename_i hsome
          simp only [Option.some.injEq] at hproj
          subst hproj
          refine ⟨AnnotTerm.chain (fun n => m.acval (Ix.Kernel.projChainKey sn idx) (fun _ => n)) sb,
            ?_, fun σ_A σ_B hσ => ?_⟩
          · simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, hsb, hfp,
              projNodeAV?, hgt, hsome, ↓reduceIte]; rfl
          · obtain ⟨hws, heqs⟩ := ihs σ_A σ_B hσ
            refine ⟨?_, ?_⟩
            · simp only [WellDenotedV, WellDenoted_chain, AnnotValid_chain]
              have hcm : ∀ ρ n, WellDenotedV V ρ
                  (m.acval (Ix.Kernel.projChainKey sn idx) (fun _ => n)) :=
                fun ρ n => ⟨m.acval_wellDenoted _ _ _, mp.acval_validV _ _ _⟩
              exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ => ⟨⟨fun n => (hcm _ n).1, (hws.mp ⟨h1, h2⟩).1⟩,
                      fun n => (hcm _ n).2, (hws.mp ⟨h1, h2⟩).2⟩,
                     fun ⟨⟨_, h1⟩, _, h2⟩ => ⟨⟨fun n => (hcm _ n).1, (hws.mpr ⟨h1, h2⟩).1⟩,
                      fun n => (hcm _ n).2, (hws.mpr ⟨h1, h2⟩).2⟩⟩
            · simp only [interp_chain, heqs]
              congr 1; funext n
              exact interp_eq_of_closed (m.cval_closed _ _) _ _
        · exact nomatch hproj
    · rcases idx with _ | _ | _
      · simp only [AnnotTerm.projPair?, Option.some.injEq] at hproj
        subst hproj
        refine ⟨.fst sb,
          by simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, hsb, hfp,
            AnnotTerm.projPair?]; rfl,
          fun σ_A σ_B hσ => projAV_wd_interp (k := 0) (ihs σ_A σ_B hσ).1 (ihs σ_A σ_B hσ).2⟩
      · simp only [AnnotTerm.projPair?, Option.some.injEq] at hproj
        subst hproj
        refine ⟨.snd sb,
          by simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta, Bind.bind, hsb, hfp,
            AnnotTerm.projPair?]; rfl,
          fun σ_A σ_B hσ => ?_⟩
        obtain ⟨hws, heqs⟩ := ihs σ_A σ_B hσ
        simp only [WellDenotedV, WellDenoted_snd, AnnotValid_snd, interp_snd, heqs]
        exact ⟨⟨fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hws.mp ⟨hw, hv⟩).1, hsig⟩, (hws.mp ⟨hw, hv⟩).2⟩,
                fun ⟨⟨hw, hsig⟩, hv⟩ => ⟨⟨(hws.mpr ⟨hw, hv⟩).1, hsig⟩, (hws.mpr ⟨hw, hv⟩).2⟩⟩, trivial⟩
      · simp [AnnotTerm.projPair?] at hproj
termination_by e.sizeB
decreasing_by all_goals (simp [Expr.sizeB, Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]; try omega)

omit [SetTheory V] in
theorem uInstPisWith_uReplaceFVars_phs_go :
    ∀ (args : List (Expr md)) {k : Nat} {e e0 : Expr md} {g f : Nat → Option (Expr md)},
      (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < k) →
      (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      (∀ i r, g i = some r → r.looseBVarsBounded 0 = true) →
      (∀ i, i < k → f i = g i) →
      (∀ r, r < args.length → f (k + r) = args[r]?) →
      uInstPisWith ((List.range args.length).map fun r => .fvar (k + r) (.sort .zero)) e = some e0 →
      uInstPisWith args (uReplaceFVars g e) = some (uReplaceFVars f e0)
  | [], k, e, e0, g, f, hfv, _, _, hfg, _, h => by
    simp only [List.length_nil, List.range_zero, List.map_nil, uInstPisWith, Option.some.injEq] at h ⊢
    subst h
    exact uReplaceFVars_congr fun i ty hm => (hfg i (hfv i ty hm)).symm
  | a :: rest, k, e, e0, g, f, hfv, haLb, hgLb, hfg, hfr, h => by
    have hrange : (List.range (a :: rest).length).map (fun r => Expr.fvar (md := md) (k + r) (.sort .zero)) =
        .fvar k (.sort .zero) :: (List.range rest.length).map (fun r => Expr.fvar (md := md) (k + 1 + r) (.sort .zero)) := by
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply]
      congr 1; omega
    cases e with
    | forallE dom bd mb =>
      rw [hrange] at h
      simp only [uReplaceFVars, uInstPisWith] at h ⊢
      let g' : Nat → Option (Expr md) := fun i => if i = k then some a else g i
      have hg'Lb : ∀ i r, g' i = some r → r.looseBVarsBounded 0 = true := by
        intro i r hgi
        by_cases hi : i = k
        · simp only [g', hi, ↓reduceIte, Option.some.injEq] at hgi; subst hgi; exact haLb a (.head _)
        · simp only [g', hi, ↓reduceIte] at hgi; exact hgLb i r hgi
      have hbdInst : uReplaceFVars g' (bd.instantiate1 (.fvar k (.sort .zero))) =
          (uReplaceFVars g bd).instantiate1 a := by
        rw [← uReplaceFVars_instantiate1 hg'Lb]
        have harg : uReplaceFVars g' (.fvar k (.sort .zero)) = a := by simp [uReplaceFVars, g']
        rw [harg]
        congr 1
        refine uReplaceFVars_congr fun i ty hm => ?_
        have hi : i < k := hfv i ty (by simp [Expr.fvarLeaves, hm])
        simp [g', Nat.ne_of_lt hi]
      rw [← hbdInst]
      refine uInstPisWith_uReplaceFVars_phs_go rest (k := k + 1) (g := g') (f := f) ?_
        (fun x hx => haLb x (.tail _ hx)) hg'Lb ?_ ?_ h
      · intro i ty hm
        rcases Expr.fvarLeaves_instantiate1 bd 0 hm with h1 | h1
        · exact Nat.lt_succ_of_lt (hfv i ty (by simp [Expr.fvarLeaves, h1]))
        · simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
      · intro i hi
        by_cases hik : i = k
        · subst hik
          have h0 := hfr 0 (Nat.succ_pos _)
          simpa [g'] using h0
        · simp only [g', hik, ↓reduceIte]
          exact hfg i (by omega)
      · intro r hr
        have h1 := hfr (r + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1] using h1
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [hrange] at h; simp [uInstPisWith] at h

omit [SetTheory V] in
theorem uPhApp?_uReplaceFVars {lps : List LevelParam} {us : List Level} :
    ∀ {n b : Nat} {e : Expr md} {c : Key md} {vs : List Level} {f : Nat → Option (Expr md)}
      {ds : List (Expr md)},
      uPhApp? b e n = some (c, vs) →
      (∀ j, j < n → f (b + j) = ds[j]?) →
      ds.length = n →
      uReplaceFVars f (e.instantiateLevelParams lps us) =
        Expr.mkAppN (.const c (vs.map (Level.subst lps us))) ds
  | 0, _, e, c, vs, f, ds, hph, _, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    cases e with
    | const c' vs' =>
      simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hph
      obtain ⟨rfl, rfl⟩ := hph
      rfl
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [uPhApp?] at hph
  | n + 1, b, e, c, vs, f, ds, hph, hfd, hlen => by
    cases e with
    | app fn arg =>
      cases arg with
      | fvar j ty =>
        simp only [uPhApp?] at hph
        split at hph
        · rename_i hj
          subst hj
          have hne : ds ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
          have hsp := list_eq_dropLast_append_getLast hne
          have hdlLen : ds.dropLast.length = n := by simp [hlen]
          have hih := uPhApp?_uReplaceFVars (lps := lps) (us := us) (f := f) (ds := ds.dropLast) hph
            (fun j hj => by
              rw [hfd j (by omega)]
              have h1 := List.getElem?_append_left (l₁ := ds.dropLast) (l₂ := [ds.getLast hne]) (i := j) (by omega)
              rwa [← hsp] at h1) hdlLen
          have hlast : f (b + n) = some (ds.getLast hne) := by
            have h1 := List.getElem?_append_right (l₁ := ds.dropLast) (l₂ := [ds.getLast hne]) (i := n) (by omega)
            rw [← hsp, hdlLen, Nat.sub_self] at h1
            rw [hfd n (by omega), h1]; rfl
          simp only [Expr.instantiateLevelParams, uReplaceFVars, hlast, Option.getD_some]
          rw [hih, ← expr_mkAppN_snoc, ← hsp]
        · exact nomatch hph
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp [uPhApp?] at hph
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [uPhApp?] at hph

omit [SetTheory V] in
private theorem uReplaceFVars_uReplaceApps_cancel
    {names : List (Key md)} {lps : List LevelParam} {us : List Level} {ds : List (Expr md)}
    (hlpsNd : lps.Nodup) (husLen : us.length = lps.length) :
    let holes := (List.range names.length).map fun m =>
      Expr.mkAppN (.const (names.getD m default) us) ds
    ∀ (e : Expr md),
      (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < ds.length) →
      uReplaceFVars (uNestKeyMap ds holes)
        ((uReplaceApps (uNestCanonSub names (lps.map .param) ds.length) 0 ds.length e).instantiateLevelParams lps us) =
      uReplaceFVars (uNestKeyMap ds []) (e.instantiateLevelParams lps us) := by
  intro holes e
  induction e with
  | bvar _ | sort _ | lit _ => intro _; rfl
  | fvar i ty _ =>
    intro hfv
    have hi : i < ds.length := hfv i ty (by simp [Expr.fvarLeaves])
    simp [Expr.instantiateLevelParams, uReplaceApps, uReplaceFVars, uNestKeyMap, hi]
  | const c vs =>
    intro _
    simp only [uReplaceApps]
    cases h1 : uAppHole? (uNestCanonSub names (lps.map .param) ds.length) 0 ds.length (.const c vs) with
    | none => rfl
    | some r =>
      simp only [uAppHole?, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨c', vs'⟩, hph, hsub⟩ := h1
      simp only [uNestCanonSub] at hsub
      split at hsub
      · rename_i hveq
        have hvs : vs' = lps.map .param := eq_of_beq hveq
        subst hvs
        simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m, hm, rfl⟩ := hsub
        obtain ⟨hmLt, hmGet⟩ := findIdx?_eq_some_getElem hm
        have hcm : names.getD m default = c' := by simp [List.getD_eq_getElem?_getD, hmGet]
        have hph' := uPhApp?_uReplaceFVars (lps := lps) (us := us) (f := uNestKeyMap ds [])
          (ds := ds) hph (fun j hj => by simp [uNestKeyMap, hj]) rfl
        rw [hph', level_subst_map_param hlpsNd husLen]
        simp only [Option.getD_some, Expr.instantiateLevelParams, uReplaceFVars, uNestKeyMap,
          show ¬ ds.length + m < ds.length by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        have hhGet : holes[m]? = some (Expr.mkAppN (.const (names.getD m default) us) ds) := by
          simp [holes, List.getElem?_map, List.getElem?_range hmLt]
        rw [hhGet, hcm]; rfl
      · exact nomatch hsub
  | app fn arg ihf iha =>
    intro hfv
    simp only [uReplaceApps]
    cases h1 : uAppHole? (uNestCanonSub names (lps.map .param) ds.length) 0 ds.length (.app fn arg) with
    | none =>
      simp only [Option.getD_none, Expr.instantiateLevelParams, uReplaceFVars]
      rw [ihf (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])),
          iha (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))]
    | some r =>
      simp only [uAppHole?, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨c', vs'⟩, hph, hsub⟩ := h1
      simp only [uNestCanonSub] at hsub
      split at hsub
      · rename_i hveq
        have hvs : vs' = lps.map .param := eq_of_beq hveq
        subst hvs
        simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m, hm, rfl⟩ := hsub
        obtain ⟨hmLt, hmGet⟩ := findIdx?_eq_some_getElem hm
        have hcm : names.getD m default = c' := by simp [List.getD_eq_getElem?_getD, hmGet]
        have hph' := uPhApp?_uReplaceFVars (lps := lps) (us := us) (f := uNestKeyMap ds [])
          (ds := ds) hph (fun j hj => by simp [uNestKeyMap, hj]) rfl
        rw [hph', level_subst_map_param hlpsNd husLen]
        simp only [Option.getD_some, Expr.instantiateLevelParams, uReplaceFVars, uNestKeyMap,
          show ¬ ds.length + m < ds.length by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        have hhGet : holes[m]? = some (Expr.mkAppN (.const (names.getD m default) us) ds) := by
          simp [holes, List.getElem?_map, List.getElem?_range hmLt]
        rw [hhGet, hcm]; rfl
      · exact nomatch hsub
  | lam t b _ iht ihb =>
    intro hfv
    simp only [uReplaceApps, Expr.instantiateLevelParams, uReplaceFVars]
    rw [iht (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihb (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]
  | forallE t b _ iht ihb =>
    intro hfv
    simp only [uReplaceApps, Expr.instantiateLevelParams, uReplaceFVars]
    rw [iht (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihb (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]
  | letE t v b _ iht ihv ihb =>
    intro hfv
    simp only [uReplaceApps, Expr.instantiateLevelParams, uReplaceFVars]
    rw [iht (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihv (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])),
        ihb (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]
  | proj _ _ s ihs =>
    intro hfv
    simp only [uReplaceApps, Expr.instantiateLevelParams, uReplaceFVars]
    rw [ihs (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))]

omit [SetTheory V] in
/-- Canonical-crest recovery for declared constructor type `tyD = uInstPisWith ds (cty.instantiateLevelParams lps us)`. -/
theorem tyD_eq_uReplaceFVars_canon
    {names : List (Key md)} {lps : List LevelParam} {us : List Level}
    {ds : List (Expr md)} {cty A tyD : Expr md}
    (hlpsNd : lps.Nodup) (husLen : us.length = lps.length)
    (hctyNf : cty.hasFvar = false)
    (hdsLb : ∀ d ∈ ds, d.looseBVarsBounded 0 = true)
    (hA : uNestCanonCrest names (lps.map .param) ds.length cty = some A)
    (htyD : uInstPisWith ds (cty.instantiateLevelParams lps us) = some tyD) :
    let holes := (List.range names.length).map fun m =>
      Expr.mkAppN (.const (names.getD m default) us) ds
    tyD = uReplaceFVars (uNestKeyMap ds holes) (A.instantiateLevelParams lps us) := by
  intro holes
  simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA
  obtain ⟨e0, he0, rfl⟩ := hA
  have hfv0 : ∀ i ty, (i, ty) ∈ e0.fvarLeaves → i < ds.length := by
    intro i ty hm
    rcases uInstPisWith_fvarLeaves (uNestPhs ds.length) he0 (i, ty) hm with h1 | ⟨a, ha, h1⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar hctyNf] at h1; exact nomatch h1
    · exact uNestPhs_fvarLeaves_lt a ha i ty h1
  have heInst : uInstPisWith (uNestPhs ds.length) (cty.instantiateLevelParams lps us) =
      some (e0.instantiateLevelParams lps us) := by
    have h := uInstPisWith_instantiateLevelParams lps us (uNestPhs ds.length) he0
    rwa [uNestPhs_instLevels] at h
  have hctyInstNf : (cty.instantiateLevelParams lps us).fvarLeaves = [] :=
    fvarLeaves_instantiateLevelParams_eq_nil hctyNf
  have hphs := uInstPisWith_uReplaceFVars_phs_go ds (k := 0) (g := fun _ => none)
    (f := uNestKeyMap ds [])
    (fun i ty hm => by rw [hctyInstNf] at hm; exact nomatch hm)
    hdsLb (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun r hr => by simp [uNestKeyMap, hr])
    (by simpa [uNestPhs] using heInst)
  have hrepNone : uReplaceFVars (fun _ => none) (cty.instantiateLevelParams lps us) =
      cty.instantiateLevelParams lps us := by
    have go : ∀ e : Expr md, uReplaceFVars (fun _ => none) e = e := by
      intro e; induction e with
      | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
      | app f a ihf iha => simp [uReplaceFVars, ihf, iha]
      | lam t b _ iht ihb => simp [uReplaceFVars, iht, ihb]
      | forallE t b _ iht ihb => simp [uReplaceFVars, iht, ihb]
      | letE t v b _ iht ihv ihb => simp [uReplaceFVars, iht, ihv, ihb]
      | proj _ _ s ihs => simp [uReplaceFVars, ihs]
    exact go _
  rw [hrepNone] at hphs
  have hEq0 : tyD = uReplaceFVars (uNestKeyMap ds []) (e0.instantiateLevelParams lps us) :=
    Option.some.inj (htyD.symm.trans hphs)
  rw [hEq0, uReplaceFVars_uReplaceApps_cancel hlpsNd husLen e0 hfv0]

/-- Peeling `n` leading Π-binders simultaneously across `uReplaceFVars` to equate field domains
and expose the leaf expressions `ares` / `bres` matching `openPisAtFvars n eB d = some (fvsB, bres)`. -/
theorem denoteMeta_uReplaceFVars_pis_agree {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {lps : List LevelParam} {us : List Level} :
    ∀ {n M d : Nat} {eA eB : Expr md} {fvsB : List (Expr md)} {bres : Expr md}
      {f : Nat → Option (Expr md)} {ra : Nat → AnnotTerm}
      {abA abB : List (Nat × Nat × AnnotTerm)} {bodyA bodyB : AnnotTerm},
      abA.length = n → abB.length = n →
      openPisAtFvars n eB d = some (fvsB, bres) →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → i < M) →
      (∀ i, i < M → ∃ r, f i = some r ∧ Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ d r = some (ra i)) →
      (∀ i r, f i = some r → Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true) →
      uReplaceFVars f (eA.instantiateLevelParams lps us) = eB →
      denoteMeta m.acval env (Level.substFn φ lps us) M eA = some (mkPisAV abA bodyA) →
      denoteMeta m.acval env φ d eB = some (mkPisAV abB bodyB) →
      (∀ {σ_A σ_B : Nat → V},
        (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
        (∀ fs : List V, SpineFit σ_A (abA.map (·.2.2)) fs ↔ SpineFit σ_B (abB.map (·.2.2)) fs) ∧
        (∀ i F_A F_B, (abA.map (·.2.2))[i]? = some F_A → (abB.map (·.2.2))[i]? = some F_B →
          ∀ vs : List V, vs.length = i →
            interp V (consList vs σ_A) F_A = interp V (consList vs σ_B) F_B)) ∧
      ∃ (ares : Expr md) (fEnd : Nat → Option (Expr md)) (raEnd : Nat → AnnotTerm),
        (∀ i ty, (i, ty) ∈ ares.fvarLeaves → i < M + n) ∧
        (∀ i, i < M + n → ∃ r, fEnd i = some r ∧ Expr.WScoped (d + n) r ∧ r.looseBVarsBounded 0 = true ∧
          denoteMeta m.acval env φ (d + n) r = some (raEnd i)) ∧
        (∀ i r, fEnd i = some r → Expr.WScoped (d + n) r ∧ r.looseBVarsBounded 0 = true) ∧
        uReplaceFVars fEnd (ares.instantiateLevelParams lps us) = bres ∧
        denoteMeta m.acval env (Level.substFn φ lps us) (M + n) ares = some bodyA ∧
        denoteMeta m.acval env φ (d + n) bres = some bodyB ∧
        ∀ (σ_A σ_B : Nat → V) (fs : List V),
          fs.length = n →
          (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
          ∀ i, i < M + n → (consList fs σ_A) (M + n - 1 - i) = interp V (consList fs σ_B) (raEnd i)
  | 0, M, d, eA, eB, fvsB, bres, f, ra, abA, abB, bodyA, bodyB, hlA, hlB, hopB, hfv, hf, hfall, hEq, hA, hB => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlA
    obtain rfl := List.eq_nil_of_length_eq_zero hlB
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hopB
    obtain ⟨_, rfl⟩ := hopB
    refine ⟨fun hσ => ⟨fun fs => by cases fs <;> exact Iff.rfl, fun _ _ _ h => by simp at h⟩,
      eA, f, ra, hfv, hf, hfall, hEq, hA, hB, fun σ_A σ_B fs hfs hσ i hi => ?_⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hfs
    simpa [consList] using hσ i hi
  | n + 1, M, d, eA, eB, fvsB, bres, f, ra, abA, abB, bodyA, bodyB, hlA, hlB, hopB, hfv, hf, hfall, hEq, hA, hB => by
    cases abA with
    | nil => simp at hlA
    | cons dA abA' =>
    cases abB with
    | nil => simp at hlB
    | cons dB abB' =>
    cases eA with
    | forallE tyA bdA mbA =>
      obtain ⟨taA, baA, htaA, hbaA, hpairA⟩ := denoteMeta_forallE_inv hA
      simp only [mkPisAV, AnnotTerm.pi.injEq] at hpairA
      obtain ⟨_, _, htaEq, hbaEq⟩ := hpairA
      rw [← htaEq] at htaA; rw [← hbaEq] at hbaA
      simp only [Expr.instantiateLevelParams, uReplaceFVars] at hEq
      subst hEq
      have ⟨fvsB', bres', hopB', hbresEq⟩ :
          ∃ fvsB' bres',
            openPisAtFvars n ((uReplaceFVars f (bdA.instantiateLevelParams lps us)).instantiate1
              (.fvar d (uReplaceFVars f (tyA.instantiateLevelParams lps us)))) (d + 1) =
              some (fvsB', bres') ∧ bres' = bres := by
        unfold openPisAtFvars at hopB
        cases h1 : openPisAtFvars n ((uReplaceFVars f (bdA.instantiateLevelParams lps us)).instantiate1
              (.fvar d (uReplaceFVars f (tyA.instantiateLevelParams lps us)))) (d + 1) with
        | none => simp [h1] at hopB
        | some p =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at hopB
          exact ⟨p.1, p.2, rfl, hopB.2⟩
      subst hbresEq
      obtain ⟨taB, baB, htaB, hbaB, hpairB⟩ := denoteMeta_forallE_inv hB
      simp only [mkPisAV, AnnotTerm.pi.injEq] at hpairB
      obtain ⟨_, _, htaBEq, hbaBEq⟩ := hpairB
      rw [← htaBEq] at htaB; rw [← hbaBEq] at hbaB
      let tyB := uReplaceFVars f (tyA.instantiateLevelParams lps us)
      have htyBws : Expr.WScoped d tyB :=
        uReplaceFVars_wscoped (fun j r hr => (hfall j r hr).1) fun j t hm hnone => by
          have hj : j < M := fvarLeaves_instantiateLevelParams_lt
            (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) j t hm
          obtain ⟨r0, hr0, _⟩ := hf j hj
          rw [hr0] at hnone; exact nomatch hnone
      let f' : Nat → Option (Expr md) := fun i => if i = M then some (.fvar d tyB) else f i
      let ra' : Nat → AnnotTerm := fun i => if i = M then .bvar 0 else (ra i).liftN 1 0
      have hfall' : ∀ i r, f' i = some r → Expr.WScoped (d + 1) r ∧ r.looseBVarsBounded 0 = true := by
        intro i r hfi
        by_cases heq : i = M
        · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi; subst hfi
          exact ⟨by simp [Expr.WScoped, htyBws], rfl⟩
        · simp only [f', heq, ↓reduceIte] at hfi
          exact ⟨(hfall i r hfi).1.mono (Nat.le_succ d), (hfall i r hfi).2⟩
      have hf' : ∀ i, i < M + 1 → ∃ r, f' i = some r ∧ Expr.WScoped (d + 1) r ∧
          r.looseBVarsBounded 0 = true ∧ denoteMeta m.acval env φ (d + 1) r = some (ra' i) := by
        intro i hi
        by_cases heq : i = M
        · subst heq
          exact ⟨.fvar d tyB, by simp [f'], by simp [Expr.WScoped, htyBws], rfl, by simp [ra', denoteMeta]⟩
        · obtain ⟨r, hfi, hws, hlb, hden⟩ := hf i (by omega)
          exact ⟨r, by simp [f', heq, hfi], hws.mono (Nat.le_succ d), hlb,
            by simp only [ra', heq, ↓reduceIte]; exact denoteMeta_liftN_of_wscoped hws hden⟩
      have hfvBody : ∀ i t, (i, t) ∈ (bdA.instantiate1 (.fvar M tyA)).fvarLeaves → i < M + 1 := by
        intro i t hm
        rcases Expr.fvarLeaves_instantiate1 bdA 0 hm with h1 | h1
        · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
        · simp only [Expr.fvarLeaves, List.mem_cons] at h1
          rcases h1 with h1 | h1
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
          · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
      have hbodyEq : uReplaceFVars f' ((bdA.instantiate1 (.fvar M tyA)).instantiateLevelParams lps us) =
          (uReplaceFVars f (bdA.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0 := by
        rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1,
          ← uReplaceFVars_instantiate1 (fun i r hr => (hfall' i r hr).2)]
        have harg : uReplaceFVars f' (.fvar M (tyA.instantiateLevelParams lps us)) = .fvar d tyB := by
          simp [uReplaceFVars, f']
        rw [harg]
        congr 1
        refine uReplaceFVars_congr fun i t hm => ?_
        have hi : i < M := fvarLeaves_instantiateLevelParams_lt
          (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
        simp [f', Nat.ne_of_lt hi]
      obtain ⟨hihSp, ares, fEnd, raEnd, hfvE, hfE, hfallE, hEqE, hAE, hBE, hσE⟩ :=
        denoteMeta_uReplaceFVars_pis_agree m (n := n) (M := M + 1) (d := d + 1)
          (by simpa using hlA) (by simpa using hlB) hopB' hfvBody hf' hfall' hbodyEq hbaA hbaB
      have hdomEq : ∀ {σ_A σ_B : Nat → V},
          (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
          interp V σ_A dA.2.2 = interp V σ_B dB.2.2 := fun hσ =>
        denoteMeta_uReplaceFVars_agree m tyA M d f ra dA.2.2 dB.2.2
          (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall htaA htaB _ _ hσ
      have hσLift : ∀ {σ_A σ_B : Nat → V} (x : V),
          (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
          ∀ i, i < M + 1 → (cons x σ_A) (M + 1 - 1 - i) = interp V (cons x σ_B) (ra' i) := by
        intro σ_A σ_B x hσ i hi
        by_cases heq : i = M
        · subst heq; simp [ra', interp_bvar]
        · simp only [ra', heq, ↓reduceIte]
          rw [show M + 1 - 1 - i = (M - 1 - i) + 1 by omega, cons_succ,
            interp_liftN, shiftE_succ_cons, shiftE_zero_zero]
          exact hσ i (by omega)
      refine ⟨fun hσ => ⟨fun fs => ?_, fun i F_A F_B hFA hFB vs hvs => ?_⟩,
        ares, fEnd, raEnd,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hfvE,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hfE,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hfallE,
        hEqE,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hAE,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using hBE,
        fun σ_A σ_B fs hfs hσ i hi => ?_⟩
      · cases fs with
        | nil => exact Iff.rfl
        | cons x xs =>
          simp only [List.map_cons, SpineFit, hdomEq hσ]
          exact and_congr_right fun _ => (hihSp (hσLift x hσ)).1 xs
      · cases i with
        | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hFA hFB
          subst hFA; subst hFB
          obtain rfl := List.eq_nil_of_length_eq_zero hvs
          simpa [consList] using hdomEq hσ
        | succ i' =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hFA hFB
          cases vs with
          | nil => simp at hvs
          | cons x xs =>
            simpa [consList] using (hihSp (hσLift x hσ)).2 i' F_A F_B hFA hFB xs (by simpa using hvs)
      · cases fs with
        | nil => simp at hfs
        | cons x xs =>
          have h1 := hσE (cons x σ_A) (cons x σ_B) xs (by simpa using hfs) (hσLift x hσ) i (by omega)
          simpa [consList, Nat.add_assoc, Nat.add_comm 1] using h1
    | fvar _ _ =>
      simp only [denoteMeta, Option.some.injEq] at hA; exact nomatch hA
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      subst hEq
      simp [Expr.instantiateLevelParams, uReplaceFVars, openPisAtFvars] at hopB

/-- Equating result-index argument lists peeled from the right across `uReplaceFVars`. -/
theorem denoteMeta_uReplaceFVars_resIdx_agree {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {lps : List LevelParam} {us : List Level} :
    ∀ {n M d b : Nat} {eA fnB : Expr md} {argsB : List (Expr md)}
      {f : Nat → Option (Expr md)} {ra : Nat → AnnotTerm}
      {asA idxAsB : List AnnotTerm} {hdB : AnnotTerm},
      asA.length = n → idxAsB.length = n → argsB.length = n →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → i < M) →
      (∀ i, i < M → ∃ r, f i = some r ∧ Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ d r = some (ra i)) →
      (∀ i r, f i = some r → Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true) →
      uReplaceFVars f (eA.instantiateLevelParams lps us) = Expr.mkAppN fnB argsB →
      denoteMeta m.acval env (Level.substFn φ lps us) M eA = some (AnnotTerm.mkAppN (.bvar b) asA) →
      denoteMeta m.acval env φ d fnB = some hdB →
      DenoteMetaSpine m.acval env φ d argsB idxAsB →
      ∀ {σ_A σ_B : Nat → V},
        (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
        asA.map (interp V σ_A) = idxAsB.map (interp V σ_B)
  | 0, _, _, _, _, _, argsB, _, _, asA, idxAsB, _, hlA, hlB, _, _, _, _, _, _, _, _, _, _, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlA
    obtain rfl := List.eq_nil_of_length_eq_zero hlB
    rfl
  | n + 1, M, d, b, eA, fnB, argsB, f, ra, asA, idxAsB, hdB, hlA, hlB, hlArgs,
      hfv, hf, hfall, hEq, hA, hfnB, hSp, σ_A, σ_B, hσ => by
    have hneA : asA ≠ [] := by intro h0; rw [h0] at hlA; simp at hlA
    have hneB : idxAsB ≠ [] := by intro h0; rw [h0] at hlB; simp at hlB
    have hneE : argsB ≠ [] := by intro h0; rw [h0] at hlArgs; simp at hlArgs
    have hspA := list_eq_dropLast_append_getLast hneA
    have hspB := list_eq_dropLast_append_getLast hneB
    have hspE := list_eq_dropLast_append_getLast hneE
    rw [hspA, mkAppN_snoc] at hA
    rw [hspE, expr_mkAppN_snoc] at hEq
    cases eA with
    | app fnA argA =>
      obtain ⟨fa, aa, hfa, haa, hpair⟩ := denoteMeta_app_inv hA
      obtain ⟨rfl, rfl⟩ := AnnotTerm.app.inj hpair
      simp only [Expr.instantiateLevelParams, uReplaceFVars, Expr.app.injEq] at hEq
      have hSpSplit : DenoteMetaSpine m.acval env φ d (argsB.dropLast ++ [argsB.getLast hneE])
          (idxAsB.dropLast ++ [idxAsB.getLast hneB]) := by
        rwa [← hspE, ← hspB]
      obtain ⟨xas, yas, hcatEq, hSpPre, hSpLast⟩ := denoteMetaSpine_append_inv hSpSplit
      have hxLen : xas.length = idxAsB.dropLast.length := by
        rw [← denoteMetaSpine_length_eq hSpPre]; simp [hlArgs, hlB]
      have hPreEq : xas = idxAsB.dropLast := by
        have h1 := congrArg (List.take idxAsB.dropLast.length) hcatEq
        rw [List.take_left, ← hxLen, List.take_left] at h1
        exact h1.symm
      have hLastEq : yas = [idxAsB.getLast hneB] := by
        have h1 := congrArg (List.drop idxAsB.dropLast.length) hcatEq
        rw [List.drop_left, ← hxLen, List.drop_left] at h1
        exact h1.symm
      subst hPreEq; subst hLastEq
      have hDenLast : denoteMeta m.acval env φ d (argsB.getLast hneE) = some (idxAsB.getLast hneB) := by
        cases hSpLast with | cons hd _ => exact hd
      have hih := denoteMeta_uReplaceFVars_resIdx_agree m (n := n)
        (by simp [hlA]) (by simp [hlB]) (by simp [hlArgs])
        (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))
        hf hfall hEq.1 hfa hfnB hSpPre hσ
      have hlast := denoteMeta_uReplaceFVars_agree m argA M d f ra (asA.getLast hneA) (idxAsB.getLast hneB)
        (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))
        hf hfall haa (hEq.2 ▸ hDenLast) σ_A σ_B hσ
      rw [hspA, hspB, List.map_append, List.map_append, hih]
      simp [hlast]
    | fvar _ _ => simp [denoteMeta] at hA
    | bvar _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.instantiateLevelParams, uReplaceFVars] at hEq

/-- Semantic datum for a single constructor `(c, j)` of class `c`. -/
structure CtorDatum {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c : Nat} (cd : ClassDatum u h φ rb c) (j : Nat) where
  x : ClassCtor md
  hx : (w.g.ctors.getD c [])[j]? = some x
  hRecChecked : RecCtorCheckedJ (rulesJW (md := md)) env spec w.g w.memberSynTys c cd.ci x
  hCtorName : x.cv.name = cd.D.ctorName cd.mc j
  hCtorFind : env.find? x.cv.name = some (.ctorInfo x.cv cd.ci.nPc x.nF)
  hTyDW : Expr.WScoped spec.nP x.tyD
  hTyDLb : x.tyD.looseBVarsBounded 0 = true
  dfvs : List (Expr md)
  dres : Expr md
  ws : List (Expr md)
  hopD : openPisAtFvars x.nF x.tyD spec.nP = some (dfvs, dres)
  hws : Ix.Kernel.targetPiDomsWith dfvs x.tyN = some ws
  hwsLen : ws.length = x.nF
  fBs : List (Nat × Nat × AnnotTerm)
  hfBsLen : fBs.length = x.nF
  resParAs : List AnnotTerm
  resIdxAs : List AnnotTerm
  hResParLen : resParAs.length = cd.ci.nPc
  hResIdxLen : resIdxAs.length = cd.ci.nIdx
  hTyDDen : denoteMeta u.mp.base2.acval env φ spec.nP x.tyD =
    some (mkPisAV fBs (AnnotTerm.mkAppN
      (u.mp.base2.acval cd.ci.ind (Level.substFn φ cd.cvC.levelParams cd.ci.lvls))
      (resParAs ++ resIdxAs)))
  hResArgsSp : DenoteMetaSpine u.mp.base2.acval env φ (spec.nP + x.nF)
    dres.getAppArgs (resParAs ++ resIdxAs)
  hfDoms : ∀ (i : Nat) (fv : Expr md) (p : Nat × Nat × AnnotTerm),
    dfvs[i]? = some fv → fBs[i]? = some p →
    (∃ dom, fv = .fvar (spec.nP + i) dom) ∧
    p.1 = 0 ∧ fv.fvarTypeD.looseBVarsBounded 0 = true ∧
    Expr.WScoped (spec.nP + i) fv.fvarTypeD ∧
    denoteMeta u.mp.base2.acval env φ (spec.nP + i) fv.fvarTypeD = some p.2.2
  hSem : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let psC := cd.dsAs.map (interp V (consList pVals ρ))
    let ρc := consList psC ρ
    let σB := consList pVals ρ
    let σA := cd.D.frame ψ ρc (cd.D.carrier ψ ρc)
    WellDenotedV V σB (mkPisAV fBs (AnnotTerm.mkAppN
      (u.mp.base2.acval cd.ci.ind ψ) (resParAs ++ resIdxAs))) ∧
    (∀ fs : List V, SpineFit σB (fBs.map (·.2.2)) fs ↔ SpineFit σA (cd.D.fields ψ cd.mc j) fs) ∧
    (∀ i F_B F_D, (fBs.map (·.2.2))[i]? = some F_B → (cd.D.fields ψ cd.mc j)[i]? = some F_D →
      ∀ vs : List V, SpineFit σB ((fBs.take i).map (·.2.2)) vs →
        interp V (consList vs σB) F_B = interp V (consList vs σA) F_D) ∧
    (∀ fs : List V, SpineFit σB (fBs.map (·.2.2)) fs →
      resIdxAs.map (interp V (consList fs σB)) =
        (cd.D.resIdx ψ cd.mc j).map (interp V (consList fs σA)) ∧
      SpineFit ρc (cd.D.ids cd.mc ψ) (resIdxAs.map (interp V (consList fs σB))) ∧
      cd.D.HFits ψ ρc (cd.D.carrier ψ ρc)
        (tupW (cd.D.u cd.mc ψ) (resIdxAs.map (interp V (consList fs σB)))) cd.mc j fs ∧
      (psC ++ fs).foldl app (interp V ρ (u.mp.base2.acval x.cv.name ψ)) =
        cd.D.inj ψ cd.mc j fs) ∧
    (∀ t : V, t ∈ˢ cd.D.idx ψ ρc cd.mc → ∀ fs : List V,
      cd.D.HFits ψ ρc (cd.D.carrier ψ ρc) t cd.mc j fs ↔
        SpineFit σB (fBs.map (·.2.2)) fs ∧
        t = tupW (cd.D.u cd.mc ψ) (resIdxAs.map (interp V (consList fs σB))))

/-- `posTeleD_redJ` augmented with per-field `Rules.Graded` for every carried normal form `nfs[i]`. -/
theorem posTeleD_redJ_graded {J : JudgementsW md} {env : Env md} {m : EnvModel V env}
    {φ : LevelParam → Nat} (hJ : JudgeSoundW J m) {ctx : PosCtx md} {base : Nat} :
    ∀ {nF j mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)},
      PosTeleD J env ctx base nF j cur ords nfs mm resArgs →
      Rules.Frame (base + j) cur →
      ∀ {Δa : List AnnotTerm} {cura : AnnotTerm},
        CtxOk m φ (base + j) Δa cur →
        denoteMeta m.acval env φ (base + j) cur = some cura →
        Rules.Graded V Δa cura →
        ∃ (ab : List (Nat × Nat × AnnotTerm)) (hdB : AnnotTerm)
          (domAs nfAs resAs : List AnnotTerm),
          cura = mkPisAV ab (AnnotTerm.mkAppN hdB resAs) ∧
          ab.map (·.2.2) = domAs ∧
          domAs.length = nF ∧ nfAs.length = nF ∧
          resAs.length = ctx.holeAr mm ∧
          FieldsEqOn V Δa domAs nfAs ∧
          (∀ i, i < nF → ∃ nf nfa,
            nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
            denoteMeta m.acval env φ (base + j + i) nf = some nfa ∧
            Rules.Frame (base + j + i) nf ∧
            Rules.Graded V ((domAs.take i).reverse ++ Δa) nfa) ∧
          DenoteMetaSpine m.acval env φ (base + j + nF) resArgs resAs := by
  intro nF j mm cur ords nfs resArgs ht
  match ht with
  | .nil _ hlen _ =>
    intro _ Δa cura _ hcur _
    obtain ⟨hdB, as, _, has, rfl⟩ := denoteMeta_mkAppN_inv hcur
    refine ⟨[], hdB, [], [], as, rfl, rfl, rfl, rfl, ?_, trivial, fun _ hi => by omega, ?_⟩
    · rw [← denoteMetaSpine_length_eq has, hlen]
    · simpa using has
  | .cons (nF := nF') (dom := dom) (body := body) (domNf := domNf) (mb := mb)
      (ords := ords) (restNfs := restNfs) (resArgs := resArgs) hfd _ _ hrest =>
    intro hfr Δa cura hC hcur hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hcur
    have hCDom : CtxOk m φ (base + j) Δa dom :=
      hC.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ (base + j) Δa body :=
      hC.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped (base + j) dom ∧ Expr.WScoped (base + j) body := by
      simpa only [Expr.WScoped] using hfr.1
    have hfrDom : Rules.Frame (base + j) dom :=
      ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfr.2.1).1,
       fun l hl => hfr.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
      ⟨(WellDenoted_pi V ρ _ _ da ba ▸ (hg ρ hρ).1).1,
       (AnnotValid_pi V ρ _ _ da ba ▸ (hg ρ hρ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
      have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) da := by
        have := hρ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun j => ρ (j + 1)) := Sat_tail hρ
      have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
      have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hg _ htl).1).2 (ρ 0) h0
      have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hg _ htl).2).2.1 (ρ 0) h0
      rw [hcons] at h1 h2; exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (base + (j + 1)) (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfr.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfr.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfr.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (base + (j + 1)) (da :: Δa)
        (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      exact CtxOk.open hCBody hCDom hda hgDom
    have hba' : denoteMeta m.acval env φ (base + (j + 1))
        (body.instantiate1 (.fvar (base + j) dom)) = some ba := by
      rwa [show base + (j + 1) = base + j + 1 by omega]
    obtain ⟨hfrNf, _, dnfa, hdnfa, hgrNf, heqDom⟩ := posFieldD_redJ hJ hfd hfrDom hCDom hda hgDom
    obtain ⟨abRest, hdB, domAs, nfAs, resAs, hbaEq, hmapRest, hlenD, hlenN, hlenR, hfeq, hstep, hresSp⟩ :=
      posTeleD_redJ_graded hJ hrest hfrOpen hCOpen hba' hgBody
    refine ⟨(0, pwBit φ mb.pw, da) :: abRest, hdB, da :: domAs, dnfa :: nfAs, resAs,
      by simp [mkPisAV, hbaEq], by simp [hmapRest], by simp [hlenD], by simp [hlenN], hlenR,
      ⟨heqDom, hfeq⟩, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨domNf, dnfa, rfl, rfl, by simpa using hdnfa, by simpa using hfrNf, by simpa using hgrNf⟩
      | succ i =>
        obtain ⟨nf, nfa, h1, h2, h3, h4, h5⟩ := hstep i (by omega)
        refine ⟨nf, nfa, by simpa using h1, by simpa using h2, ?_, ?_, ?_⟩
        · rwa [show base + j + (i + 1) = base + (j + 1) + i by omega]
        · rwa [show base + j + (i + 1) = base + (j + 1) + i by omega]
        · simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h5
    · rwa [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega]


/-- Semantic datum for a single recursive field `(i, t, tl)` of constructor `(c, j)`. -/
structure RecFieldSem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    (i t tl : Nat) (cdT : ClassDatum u h φ rb t) where
  xs0 : List (Expr md)
  leaf0 : Expr md
  hOpen : openPisAtFvars tl (ctd.ws.getD i default) (spec.nP + i) = some (xs0, leaf0)
  hXsLen : xs0.length = tl
  hLeafArgsLen : leaf0.getAppArgs.length = cdT.ci.nPc + cdT.ci.nIdx
  hXsMf : ∀ xfv ∈ xs0, exprMemberFree spec.memberNames xfv.fvarTypeD = true
  hIdxMf : ∀ a ∈ leaf0.getAppArgs.drop cdT.ci.nPc, exprMemberFree spec.memberNames a = true
  xBs0 : List (Nat × Nat × AnnotTerm)
  idxAs0 : List AnnotTerm
  hxBsLen : xBs0.length = tl
  hidxAsLen : idxAs0.length = cdT.ci.nIdx
  hxBsDen : ∀ (q : Nat) fv p, xs0[q]? = some fv → xBs0[q]? = some p →
    fv.fvarTypeD.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ (spec.nP + i + q) fv.fvarTypeD = some p.2.2
  hidxAsDen : ∀ (q : Nat) a aa, (leaf0.getAppArgs.drop cdT.ci.nPc)[q]? = some a → idxAs0[q]? = some aa →
    a.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ (spec.nP + i + tl) a = some aa
  hFieldSem : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
    ∀ (vs : List V), SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs →
      let σ := consList vs (consList pVals ρ)
      let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
      let targ := mkPisAV xBs0 (AnnotTerm.mkAppN (u.mp.base2.acval cdT.ci.ind ψT)
        (cdT.dsAs.map (·.liftN (i + tl) 0) ++ idxAs0))
      WellDenotedV V σ targ ∧
      interp V σ (ctd.fBs.getD i default).2.2 = interp V σ targ


/-- Reusable depth-0 positivity frame at `spec.posCtx.hi = spec.nP + k` linking root holes `0..k-1`
to `rootMemberTargets` via `denoteMeta_uReplaceFVars_wd_interp`. -/
structure RootPosFrame {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (holes0 : List (Expr md)) where
  holeTyAs : List AnnotTerm
  hHoleTyLen : holeTyAs.length = spec.members.length
  Δ_root : List AnnotTerm
  hΔEq : Δ_root = holeTyAs.reverse ++ rb.paramAs.reverse
  hΔLen : Δ_root.length = spec.posCtx.hi
  hHoleDen : ∀ (m : Nat) (fv : Expr md) (ta : AnnotTerm),
    holes0[m]? = some fv → holeTyAs[m]? = some ta →
    Expr.WScoped (spec.nP + m) fv.fvarTypeD ∧
    fv.fvarTypeD.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ (spec.nP + m) fv.fvarTypeD = some ta
  hHoleTyWd : ∀ (mm : Nat) (ta : AnnotTerm), holeTyAs[mm]? = some ta →
    ∀ (ρ : Nat → V) (pVals pre : List V),
      SpineFit ρ rb.paramAs pVals → pre.length = mm →
      WellDenotedV V (consList pre (consList pVals ρ)) ta
  hCtxPrefix : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
    CtxOkPrefix u.mp.base2 φ spec.posCtx.hi Δ_root e
  hCtx : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
    CtxOk u.mp.base2 φ spec.posCtx.hi Δ_root e
  hLb : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
    Expr.LeavesBounded e
  hSatOf : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
    ∀ X : Nat → V, InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) X →
      Sat V Δ_root (rb.D₀.frame φ (consList pVals ρ) X)
  hSat : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
    let holeVs := (List.range spec.members.length).map fun mm =>
      rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
    Sat V Δ_root (consList holeVs (consList pVals ρ))
  hBackTargets : ∀ (mm : Nat), mm < spec.members.length →
    let targ := (rootMemberTargets spec w.g).getD mm default
    let targA := AnnotTerm.mkAppN (u.mp.base2.acval (rb.D₀.member mm) φ)
      ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))
    Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ spec.nP targ = some targA ∧
    ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      WellDenotedV V (consList pVals ρ) targA ∧
      interp V (consList pVals ρ) targA =
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm

/-- Construct `RootPosFrame` for any `holes0` matching `h.memberSynTys`. -/
theorem rootPosFrame_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {holes0 : List (Expr md)}
    (hLen : holes0.length = spec.members.length)
    (hHoles : ∀ m, m < spec.members.length → ∃ synM instM,
      w.memberSynTys[m]? = some synM ∧
      uInstPisWith w.g.params synM = some instM ∧
      holes0[m]? = some (.fvar (spec.nP + m) instM)) :
    Nonempty (RootPosFrame u h φ rb holes0) := by
  let m := u.mp.base2
  let k := spec.members.length
  have hCD : ∀ mm, mm < k → Nonempty (ClassDatum u h φ rb mm) :=
    fun mm hmm => classDatum_root_exists u h φ rb hmm
  let cdOf : ∀ mm, mm < k → ClassDatum u h φ rb mm := fun mm hmm => Classical.choice (hCD mm hmm)
  let holeTyAs : List AnnotTerm := (List.range k).map fun mm =>
    if hmm : mm < k then (mkPisAV (cdOf mm hmm).idxBs (.sort (spec.resSort.eval φ))).liftN mm 0
    else default
  have hHoleTyLen : holeTyAs.length = k := by simp [holeTyAs]
  let Δ_root := holeTyAs.reverse ++ rb.paramAs.reverse
  have hPosHi : spec.posCtx.hi = spec.nP + k := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs, k]
  have hΔLen : Δ_root.length = spec.posCtx.hi := by
    simp [Δ_root, hHoleTyLen, rb.hParamAsLen, hPosHi]; omega
  have hHoleDen : ∀ (mm : Nat) (fv : Expr md) (ta : AnnotTerm),
      holes0[mm]? = some fv → holeTyAs[mm]? = some ta →
      Expr.WScoped (spec.nP + mm) fv.fvarTypeD ∧
      fv.fvarTypeD.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ (spec.nP + mm) fv.fvarTypeD = some ta := by
    intro mm fv ta hfv hta
    have hmm : mm < k := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
    obtain ⟨synM, instM, hsynM, hinstM, hfvM⟩ := hHoles mm hmm
    rw [hfv] at hfvM; cases hfvM
    simp only [holeTyAs, List.getElem?_map, List.getElem?_range hmm, Option.map_some,
      dif_pos hmm, Option.some.injEq] at hta
    subst hta
    let cdM := cdOf mm hmm
    obtain ⟨mem, synM', ci', hmem, hsynM', hci', _, _, _, hds', _, _, _, hFT⟩ := h.member_classes mm hmm
    rw [cdM.hci] at hci'; cases hci'
    rw [cdM.hFormerTy] at hFT; cases hFT
    rw [hsynM] at hsynM'; cases hsynM'
    have hinstEq : instM = cdM.instTy := by
      have h1 := cdM.hInstTy; rw [hds'] at h1
      exact Option.some.inj (hinstM.symm.trans h1)
    subst hinstEq
    refine ⟨cdM.hInstTyW.mono (Nat.le_add_right _ _), cdM.hInstTyLb, ?_⟩
    have h1 := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed mm cdM.hInstTyW
    rw [cdM.hInstDen, Option.map_some] at h1
    exact h1
  have hHoleTyWd : ∀ (mm : Nat) (ta : AnnotTerm), holeTyAs[mm]? = some ta →
      ∀ (ρ : Nat → V) (pVals : List V) (pre : List V),
        SpineFit ρ rb.paramAs pVals → pre.length = mm →
        WellDenotedV V (consList pre (consList pVals ρ)) ta := by
    intro mm ta hta ρ pVals pre hfit hpreLen
    have hmm : mm < k := by
      have := (List.getElem?_eq_some_iff.mp hta).1; simp [holeTyAs] at this; exact this
    simp only [holeTyAs, List.getElem?_map, List.getElem?_range hmm, Option.map_some,
      dif_pos hmm, Option.some.injEq] at hta
    subst hta
    have h1 := (wellDenotedV_liftN_consList pre (consList pVals ρ)
      (mkPisAV (cdOf mm hmm).idxBs (.sort (spec.resSort.eval φ)))).mpr ((cdOf mm hmm).hIdxOk ρ pVals hfit).1
    rwa [hpreLen] at h1
  have hCtxPrefix : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
      CtxOkPrefix m φ spec.posCtx.hi Δ_root e := by
    intro e hfm
    have hSatDrop : ∀ (A B : List AnnotTerm) (σ : Nat → V),
        Sat V (A ++ B) σ → Sat V B (shiftE A.length 0 σ) := by
      intro A
      induction A with
      | nil => intro B σ h0; simpa [shiftE_zero_zero] using h0
      | cons a A ih =>
        intro B σ h0
        have h1 := ih B (fun j => σ (j + 1)) (Sat_tail h0)
        have hsh : shiftE (a :: A).length 0 σ = shiftE A.length 0 (fun j => σ (j + 1)) := by
          funext j; simp only [shiftE, List.length_cons, Nat.not_lt_zero, ↓reduceIte]; congr 1
        rwa [hsh]
    have hFrameEq : ∀ (n : Nat) (σ : Nat → V),
        consList (Ix.Kernel.Semantics.frameIdx n σ) (shiftE n 0 σ) = σ := by
      intro n σ
      funext j
      by_cases hj : j < n
      · rw [show j = (Ix.Kernel.Semantics.frameIdx n σ).length - 1 - (n - 1 - j) by
            rw [frameIdx_length]; omega,
          consList_getElem _ _ (n - 1 - j) (by rw [frameIdx_length]; omega)]
        simp [Ix.Kernel.Semantics.frameIdx, show n - 1 - (n - 1 - j) = j by omega]
      · rw [consList_get_ge _ _ _ (by rw [frameIdx_length]; omega), frameIdx_length]
        simp [shiftE, show j - n + n = j by omega]
    have h1 := fvarLeavesMatch_ctxOkPrefix (m := m) (φ := φ)
      (fvs := w.g.params ++ holes0) (As := rb.paramAs ++ holeTyAs)
      (by simp [h.g_params_len, hLen, rb.hParamAsLen, hHoleTyLen, k])
      (fun i fv a hfv ha => by
        by_cases hi : i < spec.nP
        · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact hi)] at hfv
          rw [List.getElem?_append_left (by rw [rb.hParamAsLen]; exact hi)] at ha
          obtain ⟨_, hws, _, _, hden, hwd⟩ := rb.hParamsFvs i fv a hfv ha
          refine ⟨hws, hden, fun σ hsat => hwd σ ?_⟩
          rwa [List.take_append_of_le_length (by rw [rb.hParamAsLen]; exact Nat.le_of_lt hi)] at hsat
        · rw [List.getElem?_append_right (by rw [h.g_params_len]; exact Nat.le_of_not_lt hi), h.g_params_len] at hfv
          rw [List.getElem?_append_right (by rw [rb.hParamAsLen]; exact Nat.le_of_not_lt hi), rb.hParamAsLen] at ha
          have hlt : i - spec.nP < k := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
          have heqI : spec.nP + (i - spec.nP) = i := by omega
          obtain ⟨hws, _, hden⟩ := hHoleDen (i - spec.nP) fv a hfv ha
          rw [heqI] at hws hden
          refine ⟨hws, hden, fun σ hsat => ?_⟩
          have htake : ((rb.paramAs ++ holeTyAs).take i).reverse =
              (holeTyAs.take (i - spec.nP)).reverse ++ rb.paramAs.reverse := by
            rw [List.take_append, List.take_of_length_le (by rw [rb.hParamAsLen]; omega),
                rb.hParamAsLen, List.reverse_append]
          rw [htake] at hsat
          have hlenPre : (holeTyAs.take (i - spec.nP)).reverse.length = i - spec.nP := by
            simp [hHoleTyLen]; omega
          have hsatP : Sat V rb.paramAs.reverse (shiftE (i - spec.nP) 0 σ) := by
            rw [← hlenPre]; exact hSatDrop _ _ _ hsat
          have hspP : SpineFit (shiftE spec.nP 0 (shiftE (i - spec.nP) 0 σ)) rb.paramAs
              (Ix.Kernel.Semantics.frameIdx spec.nP (shiftE (i - spec.nP) 0 σ)) := by
            have h2 := spineFit_frameIdx_of_sat hsatP
            rwa [rb.hParamAsLen] at h2
          have hEqσ : σ = consList (Ix.Kernel.Semantics.frameIdx (i - spec.nP) σ)
              (consList (Ix.Kernel.Semantics.frameIdx spec.nP (shiftE (i - spec.nP) 0 σ))
                (shiftE spec.nP 0 (shiftE (i - spec.nP) 0 σ))) := by
            rw [hFrameEq spec.nP, hFrameEq (i - spec.nP)]
          rw [hEqσ]
          exact hHoleTyWd (i - spec.nP) a ha _ _ _ hspP (frameIdx_length _ _)) hfm
    have hlenAll : (w.g.params ++ holes0).length = spec.posCtx.hi := by
      simp [h.g_params_len, hLen, hPosHi, k]
    have hrev : (rb.paramAs ++ holeTyAs).reverse = Δ_root := by simp [Δ_root]
    rw [hlenAll, hrev] at h1
    exact h1
  have hCtx : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e →
      CtxOk m φ spec.posCtx.hi Δ_root e := fun hfm => (hCtxPrefix hfm).toCtxOk
  have hLb : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0) e → Expr.LeavesBounded e := by
    intro e hfm
    refine fvarLeavesMatch_leavesBounded (fun i fv hfv => ?_) hfm
    by_cases hi : i < spec.nP
    · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact hi)] at hfv
      exact (rb.hParamsFvs i fv _ hfv (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi))).2.2.1
    · rw [List.getElem?_append_right (by rw [h.g_params_len]; exact Nat.le_of_not_lt hi), h.g_params_len] at hfv
      have hlt : i - spec.nP < k := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
      exact (hHoleDen (i - spec.nP) fv _ hfv (List.getElem?_eq_getElem (by rw [hHoleTyLen]; exact hlt))).2.1
  have hSatOf : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      ∀ X : Nat → V, InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) X →
        Sat V Δ_root (rb.D₀.frame φ (consList pVals ρ) X) := by
    intro ρ pVals hfit X hX
    let holeVs := (List.range k).map (rb.D₀.holeVal φ (consList pVals ρ) X)
    have hSpH : SpineFit (consList pVals ρ) holeTyAs holeVs := by
      have hgo : ∀ (n : Nat), n ≤ k →
          SpineFit (consList ((List.range (k - n)).map (rb.D₀.holeVal φ (consList pVals ρ) X)) (consList pVals ρ))
            (holeTyAs.drop (k - n))
            (((List.range k).drop (k - n)).map (rb.D₀.holeVal φ (consList pVals ρ) X)) := by
        intro n; induction n with
        | zero =>
          intro _
          rw [Nat.sub_zero, List.drop_of_length_le (by simp [hHoleTyLen]),
              List.drop_of_length_le (by simp)]
          trivial
        | succ n ih =>
          intro hle
          let mm := k - (n + 1)
          have hmm : mm < k := by omega
          have hdropR : (List.range k).drop mm = mm :: (List.range k).drop (mm + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; exact hmm), List.getElem_range]
          have hdropT : holeTyAs.drop mm = holeTyAs[mm]'(by omega) :: holeTyAs.drop (mm + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdropT, hdropR, List.map_cons]
          refine ⟨?_, ?_⟩
          · let cdM := cdOf mm hmm
            have hTval : holeTyAs[mm]'(by omega) =
                (mkPisAV cdM.idxBs (.sort (spec.resSort.eval φ))).liftN mm 0 :=
              Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans (by
                simp only [holeTyAs, cdM, List.getElem?_map, List.getElem?_range hmm,
                  Option.map_some, dif_pos hmm]))
            rw [hTval]
            have hpreLen : ((List.range mm).map (rb.D₀.holeVal φ (consList pVals ρ) X)).length = mm := by simp
            have hLift := interp_liftN_consList (V := V)
              (mkPisAV cdM.idxBs (.sort (spec.resSort.eval φ)))
              ((List.range mm).map (rb.D₀.holeVal φ (consList pVals ρ) X))
              (consList pVals ρ)
            rw [hpreLen] at hLift; rw [hLift]
            obtain ⟨hD0, hmc, hψEq, hDsEv⟩ := cdM.hRoot hmm
            have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
            have hpsC : cdM.dsAs.map (interp V (consList pVals ρ)) = pVals := hDsEv ρ pVals hpLen
            have hmmD : mm < rb.D₀.k := by rw [rb.hK]; exact hmm
            have hmmN : mm < rb.D₀.N := by rw [rb.hN]; exact hmmD
            -- `mkPisAV cdM.idxBs (.sort (spec.resSort.eval φ))` has all bits ≠ 0 (via `abSyn`) and
            -- its domains match `rb.D₀.ids mm φ`!
            obtain ⟨mem2, synTy2, abSyn, hmem2, hsyn2, hnfSyn, hlbSyn, habSynLen, habSynPos, hsynDen, _, _, _, hDropEq⟩ :=
              rb.synOk mm hmm
            obtain ⟨mem0, syn0, ci0, hmem0, hsyn0, hci0, _, _, _, hds0, _, _, _, hFT0⟩ :=
              h.member_classes mm hmm
            have hmemEq : mem2 = mem0 := Option.some.inj (hmem2.symm.trans hmem0)
            subst hmemEq
            have hciEq : ci0 = cdM.ci := Option.some.inj (hci0.symm.trans cdM.hci)
            subst hciEq
            have hsynEq : synTy2 = syn0 := Option.some.inj (hsyn2.symm.trans hsyn0)
            subst hsynEq
            have hFTEq : synTy2 = cdM.formerTy := Option.some.inj (hFT0.symm.trans cdM.hFormerTy)
            have hInstEq : interp V (consList pVals ρ) (mkPisAV cdM.idxBs (.sort (spec.resSort.eval φ))) =
                interp V (consList pVals (consList pVals ρ))
                  (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
              have hsynD : denoteMeta m.acval env φ spec.nP cdM.formerTy =
                  some (mkPisAV abSyn (.sort (spec.resSort.eval φ))) := by
                rw [← hFTEq]
                exact denoteMeta_depth_of_closed m.acval_closed hnfSyn
                  (fun k => denoteMeta_closed m.acval_erase m.cval_closed hnfSyn hlbSyn hsynDen 1 k)
                  hsynDen spec.nP
              obtain ⟨_, hinstAt⟩ := uInstPisWith_eq_instPisAt cdM.ci.ds cdM.hInstTy
              obtain ⟨tyA, htyDen, hpeel⟩ :=
                Rules.denoteMeta_instPisAt_peel m.acval_closed (acval_inst_self_of m) cdM.ci.ds hinstAt
                  (Expr.WScoped.of_not_hasFvar (hFTEq ▸ hnfSyn))
                  (fun a ha => ⟨(cdM.hDsW a ha).1, (cdM.hDsW a ha).2.1⟩)
                  hsynD cdM.hDsSp
              have htyEq : tyA = mkPisAV cdM.idxBs (.sort (spec.resSort.eval φ)) :=
                Option.some.inj (htyDen.symm.trans cdM.hInstDen)
              have hAbSplit : abSyn = abSyn.take spec.nP ++ abSyn.drop spec.nP := (List.take_append_drop _ _).symm
              have htele : PiTeleAV spec.nP (mkPisAV abSyn (.sort (spec.resSort.eval φ)))
                  (((abSyn.take spec.nP).map (·.2.2)).reverse)
                  (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
                have h1 := piTeleAV_mkPisAV (abSyn.take spec.nP)
                  (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ)))
                rw [← mkPisAV_append, ← hAbSplit, List.length_take, habSynLen,
                  show min spec.nP (spec.nP + mem2.nIdx) = spec.nP by omega] at h1
                exact h1
              have hdsLen0 : cdM.dsAs.length = spec.nP := by
                rw [← denoteMetaSpine_length_eq cdM.hDsSp, hds0, h.g_params_len]
              have hpeel' := peelPis_of_piTeleAV spec.nP htele hdsLen0
              rw [hpeel] at hpeel'
              have hinstSeqEq : mkPisAV cdM.idxBs (.sort (spec.resSort.eval φ)) =
                  Ix.Kernel.Model.AnnotTerm.instSeq cdM.dsAs (cdM.dsAs.length - 1)
                    (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
                rw [← htyEq, hdsLen0]; exact Option.some.inj hpeel'
              have hI := interp_instSeq_consList (V := V) cdM.dsAs
                (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) [] (consList pVals ρ)
              simp only [consList, List.length_nil, Nat.add_zero, hpsC] at hI
              rw [hinstSeqEq, hI]
            rw [hInstEq]
            have hSynClosed : Term.bvarsBelow 0 (mkPisAV abSyn (.sort (spec.resSort.eval φ))).erase :=
              denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hnfSyn) hlbSyn hsynDen
            have hBvDrop : Term.bvarsBelow spec.nP
                (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))).erase := by
              have h1 := (bvarsBelow_mkPisAV_inv (ds := abSyn.take spec.nP)
                (b := mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ)))
                (by rw [← mkPisAV_append, List.take_append_drop]; exact hSynClosed)).2
              rw [List.length_take, habSynLen, show min spec.nP (spec.nP + mem2.nIdx) = spec.nP by omega] at h1
              simpa using h1
            have hSwapFrame : interp V (consList pVals (consList pVals ρ))
                (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) =
                interp V (consList pVals ρ)
                  (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
              refine interp_congr_noBVar _ (noBVar_of_bvarsBelow_all hBvDrop) fun idx hidx => ?_
              exact consList_get_lt pVals _ _ idx (by omega)
            rw [hSwapFrame, rb.synDropPi mm hmm hsyn2 hsynDen ρ pVals ((rb.hParamFit ρ pVals).mp hfit)]
            have hHoleEq : rb.D₀.holeVal φ (consList pVals ρ) X mm =
                lamTeleR 1 (teleOfFields (consList pVals ρ) (rb.D₀.ids mm φ))
                  (fun vs => app (X mm) (tupW (rb.D₀.u mm φ) vs)) := by
              have hgoH : ∀ (σ : Nat → V) (Fs : List AnnotTerm) (g : List V → V),
                  holeFam σ Fs g = lamTeleR 1 (teleOfFields σ Fs) g := by
                intro σ Fs; induction Fs generalizing σ with
                | nil => intro _; rfl
                | cons F Fs ih =>
                  intro g; simp only [holeFam, teleOfFields, lamTeleR_cons]
                  exact lamR_congr fun a _ => ih (cons a σ) (fun as => g (a :: as))
              exact hgoH _ _ _
            rw [hHoleEq]
            refine lamTeleR_mem 1 _ fun is his => ?_
            exact famSpace_app (hX mm hmmN) (tupW_mem ((fitsS_teleOfFields (V := V) (ρ := consList pVals ρ)).mp his))
          · have hsub : mm + 1 = k - n := by omega
            have hsnoc : cons (rb.D₀.holeVal φ (consList pVals ρ) X mm)
                (consList ((List.range mm).map (rb.D₀.holeVal φ (consList pVals ρ) X)) (consList pVals ρ)) =
                consList ((List.range (k - n)).map (rb.D₀.holeVal φ (consList pVals ρ) X)) (consList pVals ρ) := by
              rw [← hsub, List.range_succ, List.map_append, List.map_singleton, consList_append]; rfl
            rw [hsub, hsnoc]; exact ih (by omega)
      simpa [consList] using hgo k (Nat.le_refl _)
    have hSpFull : SpineFit ρ (rb.paramAs ++ holeTyAs) (pVals ++ holeVs) := hfit.append hSpH
    have hsatFull := sat_reverse_of_spineFit hSpFull
    rw [List.reverse_append, consList_append] at hsatFull
    simpa [LfpDatum.frame, rb.hK, k, holeVs] using hsatFull
  have hSat : ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
      let holeVs := (List.range k).map fun mm =>
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm
      Sat V Δ_root (consList holeVs (consList pVals ρ)) := fun ρ pVals hfit =>
    by simpa [LfpDatum.frame, rb.hK, k] using hSatOf ρ pVals hfit (rb.D₀.carrier φ (consList pVals ρ)) (lfpTuple_mem _ _ _ _)
  have hBackTargets : ∀ (mm : Nat), mm < k →
      let targ := (rootMemberTargets spec w.g).getD mm default
      let targA := AnnotTerm.mkAppN (m.acval (rb.D₀.member mm) φ)
        ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))
      Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ spec.nP targ = some targA ∧
      ∀ (ρ : Nat → V) (pVals : List V), SpineFit ρ rb.paramAs pVals →
        WellDenotedV V (consList pVals ρ) targA ∧
        interp V (consList pVals ρ) targA =
          rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm := by
    intro mm hmm
    dsimp only
    let cdM := cdOf mm hmm
    obtain ⟨hD0, hmc, hψEq, hDsEv⟩ := cdM.hRoot hmm
    obtain ⟨mem, _, ci', hmem, _, hci', _, hind', _, hds', _, _, _, _⟩ := h.member_classes mm hmm
    rw [cdM.hci] at hci'; cases hci'
    have hKey : spec.memberNames.getD mm default = rb.D₀.member mm := by
      show spec.memberNames.getD mm default = rb.D₀.names.getD mm default
      rw [rb.hNames]
    have hTargEq : (rootMemberTargets spec w.g).getD mm default =
        Expr.mkAppN (.const (rb.D₀.member mm) (spec.lps.map .param)) w.g.params := by
      have hmm' : mm < spec.members.length := hmm
      rw [← hKey]
      simp [rootMemberTargets, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hmm']
    have hMemName : rb.D₀.member mm = cdM.ci.ind := by
      have h1 := cdM.hInd; rwa [hD0, hmc] at h1
    have hTargWs : Expr.WScoped spec.nP ((rootMemberTargets spec w.g).getD mm default) := by
      rw [hTargEq]
      have go : ∀ (fn : Expr md) (ys : List (Expr md)), Expr.WScoped spec.nP fn →
          (∀ a ∈ ys, Expr.WScoped spec.nP a) → Expr.WScoped spec.nP (Expr.mkAppN fn ys) := by
        intro fn ys; induction ys generalizing fn with
        | nil => intro h0 _; exact h0
        | cons y ys ih =>
          intro hfn hys
          exact ih (.app fn y) (by simp [Expr.WScoped, hfn, hys y (.head _)])
            (fun a ha => hys a (.tail _ ha))
      exact go _ w.g.params (by simp [Expr.WScoped]) (fun d hd => (cdM.hDsW d (hds'.symm ▸ hd)).1)
    have hTargLb : ((rootMemberTargets spec w.g).getD mm default).looseBVarsBounded 0 = true := by
      rw [hTargEq]
      exact mkAppN_lb0_of_parts rfl (fun d hd => (cdM.hDsW d (hds'.symm ▸ hd)).2.1)
    have hDsAsEq : cdM.dsAs = (List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p) := by
      -- Prove directly from `cdM.hDsSp` and `rb.hParamsFvs`!
      refine List.ext_getElem (by rw [← denoteMetaSpine_length_eq cdM.hDsSp, hds', h.g_params_len]; simp)
        fun p hp1 hp2 => ?_
      have hpLt : p < spec.nP := by simp at hp2; exact hp2
      have hfvGet : w.g.params[p]? = some (w.g.params[p]'(by rw [h.g_params_len]; exact hpLt)) :=
        List.getElem?_eq_getElem (by rw [h.g_params_len]; exact hpLt)
      obtain ⟨⟨dom, hfvEq⟩, _, _, _, _, _⟩ :=
        rb.hParamsFvs p _ _ hfvGet (List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hpLt))
      obtain ⟨aa, haa, hden⟩ := denoteMetaSpine_getElem? (hds' ▸ cdM.hDsSp) p _ hfvGet
      rw [hfvEq] at hden; simp only [denoteMeta, Option.some.injEq] at hden
      have h1 : cdM.dsAs[p] = aa := Option.some.inj ((List.getElem?_eq_getElem hp1).symm.trans haa)
      simp [h1, ← hden]
    have hTargDen : denoteMeta m.acval env φ spec.nP ((rootMemberTargets spec w.g).getD mm default) =
        some (AnnotTerm.mkAppN (m.acval (rb.D₀.member mm) φ)
          ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))) := by
      rw [hTargEq, ← hDsAsEq]
      refine denoteMeta_mkAppN (by rw [← hds']; exact denoteMetaSpine_length_eq cdM.hDsSp) ?_
        (fun p a aa ha haa => ?_)
      · have hlpsM : cdM.cvC.levelParams = spec.lps := by
          obtain ⟨mem', hmem', _, _, _, _, hFM', _⟩ := h.members_stored mm hmm
          rw [hmem] at hmem'; cases hmem'
          rw [← hind', cdM.hFind] at hFM'
          have hcv : cdM.cvC = mem.cv := by
            simp only [Option.some.injEq, ConstantInfo.indInfo.injEq] at hFM'; exact hFM'.1
          rw [hcv]; exact h.member_lps mem (List.mem_of_getElem? hmem)
        simp only [denoteMeta, hMemName, cdM.hFind, ConstantInfo.toConstantVal, hlpsM,
          List.length_map, ↓reduceIte, Ix.Kernel.Level.substFn_param_self]
      · obtain ⟨aa', haa', hden⟩ := denoteMetaSpine_getElem? (hds' ▸ cdM.hDsSp) p a ha
        have hEq := Option.some.inj (haa'.symm.trans haa); subst hEq; exact hden
    refine ⟨hTargWs, hTargLb, hTargDen, fun ρ pVals hfit => ?_⟩
    have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hfit).trans rb.hParamAsLen
    have hmmD : mm < rb.D₀.k := by rw [rb.hK]; exact hmm
    have hValEq : interp V (consList pVals ρ) (AnnotTerm.mkAppN (m.acval (rb.D₀.member mm) φ)
          ((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))) =
        rb.D₀.holeVal φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ)) mm := by
      rw [← hDsAsEq, interp_mkAppN, ← List.foldl_map (f := interp V (consList pVals ρ)) (g := app),
          hDsEv ρ pVals hpLen, interp_eq_of_closed (m.cval_closed _ _) (consList pVals ρ) ρ]
      exact lfpClause_foldl_leaf_eq_holeVal u rb.hD₀in hmmD φ ρ pVals
        ((rb.hParamFit ρ pVals).mp hfit)
    obtain ⟨mem2, synTy2, abSyn, hmem2, _, _, _, habSynLen, habSynPos, _, hsynWd, hMemSyn, hTakeEq, _⟩ :=
      rb.synOk mm hmm
    have hmemEq2 : mem2 = mem := Option.some.inj (hmem2.symm.trans hmem)
    subst hmemEq2
    have hAbSplit : abSyn = abSyn.take spec.nP ++ abSyn.drop spec.nP := (List.take_append_drop _ _).symm
    have hMemSplit : interp V (consList pVals ρ) (m.acval (rb.D₀.member mm) φ) ∈ˢ
        interp V (consList pVals ρ) (mkPisAV (abSyn.take spec.nP)
          (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ)))) := by
      rw [← mkPisAV_append, ← hAbSplit, hMemName, hind']
      exact hMemSyn (consList pVals ρ)
    have hSpBvars : SpineFit (consList pVals ρ) ((abSyn.take spec.nP).map (·.2.2))
        (((List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p)).map
          (interp V (consList pVals ρ))) := by
      rw [← hDsAsEq, hDsEv ρ pVals hpLen, hTakeEq]
      exact ((lfp_closed_params_ids m (hD0 ▸ cdM.hReads) (hD0 ▸ cdM.hClause) hmmD φ).1
        ρ (consList pVals ρ) pVals).mp ((rb.hParamFit ρ pVals).mp hfit)
    have hWdApp := wellDenotedV_mkAppN_of_mkPisAV
      (ab := abSyn.take spec.nP) (B := mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ)))
      (f := m.acval (rb.D₀.member mm) φ)
      (args := (List.range spec.nP).map fun p => AnnotTerm.bvar (spec.nP - 1 - p))
      (by simp [habSynLen])
      ⟨m.acval_wellDenoted _ _ _, u.mp.acval_validV _ _ _⟩
      hMemSplit
      (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; unfold WellDenotedV; simp)
      hSpBvars
      (fun q pq hpq hq0 => by
        have hqLt : q < (abSyn.take spec.nP).length := (List.getElem?_eq_some_iff.mp hpq).1
        rw [List.getElem?_take_of_lt (by simp at hqLt; omega)] at hpq
        exact absurd hq0 (habSynPos pq (List.mem_of_getElem? hpq)))
    exact ⟨hWdApp.1, hValEq⟩
  exact ⟨⟨holeTyAs, hHoleTyLen, Δ_root, rfl, hΔLen, hHoleDen, hHoleTyWd, hCtxPrefix, hCtx, hLb, hSatOf, hSat, hBackTargets⟩⟩


/-- Reusable depth-1 container seed frame for an auxiliary class `k ≤ c < K` from `h.aux_seeds`,
consumed by BOTH `recFieldSem_exists` (Regime 3) AND Section 5.2 `NestKit`. -/
structure AuxSeedFrame {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c : Nat} (cd : ClassDatum u h φ rb c) where
  holes0 : List (Expr md)
  rpf : RootPosFrame u h φ rb holes0
  pArgs : List (Expr md)
  grpNames : List (Key md)
  cIdxs : List Nat
  instTys : List (Expr md)
  grpClsRel : Nat → Nat → Prop
  cLoc : Nat
  hcLocLt : cLoc < grpNames.length
  hGrpCLoc : grpNames.getD cLoc default = cd.ci.ind
  hGrpClsCLoc : grpClsRel cLoc c
  hGrpNodup : grpNames.Nodup
  hGrpIff : ∀ x, x ∈ grpNames ↔ x ∈ cd.capsC.all
  hCIdxsLen : cIdxs.length = grpNames.length
  hInstTysLen : instTys.length = grpNames.length
  hPArgsLen : pArgs.length = cd.ci.ds.length
  hPArgsOk : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow spec.posCtx.hi ∧
    FvarLeavesMatch (w.g.params ++ holes0) d ∧ exprMemberFree spec.memberNames d = true
  hPArgsBack : ∀ p, p < cd.ci.ds.length →
    ExprEqPW (uReplaceFVars (recNfBackMap spec.nP spec.posCtx.hi
      (rootMemberTargets spec w.g) []) (pArgs.getD p default))
      (cd.ci.ds.getD p default)
  hMems : ∀ cL, cL < grpNames.length →
    RecPosContMem (rulesJW (md := md)) env spec w.g w.memberSynTys
      spec.posCtx spec.posCtx (rootMemberTargets spec w.g)
      (rootHoleCls spec.members.length)
      cd.cvC.levelParams cd.capsC.nparams cd.ci.lvls pArgs spec.resSort
      grpNames cIdxs instTys grpClsRel cL
  mLOf : Nat → Nat
  hMLOk : ∀ cL, cL < grpNames.length →
    mLOf cL < cd.D.k ∧ cd.D.member (mLOf cL) = grpNames.getD cL default
  hMLCLoc : mLOf cLoc = cd.mc
  pArgAs : List AnnotTerm
  hPArgAsSp : DenoteMetaSpine u.mp.base2.acval env φ spec.posCtx.hi pArgs pArgAs
  contHoles : List (Expr md)
  hContHolesEq : contHoles = (List.range grpNames.length).map fun c' =>
    .fvar (spec.posCtx.hi + c') (instTys.getD c' default)
  contHoleTyAs : List AnnotTerm
  hContHoleTyLen : contHoleTyAs.length = grpNames.length
  Δ_aux : List AnnotTerm
  hΔAuxEq : Δ_aux = contHoleTyAs.reverse ++ rpf.Δ_root
  hΔAuxLen : Δ_aux.length = spec.posCtx.hi + grpNames.length
  hCtxAux : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) e →
    CtxOk u.mp.base2 φ (spec.posCtx.hi + grpNames.length) Δ_aux e
  hLbAux : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) e →
    Expr.LeavesBounded e
  hWScopedAux : ∀ {e : Expr md}, FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) e →
    Expr.WScoped (spec.posCtx.hi + grpNames.length) e
  holeVsAux : (Nat → V) → List V → List V
  hHoleVsAuxLen : ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
    (holeVsAux ρ pVals).length = spec.members.length + grpNames.length
  hSatAux : ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
    Sat V Δ_aux (consList (holeVsAux ρ pVals) (consList pVals ρ))
  hTargetsAux : ∀ r, r < spec.members.length + grpNames.length →
    ∃ targ targA,
      (recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
        cd.ci.lvls pArgs grpNames)[r]? = some targ ∧
      Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
      denoteMeta u.mp.base2.acval env φ spec.nP targ = some targA ∧
      ∀ ρ pVals, SpineFit ρ rb.paramAs pVals →
        WellDenotedV V (consList pVals ρ) targA ∧
        interp V (consList pVals ρ) targA = (holeVsAux ρ pVals).getD r pt
  hInstCurOk : ∀ (j : Nat) (ctd : CtorDatum u h φ rb cd j)
      {cvCj : ConstantVal md} {instCur : Expr md},
      env.find? ctd.x.cv.name = some (.ctorInfo cvCj cd.capsC.nparams ctd.x.nF) →
      uNestCrest grpNames cd.ci.lvls pArgs contHoles
        (cvCj.type.instantiateLevelParams cvCj.levelParams cd.ci.lvls) = some instCur →
      FvarLeavesMatch (w.g.params ++ holes0 ++ contHoles) instCur ∧
      instCur.looseBVarsBounded 0 = true ∧
      ExprEqPW (uReplaceFVars (recNfBackMap spec.nP (spec.posCtx.hi + grpNames.length)
        (recContTargets spec.nP spec.posCtx.hi (rootMemberTargets spec w.g)
          cd.ci.lvls pArgs grpNames) []) instCur) ctd.x.tyD


/-- `WellDenotedV` and exact `interp` of a class inductive application `I.{lvls} dsA' idxVars`
under any extension `consList extra (consList pVals ρ)`. -/
theorem ind_app_wd_of_classDatum {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c : Nat} (cd : ClassDatum u h φ rb c)
    {ρ : Nat → V} {pVals extra is : List V} {idxArgs : List AnnotTerm}
    (hfit : SpineFit ρ rb.paramAs pVals)
    (hIdxFit : SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is)
    (hIdxArgsLen : idxArgs.length = cd.ci.nIdx)
    (hIdxArgsWd : ∀ a ∈ idxArgs, WellDenotedV V (consList extra (consList pVals ρ)) a)
    (hIdxArgsVal : idxArgs.map (interp V (consList extra (consList pVals ρ))) = is) :
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let psC := cd.dsAs.map (interp V (consList pVals ρ))
    let σ := consList extra (consList pVals ρ)
    let term := AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind ψ)
      (cd.dsAs.map (·.liftN extra.length 0) ++ idxArgs)
    WellDenotedV V σ term ∧
    interp V σ term = app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) := by
  let m := u.mp.base2
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let psC := cd.dsAs.map (interp V (consList pVals ρ))
  let σ := consList extra (consList pVals ρ)
  obtain ⟨cvR, capsR, hfR, habR⟩ := cd.hReads cd.mc cd.hmc
  rw [cd.hInd, cd.hFind] at hfR; cases hfR
  obtain ⟨ta, ab, hta, hteq, hmap, hpos, _⟩ := habR ψ
  have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by
    rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
  have hdsWd : ∀ a ∈ cd.dsAs, WellDenotedV V (consList pVals ρ) a := (cd.hDsFit ρ pVals hfit).1
  have hpsFit : SpineFit ρ (cd.D.params ψ) psC := (cd.hDsFit ρ pVals hfit).2
  have hpsFitσ : SpineFit σ (cd.D.params ψ) psC :=
    ((lfp_closed_params_ids m cd.hReads cd.hClause cd.hmc ψ).1 ρ σ psC).mp hpsFit
  have hDparLen : (cd.D.params ψ).length = cd.ci.nPc := by
    rw [← hpsFit.length_eq, List.length_map, hdsAsLen]
  have hparsLen : (cd.D.pars cd.mc ψ).length = cd.ci.nPc := by
    rw [cd.hClause.parsLen cd.mc cd.hmc ψ, hDparLen]
  have hparsFitσ : SpineFit σ (cd.D.pars cd.mc ψ) psC := by
    refine spineFit_of_sat_reverse (by rw [List.length_map, hdsAsLen, hparsLen]) ?_
    exact cd.hClause.parsSat cd.mc cd.hmc ψ (consList psC σ) (sat_reverse_of_spineFit hpsFitσ)
  have hisFitD : SpineFit (consList psC ρ) (cd.D.ids cd.mc ψ) is :=
    ((cd.hIdxOk ρ pVals hfit).2.1 is).mp hIdxFit
  have hisFitDσ : SpineFit (consList psC σ) (cd.D.ids cd.mc ψ) is :=
    ((lfp_closed_params_ids m cd.hReads cd.hClause cd.hmc ψ).2 ρ σ psC hpsFit is).mp hisFitD
  have hIdsLen : (cd.D.ids cd.mc ψ).length = cd.ci.nIdx :=
    ((cd.hIdxOk ρ pVals hfit).2.2 is hisFitD).1.symm
  have habLen : ab.length = cd.ci.nPc + cd.ci.nIdx := by
    have := congrArg List.length hmap
    simpa [hparsLen, hIdsLen] using this
  have hargsVal : (cd.dsAs.map (·.liftN extra.length 0) ++ idxArgs).map (interp V σ) = psC ++ is := by
    rw [List.map_append, List.map_map, hIdxArgsVal]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, σ, interp_liftN, shiftE_consList]
  have hspAll : SpineFit σ (ab.map (·.2.2))
      ((cd.dsAs.map (·.liftN extra.length 0) ++ idxArgs).map (interp V σ)) := by
    rw [hmap, hargsVal]
    exact (spineFit_append_iff (by simp [psC, hdsAsLen, hparsLen])).mpr ⟨hparsFitσ, hisFitDσ⟩
  have hmemInd : interp V σ (m.acval cd.ci.ind ψ) ∈ˢ interp V σ (mkPisAV ab (.sort (cd.D.w ψ))) := by
    rw [← hteq σ]
    have hmemC := u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem cd.hFind) ψ ta hta σ
    have hnm : (ConstantInfo.indInfo cd.cvC cd.capsC).name = cd.ci.ind :=
      Ix.Kernel.Semantics.Env.find?_name cd.hFind
    rwa [← hnm]
  have hwdRes := wellDenotedV_mkAppN_of_mkPisAV
    (ab := ab) (B := .sort (cd.D.w ψ)) (ρ := σ)
    (f := m.acval cd.ci.ind ψ) (args := cd.dsAs.map (·.liftN extra.length 0) ++ idxArgs)
    (by simp [hdsAsLen, hIdxArgsLen, habLen])
    ⟨m.acval_wellDenoted _ _ _, u.mp.acval_validV _ _ _⟩
    hmemInd
    (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
        exact (wellDenotedV_liftN_consList extra (consList pVals ρ) d).mpr (hdsWd d hd)
      · exact hIdxArgsWd a h2)
    hspAll
    (fun _ p hp hp0 => absurd hp0 (hpos p (List.mem_of_getElem? hp)))
  refine ⟨hwdRes.1, ?_⟩
  show interp V σ (AnnotTerm.mkAppN (m.acval cd.ci.ind ψ)
      (cd.dsAs.map (·.liftN extra.length 0) ++ idxArgs)) = _
  rw [interp_mkAppN, ← List.foldl_map, hargsVal, List.foldl_append]
  have hIndEq : interp V σ (m.acval cd.ci.ind ψ) = interp V (consList pVals ρ) (m.acval cd.ci.ind ψ) :=
    interp_congr_bvarsBelow (pre := []) (m.acval_erase _ _ ▸ m.cval_closed _ _)
  rw [hIndEq]
  have h1 := ((cd.hIdxOk ρ pVals hfit).2.2 is hisFitD).2.2
  rw [interp_mkAppN, ← List.foldl_map] at h1
  unfold appList at h1
  simpa [m, ψ, psC] using h1

/-- `WellDenotedV` of a constructor application `C.{lvls} dsA' fVars` under any extension
`consList extra (consList pVals ρ)`. -/
theorem ctor_app_wd_of_ctorDatum {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {c j : Nat} (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    (hjD : j < cd.D.nctors cd.mc)
    {ρ : Nat → V} {pVals extra fs : List V} {fArgs : List AnnotTerm}
    (hfit : SpineFit ρ rb.paramAs pVals)
    (hFsFit : SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs)
    (hfArgsLen : fArgs.length = ctd.x.nF)
    (hfArgsWd : ∀ a ∈ fArgs, WellDenotedV V (consList extra (consList pVals ρ)) a)
    (hfArgsVal : fArgs.map (interp V (consList extra (consList pVals ρ))) = fs) :
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let σ := consList extra (consList pVals ρ)
    let term := AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name ψ)
      (cd.dsAs.map (·.liftN extra.length 0) ++ fArgs)
    WellDenotedV V σ term ∧
    interp V σ term = cd.D.inj ψ cd.mc j fs := by
  let m := u.mp.base2
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let psC := cd.dsAs.map (interp V (consList pVals ρ))
  let σ := consList extra (consList pVals ρ)
  obtain ⟨_, hCtorR⟩ := cd.hCtorReads
  obtain ⟨cvR, nPcR, nFR, hFindR, hnfR, hLpsAll, hParSatL, _⟩ := hCtorR cd.mc cd.hmc j hjD
  rw [← ctd.hCtorName, ctd.hCtorFind] at hFindR; cases hFindR
  obtain ⟨cvmC, capsmC, hFindM, hlpsEq⟩ := hLpsAll cd.mc cd.hmc
  rw [cd.hInd, cd.hFind] at hFindM; cases hFindM
  have hwfX := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind)
  have hlbX : ctd.x.cv.type.looseBVarsBounded 0 = true := hwfX.2.2.2.1
  have hnfX : ctd.x.cv.type.hasFvar = false := hwfX.1
  obtain ⟨cvTyA, hcvTyDen⟩ := u.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) ψ
  have hcvTyWd : ∀ τ, WellDenotedV V τ cvTyA :=
    u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) ψ cvTyA hcvTyDen
  obtain ⟨cvO, nPcO, nFO, hFindO, bsO, argsO, hStripO, _⟩ := cd.hOwn.ctorConcl cd.mc cd.hmc j hjD
  rw [← ctd.hCtorName, ctd.hCtorFind] at hFindO; cases hFindO
  obtain ⟨abO, bodyO, hcvEqO, habOLen, _⟩ := denoteMeta_stripPis hStripO hcvTyDen
  have hdsAsLen : cd.dsAs.length = cd.ci.nPc := by
    rw [← denoteMetaSpine_length_eq cd.hDsSp, cd.hDsLen]
  have hbvAbO : ∀ q p, abO[q]? = some p → Term.bvarsBelow q p.2.2.erase := by
    have hbvAll := denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hnfX) hlbX (hcvEqO ▸ hcvTyDen)
    have h1 := (bvarsBelow_mkPisAV hbvAll).1
    intro q p hp; simpa using h1 q p hp
  -- Show `ctd.fBs` is the `instSeq` of `abO.drop cd.ci.nPc` at `cd.dsAs`
  have hTyD : uInstPisWith cd.ci.ds
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls) = some ctd.x.tyD := by
    have hTyD0 := ctd.hRecChecked.2.1
    cases hmemC : cd.ci.member with
    | none => simpa [Ix.Kernel.targetCtorAt, hmemC] using hTyD0
    | some mc0 =>
      have hck : c < spec.members.length := Classical.byContradiction fun hge => by
        have hcLt : c < w.g.cls.length := (List.getElem?_eq_some_iff.mp cd.hci).1
        obtain ⟨ci0, _, _, _, _, _, hci0, hnone, _⟩ := h.aux_classes c (by omega) hcLt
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
      simpa [Ix.Kernel.targetCtorAt, hmemC] using hTyD0
  have hnfXInst : (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls).hasFvar = false := by
    have go : ∀ e : Expr md, e.hasFvar = false →
        (e.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls).hasFvar = false := by
      intro e; induction e with
      | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
      | fvar _ _ _ => intro hf; simp [Expr.hasFvar] at hf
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
  have hcvTyInst0 : denoteMeta m.acval env φ 0
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls) = some cvTyA := by
    rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 ctd.x.cv.type, ← hlpsEq]
    exact hcvTyDen
  have hcvTyInstD : denoteMeta m.acval env φ spec.nP
      (ctd.x.cv.type.instantiateLevelParams ctd.x.cv.levelParams cd.ci.lvls) = some cvTyA :=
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
  have htyDAEq2 : tyDA = mkPisAV ctd.fBs (AnnotTerm.mkAppN (m.acval cd.ci.ind ψ) (ctd.resParAs ++ ctd.resIdxAs)) :=
    Option.some.inj (hTyDDen0.symm.trans ctd.hTyDDen)
  obtain ⟨hfBsInstLen, hInstEq, hInstSp⟩ := mkPisAV_instSeq (V := V) cd.dsAs (abO.drop cd.ci.nPc) bodyO
  rw [hInstEq] at htyDAEq
  have hfBsEq : ctd.fBs = (abO.drop cd.ci.nPc).zipIdx.map fun p =>
      (p.1.1, p.1.2.1, Ix.Kernel.Model.AnnotTerm.instSeq cd.dsAs (cd.dsAs.length - 1 + p.2) p.1.2.2) :=
    (mkPisAV_eq_inv (by rw [ctd.hfBsLen, hfBsInstLen, List.length_drop, habOLen]; omega)
      (htyDAEq2.symm.trans htyDAEq)).1
  -- Build `SpineFit σ (abO.map (·.2.2)) (psC ++ fs)`
  obtain ⟨hpaWd, hpsFit⟩ := cd.hDsFit ρ pVals hfit
  have hpsFitσ : SpineFit σ (cd.D.params ψ) psC :=
    ((lfp_closed_params_ids m cd.hReads cd.hClause cd.hmc ψ).1 ρ σ psC).mp hpsFit
  have hSatC : Sat V ((abO.take cd.ci.nPc).map (·.2.2)).reverse (consList psC σ) :=
    hParSatL ψ abO bodyO (hcvEqO ▸ hcvTyDen) (by omega) _ (sat_reverse_of_spineFit hpsFitσ)
  have hSpPar : SpineFit σ ((abO.take cd.ci.nPc).map (·.2.2)) psC :=
    spineFit_of_sat_reverse (by simp [psC, hdsAsLen, habOLen]) hSatC
  have hSpFs0 : SpineFit (consList psC (consList pVals ρ)) ((abO.drop cd.ci.nPc).map (·.2.2)) fs :=
    (hInstSp (consList pVals ρ) fs).mp (hfBsEq ▸ hFsFit)
  have hSpFs : SpineFit (consList psC σ) ((abO.drop cd.ci.nPc).map (·.2.2)) fs := by
    refine (spineFit_congr_bvarsBelow (pre := psC) (ρ₁ := consList pVals ρ) (ρ₂ := σ)
      fun i d hd => ?_).mp hSpFs0
    rw [List.getElem?_map, List.getElem?_drop] at hd
    cases hp : abO[cd.ci.nPc + i]? with
    | none => simp [hp] at hd
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq] at hd; subst hd
      have := hbvAbO (cd.ci.nPc + i) p hp
      rwa [show psC.length + i = cd.ci.nPc + i by simp [psC, hdsAsLen]]
  have hargsVal : (cd.dsAs.map (·.liftN extra.length 0) ++ fArgs).map (interp V σ) = psC ++ fs := by
    rw [List.map_append, List.map_map, hfArgsVal]
    congr 1
    apply List.map_congr_left
    intro a _; simp only [Function.comp_apply, σ, interp_liftN, shiftE_consList]
  have hSpAll : SpineFit σ (abO.map (·.2.2))
      ((cd.dsAs.map (·.liftN extra.length 0) ++ fArgs).map (interp V σ)) := by
    rw [hargsVal, hsplitO, List.map_append]
    exact (spineFit_append_iff (by simp [psC, hdsAsLen, habOLen])).mpr ⟨hSpPar, hSpFs⟩
  have hmemCtor : interp V σ (m.acval ctd.x.cv.name ψ) ∈ˢ interp V σ (mkPisAV abO bodyO) := by
    rw [← hcvEqO]
    have hmemC := u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem ctd.hCtorFind) ψ cvTyA hcvTyDen σ
    have hnm : (ConstantInfo.ctorInfo ctd.x.cv cd.ci.nPc ctd.x.nF).name = ctd.x.cv.name :=
      Ix.Kernel.Semantics.Env.find?_name ctd.hCtorFind
    rwa [← hnm]
  have hwdRes := wellDenotedV_mkAppN_of_mkPisAV_wd
    (hcvEqO ▸ hcvTyWd σ)
    (by simp [hdsAsLen, hfArgsLen, habOLen])
    ⟨m.acval_wellDenoted _ _ _, u.mp.acval_validV _ _ _⟩
    hmemCtor
    (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
        exact (wellDenotedV_liftN_consList extra (consList pVals ρ) d).mpr (hpaWd d hd)
      · exact hfArgsWd a h2)
    hSpAll
  refine ⟨hwdRes.1, ?_⟩
  show interp V σ (AnnotTerm.mkAppN (m.acval ctd.x.cv.name ψ)
      (cd.dsAs.map (·.liftN extra.length 0) ++ fArgs)) = _
  rw [interp_mkAppN, ← List.foldl_map, hargsVal]
  have hCtorEq : interp V σ (m.acval ctd.x.cv.name ψ) = interp V ρ (m.acval ctd.x.cv.name ψ) :=
    interp_congr_bvarsBelow (pre := []) (m.acval_erase _ _ ▸ m.cval_closed _ _)
  rw [hCtorEq]
  exact ((ctd.hSem ρ pVals hfit).2.2.2.1 fs hFsFit).2.2.2

omit [SetTheory V] in
theorem take_zipIdx {α : Type _} :
    ∀ (l : List α) (n k : Nat), (l.zipIdx k).take n = (l.take n).zipIdx k
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | a :: l, n + 1, k => by
    simp only [List.zipIdx_cons, List.take_succ_cons, take_zipIdx l n (k + 1)]

/-- Bundled readings and semantics of `w.g.pre`, motive/minor slots, and `classGenRecTy w.g c`
across all `c < w.g.cls.length` and all 3 Type Arms of `UniformRecsProof.recs_ok`. -/
structure PrefixAndRecTyData {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ) where
  cdOf : (c : Nat) → c < w.g.cls.length → ClassDatum u h φ rb c
  hCtorsLen : ∀ c (hc : c < w.g.cls.length),
    (w.g.ctors.getD c []).length = (cdOf c hc).D.nctors (cdOf c hc).mc
  ctdOf : (c : Nat) → (hc : c < w.g.cls.length) → (j : Nat) →
    j < (w.g.ctors.getD c []).length → CtorDatum u h φ rb (cdOf c hc) j
  rfsOf : (c : Nat) → (hc : c < w.g.cls.length) → (j : Nat) →
    (hj : j < (w.g.ctors.getD c []).length) → (i t tl : Nat) →
    i < (ctdOf c hc j hj).x.nF → (ht : t < w.g.cls.length) →
    (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
    RecFieldSem u h φ rb (cdOf c hc) (ctdOf c hc j hj) i t tl (cdOf t ht)
  minSlotOf : (c : Nat) → (hc : c < w.g.cls.length) → (j : Nat) →
    j < (w.g.ctors.getD c []).length → Nat
  hMinSlotOf : ∀ c (hc : c < w.g.cls.length) j (hj : j < (w.g.ctors.getD c []).length),
    minSlotOf c hc j hj < w.g.slots.length ∧
    (∃ ihs, w.g.slots[minSlotOf c hc j hj]? =
      some (.minor c (ctdOf c hc j hj).x.cv.name ihs)) ∧
    (cdOf c hc).mSlot < minSlotOf c hc j hj ∧
    (∀ (i t tl : Nat), (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
      ∀ ht : t < w.g.cls.length, (cdOf t ht).mSlot < minSlotOf c hc j hj)
  hFindCtor : ∀ c (hc : c < w.g.cls.length) j (hj : j < (w.g.ctors.getD c []).length),
    (w.g.ctors.getD c []).find? (·.cv.name == (ctdOf c hc j hj).x.cv.name) =
      some (ctdOf c hc j hj).x
  preBs : List (Nat × Nat × AnnotTerm)
  hPreLen : w.g.pre.length = preBs.length
  hPreLenEq : preBs.length = spec.nP + w.g.slots.length
  hPreOk : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
    w.g.pre[i]? = some b → preBs[i]? = some p →
    p.1 = 0 ∧ p.2.1 = pwBit φ b.2.pw ∧ p.2.1 = pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim) ∧
    b.1.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ i b.1 = some p.2.2
  hPrePar : ∀ i, i < spec.nP →
    preBs[i]? = some (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), rb.paramAs.getD i default)
  hMotSlot : ∀ c (hc : c < w.g.cls.length),
    let cd := cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    ∃ motA, preBs[spec.nP + cd.mSlot]? = some (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), motA) ∧
      ∀ (ρ : Nat → V) (pVals slotVs : List V),
        SpineFit ρ rb.paramAs pVals → slotVs.length = cd.mSlot →
        let psC := cd.dsAs.map (interp V (consList pVals ρ))
        let ρc := consList psC ρ
        WellDenotedV V (consList slotVs (consList pVals ρ)) motA ∧
        interp V (consList slotVs (consList pVals ρ)) motA =
          piTeleR 1 (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR 1 (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) fun _ =>
              (univ (w.g.elim.eval φ) : V))
  hMinSlot : ∀ c (hc : c < w.g.cls.length) j (hj : j < (w.g.ctors.getD c []).length),
    let cd := cdOf c hc
    let ctd := ctdOf c hc j hj
    let s := minSlotOf c hc j hj
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
    let ℓ := w.g.elim.eval φ
    let recs := (List.range ctd.x.nF).filterMap fun i =>
      match ctd.x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    ∃ minA, preBs[spec.nP + s]? = some (0, bit, minA) ∧
      ∀ (ρ : Nat → V) (preVals : List V),
        SpineFit ρ ((preBs.take (spec.nP + s)).map (·.2.2)) preVals →
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        WellDenotedV V (consList preVals ρ) minA ∧
        interp V (consList preVals ρ) minA =
          piTeleR ℓ (teleOfFields σB (ctd.fBs.map (·.2.2))) (fun fs =>
            let recTys : List V := recs.map fun (i, t, tl) =>
              if hRec : i < ctd.x.nF ∧ t < w.g.cls.length ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
                let rfs := rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
                let cdT := cdOf t hRec.2.1
                let motT := slotVs.getD cdT.mSlot pt
                piTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) (fun xs =>
                  appList motT
                    (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                      [appList (fs.getD i pt) xs]))
              else pt
            recTys.foldr (fun A acc => piR ℓ A fun _ => acc)
              (appList (slotVs.getD cd.mSlot pt)
                (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψ cd.mc j fs])))
  gtyOf : (c : Nat) → c < w.g.cls.length → Expr md
  gtyAOf : (c : Nat) → c < w.g.cls.length → AnnotTerm
  sUniv : Nat
  hRecTy : ∀ c (hc : c < w.g.cls.length),
    let cd := cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let ℓ := w.g.elim.eval φ
    Ix.Kernel.classGenRecTy w.g c = some (gtyOf c hc) ∧
    (gtyOf c hc).hasFvar = false ∧
    (gtyOf c hc).looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ 0 (gtyOf c hc) = some (gtyAOf c hc) ∧
    Term.bvarsBelow 0 (gtyAOf c hc).erase ∧
    (∀ ρ : Nat → V, WellDenotedV V ρ (gtyAOf c hc)) ∧
    (∀ ρ : Nat → V, interp V ρ (gtyAOf c hc) ∈ˢ (univ sUniv : V)) ∧
    (∀ ρ : Nat → V,
      interp V ρ (gtyAOf c hc) =
        piTeleR ℓ (teleOfFields ρ (preBs.map (·.2.2))) (fun preVals =>
          let pVals := preVals.take spec.nP
          let slotVs := preVals.drop spec.nP
          let psC := cd.dsAs.map (interp V (consList pVals ρ))
          let ρc := consList psC ρ
          piTeleR ℓ (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR ℓ (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
              appList (slotVs.getD cd.mSlot pt) (is ++ [y]))))) ∧
    (∃ r tyRA, spec.recs[c]? = some r ∧
      denoteMeta u.mp.base2.acval env φ 0 r.cv.type = some tyRA ∧
      ∀ ρ : Nat → V, WellDenotedV V ρ tyRA ∧
        interp V ρ tyRA = interp V ρ (gtyAOf c hc))
  hGtyAShape : ∀ c (hc : c < w.g.cls.length),
    let cd := cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
    gtyAOf c hc =
      mkPisAV
        (preBs ++
         (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN w.g.slots.length p.2)) ++
         [(0, bit, AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind ψ)
           (cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
             (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))])
        (AnnotTerm.mkAppN
          (.bvar (preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot)))
          ((List.range cd.ci.nIdx).map (fun i => AnnotTerm.bvar (cd.ci.nIdx - i)) ++ [.bvar 0]))


/-- For ANY class `t < K` (root member OR outside container), a recursive field `(i, t, tl)`
evaluated at a fitting field prefix `vs` and fitting telescope `xs` has its index arguments
fitting `cdT.idxBs` AND its application `appList fVal xs` inside `cdT.D.carrier`. -/
theorem recFieldSem_idx_fit {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {c j i t tl : Nat} {cd : ClassDatum u h φ rb c} {ctd : CtorDatum u h φ rb cd j}
    {cdT : ClassDatum u h φ rb t} (rfs : RecFieldSem u h φ rb cd ctd i t tl cdT)
    (hi : i < ctd.x.nF)
    {ρ : Nat → V} {pVals vs xs : List V}
    (hpFit : SpineFit ρ rb.paramAs pVals)
    (hVsFit : SpineFit (consList pVals ρ) ((ctd.fBs.take i).map (·.2.2)) vs)
    (hXsFit : SpineFit (consList vs (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) :
    let σB := consList pVals ρ
    let σX := consList xs (consList vs σB)
    let isT := rfs.idxAs0.map (interp V σX)
    let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
    let psCT := cdT.dsAs.map (interp V σB)
    SpineFit σB (cdT.idxBs.map (·.2.2)) isT ∧
    (∀ fVal : V, fVal ∈ˢ interp V (consList vs σB) (ctd.fBs.getD i default).2.2 →
      appList fVal xs ∈ˢ app (cdT.D.carrier ψT (consList psCT ρ) cdT.mc) (tupW (cdT.D.u cdT.mc ψT) isT)) := by
  let m := u.mp.base2
  let σB := consList pVals ρ
  let σX := consList xs (consList vs σB)
  let isT := rfs.idxAs0.map (interp V σX)
  let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
  let psCT := cdT.dsAs.map (interp V σB)
  have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hpFit).trans rb.hParamAsLen
  have hvsLen : vs.length = i := by
    rw [hVsFit.length_eq, List.length_map, List.length_take, ctd.hfBsLen]; omega
  have hxsLen : xs.length = tl := by rw [hXsFit.length_eq, List.length_map, rfs.hxBsLen]
  obtain ⟨hTargWd, hTargEq⟩ := rfs.hFieldSem ρ pVals hpFit vs hVsFit
  have hLeafWd := (wellDenotedV_mkPisAV_elim hTargWd).2.1 xs hXsFit
  have hdsTLen : cdT.dsAs.length = cdT.ci.nPc := by
    rw [← denoteMetaSpine_length_eq cdT.hDsSp, cdT.hDsLen]
  have hconsEq : σX = consList (vs ++ xs) σB := by simp [σX, consList_append]
  have hvxLen : (vs ++ xs).length = i + tl := by simp [hvsLen, hxsLen]
  have hLeafArgsVal : (cdT.dsAs.map (·.liftN (i + tl) 0) ++ rfs.idxAs0).map (interp V σX) =
      psCT ++ isT := by
    rw [List.map_append, List.map_map]
    congr 1; apply List.map_congr_left; intro d _
    simp only [Function.comp_apply, hconsEq, ← hvxLen, interp_liftN, shiftE_consList, σB]
  have hisFit : SpineFit σB (cdT.idxBs.map (·.2.2)) isT := by
    by_cases htk : t < spec.members.length
    · obtain ⟨hDTeq, hmcTEq, hψTEq, hdsTEq⟩ := cdT.hRoot htk
      obtain ⟨mem, _, ci0, hmem0, _, hci0, _, hind0, _, _, hnPc0, hnIdx0, _, _⟩ := h.member_classes t htk
      rw [cdT.hci] at hci0; cases hci0
      obtain ⟨mem', _, abSyn, hmem', _, _, _, habSynLen, habSynPos, _, _, hmemAc, _, hsynDrop⟩ :=
        rb.synOk t htk
      rw [hmem0] at hmem'; cases hmem'
      have hIndEq : interp V σX (m.acval cdT.ci.ind ψT) = interp V ρ (m.acval cdT.ci.ind ψT) :=
        interp_congr_bvarsBelow (pre := []) (m.acval_erase _ _ ▸ m.cval_closed _ _)
      have hmemT : interp V σX (m.acval cdT.ci.ind ψT) ∈ˢ
          interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) := by
        have hψ0' : ψT = φ := hψTEq
        rw [hIndEq, hind0, hψ0']; exact hmemAc ρ
      have hspAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := ρ) (ab := abSyn)
        (ret := .sort (spec.resSort.eval φ))
        (by rw [List.length_append, List.length_map, hdsTLen, rfs.hidxAsLen, habSynLen, hnPc0, hnIdx0])
        habSynPos hLeafWd.1 hmemT
      rw [hLeafArgsVal] at hspAll
      simp only [psCT, σB, hdsTEq ρ pVals hpLen] at hspAll
      rw [← List.take_append_drop spec.nP abSyn, List.map_append] at hspAll
      have hspSplit := (spineFit_append_iff
        (by rw [List.length_map, List.length_take, habSynLen, hpLen]; omega)).mp hspAll
      have hisTFitD : SpineFit σB (rb.D₀.ids t φ) isT :=
        ((hsynDrop ρ pVals ((rb.hParamFit ρ pVals).mp hpFit)).1 _).mp hspSplit.2
      have h1 := (cdT.hIdxOk ρ pVals hpFit).2.1 isT
      rw [hDTeq, hmcTEq, hψTEq, hdsTEq ρ pVals hpLen] at h1
      exact h1.mpr hisTFitD
    · have hge : spec.members.length ≤ t := Nat.le_of_not_lt htk
      obtain ⟨cvR, capsR, hfR, habR⟩ := cdT.hReads cdT.mc cdT.hmc
      rw [cdT.hInd, cdT.hFind] at hfR; cases hfR
      obtain ⟨ta, ab, hta, hteq, hmap, hpos, _⟩ := habR ψT
      have hpsFit : SpineFit ρ (cdT.D.params ψT) psCT := (cdT.hDsFit ρ pVals hpFit).2
      have hDparLen : (cdT.D.params ψT).length = cdT.ci.nPc := by
        rw [← hpsFit.length_eq, List.length_map, hdsTLen]
      have hparsLen : (cdT.D.pars cdT.mc ψT).length = cdT.ci.nPc := by
        rw [cdT.hClause.parsLen cdT.mc cdT.hmc ψT, hDparLen]
      have hIdsLen : (cdT.D.ids cdT.mc ψT).length = cdT.ci.nIdx := (cdT.hAux hge).1.symm
      have habLen : ab.length = cdT.ci.nPc + cdT.ci.nIdx := by
        have := congrArg List.length hmap; simpa [hparsLen, hIdsLen] using this
      have hmemInd : interp V σX (m.acval cdT.ci.ind ψT) ∈ˢ
          interp V σX (mkPisAV ab (.sort (cdT.D.w ψT))) := by
        rw [← hteq σX]
        have hmemC := u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem cdT.hFind) ψT ta hta σX
        have hnm : (ConstantInfo.indInfo cdT.cvC cdT.capsC).name = cdT.ci.ind :=
          Ix.Kernel.Semantics.Env.find?_name cdT.hFind
        rwa [← hnm]
      have hspAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := σX) (ab := ab)
        (ret := .sort (cdT.D.w ψT))
        (by rw [List.length_append, List.length_map, hdsTLen, rfs.hidxAsLen, habLen])
        hpos hLeafWd.1 hmemInd
      rw [hLeafArgsVal, hmap] at hspAll
      have hspSplit := (spineFit_append_iff
        (by rw [hparsLen, List.length_map, hdsTLen])).mp hspAll
      have hisFitD : SpineFit (consList psCT ρ) (cdT.D.ids cdT.mc ψT) isT :=
        ((lfp_closed_params_ids m cdT.hReads cdT.hClause cdT.hmc ψT).2 ρ σX psCT hpsFit isT).mpr
          hspSplit.2
      exact ((cdT.hIdxOk ρ pVals hpFit).2.1 isT).mpr hisFitD
  refine ⟨hisFit, fun fVal hfVal => ?_⟩
  rw [hTargEq] at hfVal
  have happMem := appList_mem_of_mem_mkPisAV hfVal hTargWd.2 hXsFit
  have hIdxWd : ∀ a ∈ rfs.idxAs0, WellDenotedV V σX a := fun a ha =>
    wellDenotedV_mkAppN_args hLeafWd a (List.mem_append_right _ ha)
  have hIndApp := ind_app_wd_of_classDatum u h φ rb cdT (extra := vs ++ xs) hpFit hisFit
    rfs.hidxAsLen (by rw [← hconsEq]; exact hIdxWd) (by rw [← hconsEq])
  have hIndEq := hIndApp.2
  rw [hvxLen, ← hconsEq] at hIndEq
  rwa [← hIndEq]


/-- The `pVals` slice of a fitting prefix spine fits `rb.paramAs`. -/
theorem spineFit_paramAs_of_pre {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    (pr : PrefixAndRecTyData u h φ rb)
    {ρ : Nat → V} {preVals : List V}
    (hpreFit : SpineFit ρ (pr.preBs.map (·.2.2)) preVals) :
    SpineFit ρ rb.paramAs (preVals.take spec.nP) := by
  have hTakeMap : (pr.preBs.take spec.nP).map (·.2.2) = rb.paramAs := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, pr.hPreLenEq, rb.hParamAsLen]; omega
    · intro i h1 h2
      have hilt : i < spec.nP := rb.hParamAsLen ▸ h2
      rw [List.getElem_map, List.getElem_take]
      have hp := pr.hPrePar i hilt
      have hget : pr.preBs[i]'(by rw [pr.hPreLenEq]; omega) =
          (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), rb.paramAs.getD i default) :=
        Option.some.inj ((List.getElem?_eq_getElem (by rw [pr.hPreLenEq]; omega)).symm.trans hp)
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  have h0 := spineFit_take (i := spec.nP) hpreFit (by rw [List.length_map, pr.hPreLenEq]; omega)
  rwa [← List.map_take, hTakeMap] at h0



/-- Type of the unified block induction principle (`block_rec_induction`) over all classes
`c < w.g.cls.length`, used to decouple `BlockRecAlgebraLeaf` from `BlockRecIndFlat`/`BlockRecIndNested`. -/
abbrev BlockRecInd {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb) : Prop :=
  ∀ {ρ : Nat → V} {pVals : List V} (_hpFit : SpineFit ρ rb.paramAs pVals)
    (P : Nat → List V → V → Prop)
    (_hStep : ∀ (c : Nat) (hc : c < w.g.cls.length)
        (j : Nat) (hj : j < (w.g.ctors.getD c []).length) (fs : List V),
      let cd := pr.cdOf c hc
      let ctd := pr.ctdOf c hc j hj
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      SpineFit (consList pVals ρ) (ctd.fBs.map (·.2.2)) fs →
      (∀ (i t tl : Nat) (hi : i < ctd.x.nF) (ht : t < w.g.cls.length)
          (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t tl)),
        let rfs := pr.rfsOf c hc j hj i t tl hi ht hkind
        ∀ xs : List V, SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs →
          P t (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ)))))
            (appList (fs.getD i pt) xs)) →
      P c (ctd.resIdxAs.map (interp V (consList fs (consList pVals ρ))))
        (cd.D.inj ψ cd.mc j fs)),
    ∀ (c : Nat) (hc : c < w.g.cls.length) (is : List V) (y : V),
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is →
      y ∈ˢ app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) →
      P c is y

end BlockRecDefs

end Ix.Kernel.Model.Uniform
