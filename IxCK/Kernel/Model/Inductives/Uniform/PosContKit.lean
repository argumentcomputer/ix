module

public import IxCK.Kernel.Model.Inductives.Uniform.PosDerivJ
public import IxCK.Kernel.Model.Inductives.Uniform.SetModel
public import IxCK.Kernel.Model.Levels
public import IxCK.Kernel.Model.Annot.BitClosed
public import IxCK.Kernel.Model.Rules.InferSoundKit
public import IxCK.Kernel.Model.Inductives.StructEntryKit
public import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Model.IndSubst
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.Inductives.FixRecRead

@[expose] public section

/-!
# Nested-container positivity kit (`PosContKit`)

Self-contained semantic and syntactic kit supporting the `.cont` branch of
mutual `posFieldD_accJ` / `posTeleD_accJ` in `PosTeleAcc.lean`:

1. `ContCoverAt`: optional container coverage witness (vacuous when `ctx.sort = none`,
   instantiated from any `EnvModelU` via `ContCoverAt.ofEnvModelU`).
2. `spineFit_of_wellDenoted_mkAppN_pi`: extracts `SpineFit` and argument `WellDenotedV`
   from a graded `AnnotTerm.mkAppN` against a nonzero-bit `mkPisAV` type.
3. `denoteMeta_uInstPisWith_former`: frames, types, and interprets a container member's
   instantiated type `instTy = uInstPisWith pArgs (cvCm.type.instantiateLevelParams ...)`,
   proving `D.holeVal ∈ˢ interp instTyA`.
4. `uNestCrest_eq_replaceFVars_canon`: relates `Positivity.lean`'s `uNestCrest` at
   `grpNames` and `us` to `LfpCtorReads`'s canonical crest `A_cj` under Gate G2
   (`uNestOcc D.names 0 0 A_cj = false`).
5. `uReplaceFVars_frame_ctxOk` & `denoteMeta_uReplaceFVars_agree`: frames, checks
   `CtxOk`, and equates the interpretation of `uReplaceFVars` on `A_cj`'s domains and
   result indices at `consList holeVals ρ_base` with `A_cj` at `D.frame ψC ρp Y`.
6. `FrameRel.proj` & `R_joint`: projects the enclosing frame relation `R` from depth `dep`
   to `ctxBase.hi` and lifts it with container tuple frames `InTupleSpace`, preserving
   `Symm`, `AgreesOff`, `Sat`, and `RichOn`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  IndCaps BinderMeta)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Optional container coverage (`ContCoverAt`) -/

/-- Container coverage witness at `(m, ctx, φ, w)`: vacuous when `ctx.sort = none`
(flat blocks, `TransferExperiment`), and instantiated directly from any `EnvModelU`
or `EnvModelUEx ... ctx.names` (e.g., at `envAfterFormers`) when `ctx.sort = some bs`. -/
def ContCoverAt {env : Env md} (m : EnvModel V env) (ctx : PosCtx md)
    (φ : LevelParam → Nat) (w : Nat) : Prop :=
  ∀ bs, ctx.sort = some bs →
    Level.eval φ bs = w ∧
    (∀ c ∈ env.consts, ∀ ψ : LevelParam → Nat,
      (∃ ta, denoteMeta m.acval env ψ 0 c.toConstantVal.type = some ta) ∧
      ∀ ta, denoteMeta m.acval env ψ 0 c.toConstantVal.type = some ta →
        (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
        (∀ ρ : Nat → V, interp V ρ (m.acval c.name ψ) ∈ˢ interp V ρ ta)) ∧
    ∃ (lfpBlocks : List (LfpDatum V md)) (ex : List (Key md)),
      (∀ n ∈ ex, n ∈ ctx.names) ∧
      (∀ D ∈ lfpBlocks,
        LfpClause m.acval D ∧ LfpStored env D ∧
        LfpReads m.acval env D ∧ LfpCtorReads m.acval env D) ∧
      LfpCoverEx env lfpBlocks ex

theorem ContCoverAt.none {env : Env md} {m : EnvModel V env} {ctx : PosCtx md}
    {φ : LevelParam → Nat} {w : Nat} (h : ctx.sort = none) :
    ContCoverAt m ctx φ w :=
  fun _ hs => by rw [h] at hs; exact nomatch hs

theorem ContCoverAt.ofEnvModelUEx {μ : CheckMode} {env : Env md} {ex : List (Key md)}
    (u : EnvModelUEx V μ env ex) {ctx : PosCtx md} {φ : LevelParam → Nat} {w : Nat}
    (hex : ∀ n ∈ ex, n ∈ ctx.names)
    (hs : ∀ bs, ctx.sort = some bs → Level.eval φ bs = w) :
    ContCoverAt u.mp.base2 ctx φ w :=
  fun bs hbs =>
    ⟨hs bs hbs,
     fun c hc ψ => ⟨u.mp.type_reads c hc ψ,
       fun ta hta => ⟨u.mp.type_wellDenotedV c hc ψ ta hta, u.mp.mem_type c hc ψ ta hta⟩⟩,
     u.lfpBlocks, ex, hex, u.lfp_ok, u.lfpCover⟩

theorem ContCoverAt.ofEnvModelU {μ : CheckMode} {env : Env md} (u : EnvModelU V μ env)
    {ctx : PosCtx md} {φ : LevelParam → Nat} {w : Nat}
    (hs : ∀ bs, ctx.sort = some bs → Level.eval φ bs = w) :
    ContCoverAt u.mp.base2 ctx φ w :=
  ContCoverAt.ofEnvModelUEx u (fun _ h => nomatch h) hs

theorem ContCoverAt.of_sort_eq {env : Env md} {m : EnvModel V env} {ctx ctx' : PosCtx md}
    {φ : LevelParam → Nat} {w : Nat} (hnames : ctx'.names = ctx.names) (h : ctx'.sort = ctx.sort)
    (hc : ContCoverAt m ctx φ w) : ContCoverAt m ctx' φ w := fun bs hbs => by
  obtain ⟨h1, h2, lfpBlocks, ex, hex, hok, hcov⟩ := hc bs (h ▸ hbs)
  exact ⟨h1, h2, lfpBlocks, ex, fun n hn => hnames ▸ hex n hn, hok, hcov⟩

/-! ## 2. `SpineFit` from graded `AnnotTerm.mkAppN` against `mkPisAV` -/

theorem dom_sub_of_mem_piSet {A A₀ f : V} {B B₀ : V → V}
    (hf₀ : f ∈ˢ piSet A₀ B₀) (hf : f ∈ˢ piSet A B) :
    ∀ x, x ∈ˢ A → x ∈ˢ A₀ := by
  intro x hx
  obtain ⟨y, hy, -⟩ := (mem_piSet.mp hf).2 x hx
  obtain ⟨x', hx', _, _, hp⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hf₀).1 _ hy)
  obtain ⟨rfl, _⟩ := kpair_inj hp
  exact hx'

theorem wellDenotedV_mkAppN_inv {ρ : Nat → V} :
    ∀ {f : AnnotTerm} {as : List AnnotTerm},
      WellDenotedV V ρ (AnnotTerm.mkAppN f as) →
      WellDenotedV V ρ f ∧ ∀ a ∈ as, WellDenotedV V ρ a
  | _, [], h => ⟨h, fun _ ha => nomatch ha⟩
  | f, a :: as, h => by
    dsimp only [AnnotTerm.mkAppN] at h
    obtain ⟨hfa, hrest⟩ := wellDenotedV_mkAppN_inv h
    have hwd : WellDenoted V ρ f ∧ WellDenoted V ρ a := by
      have h1 := WellDenoted_app V ρ f a ▸ hfa.1
      exact ⟨h1.1, h1.2.1⟩
    have hav : AnnotValid V ρ f ∧ AnnotValid V ρ a := by
      have h2 := AnnotValid_app V ρ f a ▸ hfa.2
      exact ⟨h2.1, h2.2⟩
    refine ⟨⟨hwd.1, hav.1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hwd.2, hav.2⟩
    · exact hrest x hx

/-- Generalized version separating argument frame `ρ` from telescope frame `σ`. -/
theorem spineFit_of_wellDenoted_mkAppN_pi_gen {ρ : Nat → V} :
    ∀ {σ : Nat → V} {ab : List (Nat × Nat × AnnotTerm)} {ret f : AnnotTerm} {as : List AnnotTerm},
      as.length = ab.length →
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      WellDenoted V ρ (AnnotTerm.mkAppN f as) →
      interp V ρ f ∈ˢ interp V σ (mkPisAV ab ret) →
      SpineFit σ (ab.map (·.2.2)) (as.map (interp V ρ))
  | _, [], _, _, [], _, _, _, _ => trivial
  | _, _ :: _, _, _, [], h, _, _, _ => by simp at h
  | _, [], _, _, _ :: _, h, _, _, _ => by simp at h
  | σ, (u, v, A) :: ab, ret, f, a :: as, hlen, hpos, hwd, hmem => by
    have hv : v ≠ 0 := hpos (u, v, A) List.mem_cons_self
    have hmem' : interp V ρ f ∈ˢ
        piSet (interp V σ A) (fun x => interp V (cons x σ) (mkPisAV ab ret)) := by
      simpa only [mkPisAV, interp_pi, piR, if_neg hv] using hmem
    have hwdApp : WellDenoted V ρ (.app f a) := by
      have go : ∀ {g : AnnotTerm} {ys : List AnnotTerm},
          WellDenoted V ρ (AnnotTerm.mkAppN g ys) → WellDenoted V ρ g := by
        intro g ys
        induction ys generalizing g with
        | nil => exact id
        | cons y ys ih =>
          intro hg
          exact (WellDenoted_app V ρ g y ▸ ih hg).1
      exact go hwd
    obtain ⟨_, _, v', A', B', hf', ha', _⟩ := WellDenoted_app V ρ f a ▸ hwdApp
    have hv' : v' ≠ 0 := by
      intro h0; subst h0
      simp only [piR, ite_true] at hf'
      exact ne_pt_of_mem_piSet hmem' (eq_pt_of_mem_univZero (truthVal_mem_univZero _) hf')
    have hfPi : interp V ρ f ∈ˢ piSet A' B' := by
      simpa only [piR, if_neg hv'] using hf'
    have haMem : interp V ρ a ∈ˢ interp V σ A :=
      dom_sub_of_mem_piSet hmem' hfPi _ ha'
    have happMem : interp V ρ (.app f a) ∈ˢ
        interp V (cons (interp V ρ a) σ) (mkPisAV ab ret) := by
      rw [interp_app]
      exact app_mem_of_mem_piSet hmem' haMem
    exact ⟨haMem, spineFit_of_wellDenoted_mkAppN_pi_gen (by simpa using hlen)
      (fun d hd => hpos d (.tail _ hd)) hwd happMem⟩

/-- A graded `AnnotTerm.mkAppN f as` where `f` inhabits a nonzero-bit `mkPisAV ab ret`
fits the domain list `ab.map (·.2.2)`. -/
theorem spineFit_of_wellDenoted_mkAppN_pi {ρ : Nat → V}
    {ab : List (Nat × Nat × AnnotTerm)} {ret f : AnnotTerm} {as : List AnnotTerm}
    (hlen : as.length = ab.length) (hpos : ∀ d ∈ ab, d.2.1 ≠ 0)
    (hwd : WellDenoted V ρ (AnnotTerm.mkAppN f as))
    (hmem : interp V ρ f ∈ˢ interp V ρ (mkPisAV ab ret)) :
    SpineFit ρ (ab.map (·.2.2)) (as.map (interp V ρ)) :=
  spineFit_of_wellDenoted_mkAppN_pi_gen hlen hpos hwd hmem

theorem spineFit_append_inv :
    ∀ {ρ : Nat → V} {Fs Gs : List AnnotTerm} {as bs : List V},
      as.length = Fs.length →
      SpineFit ρ (Fs ++ Gs) (as ++ bs) →
      SpineFit ρ Fs as ∧ SpineFit (consList as ρ) Gs bs
  | _, [], _, [], _, _, h => ⟨trivial, h⟩
  | _, _ :: _, _, [], _, hlen, _ => by simp at hlen
  | _, [], _, _ :: _, _, hlen, _ => by simp at hlen
  | ρ, F :: Fs, Gs, a :: as, bs, hlen, ⟨ha, hrest⟩ => by
    obtain ⟨h1, h2⟩ := spineFit_append_inv (by simpa using hlen) hrest
    exact ⟨⟨ha, h1⟩, h2⟩

theorem denoteMetaSpine_append_inv {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {xs ys : List (Expr md)} {zs : List AnnotTerm},
      DenoteMetaSpine acval env φ d (xs ++ ys) zs →
      ∃ xas yas, zs = xas ++ yas ∧
        DenoteMetaSpine acval env φ d xs xas ∧ DenoteMetaSpine acval env φ d ys yas
  | [], ys, zs, h => ⟨[], zs, rfl, .nil, h⟩
  | _ :: xs, ys, [], h => by cases h
  | x :: xs, ys, za :: zs, .cons hx hrest => by
    obtain ⟨xas, yas, rfl, h1, h2⟩ := denoteMetaSpine_append_inv hrest
    exact ⟨za :: xas, yas, rfl, .cons hx h1, h2⟩

theorem denoteMetaSpine_length_eq {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
      DenoteMetaSpine acval env φ d xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ (denoteMetaSpine_length_eq h)

theorem denoteMetaSpine_getElem? {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
      DenoteMetaSpine acval env φ d xs ys →
      ∀ (i : Nat) (x : Expr md), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ denoteMeta acval env φ d x = some y
  | [], [], .nil, _, _, h => by simp at h
  | x :: xs, y :: ys, .cons hx hrest, 0, x', hx' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx'
    subst hx'
    exact ⟨y, rfl, hx⟩
  | _ :: _, _ :: _, .cons _ hrest, i + 1, x', hx' =>
    denoteMetaSpine_getElem? hrest i x' (by simpa using hx')

theorem acval_inst_self_of {env : Env md} (m : EnvModel V env) :
    ∀ (n : Key md) (ψ : LevelParam → Nat) (y : AnnotTerm) (k : Nat),
      (m.acval n ψ).inst y k = m.acval n ψ :=
  fun n ψ y k => AnnotTerm.inst_eq_self _ (Term.bvarsBelow.mono (Nat.zero_le k) (m.cval_closed n ψ)) y

/-! ## 3. Instantiated container former type (`uInstPisWith` + `holeVal`) -/

theorem uInstPisWith_eq_instPisAt :
    ∀ (args : List (Expr md)) {ty rest : Expr md},
      uInstPisWith args ty = some rest → ∃ ds, Expr.instPisAt args ty = some (ds, rest) := by
  intro args
  induction args with
  | nil => intro ty rest h; cases h; exact ⟨[], rfl⟩
  | cons a as ih =>
    intro ty rest h
    cases ty with
    | forallE dom body mb =>
      simp only [uInstPisWith] at h
      obtain ⟨ds, hds⟩ := ih h
      exact ⟨dom :: ds, by simp [Expr.instPisAt, hds]⟩
    | _ => simp [uInstPisWith] at h

theorem uInstPisWith_frame {d : Nat} :
    ∀ (args : List (Expr md)) {ty rest : Expr md},
      uInstPisWith args ty = some rest →
      Rules.Frame d ty →
      (∀ a ∈ args, Rules.Frame d a) →
      Rules.Frame d rest := by
  intro args
  induction args with
  | nil => intro ty rest h hty _; cases h; exact hty
  | cons a as ih =>
    intro ty rest h hty ha
    cases ty with
    | forallE dom body mb =>
      simp only [uInstPisWith] at h
      have hws : Expr.WScoped d dom ∧ Expr.WScoped d body := by
        simpa only [Expr.WScoped] using hty.1
      have hlb : dom.looseBVarsBounded 0 = true ∧ body.looseBVarsBounded 1 = true := by
        simpa only [Expr.looseBVarsBounded, Bool.and_eq_true] using hty.2.1
      have ha0 := ha a List.mem_cons_self
      have hfr1 : Rules.Frame d (body.instantiate1 a) := by
        refine ⟨Expr.WScoped.instantiate1_gen ha0.1 0 hws.2,
          Ix.Kernel.Expr.looseBVarsBounded_instantiate1_gen ha0.2.1 hlb.2, ?_⟩
        intro l hl
        rcases Expr.fvarLeaves_instantiate1 body 0 hl with h1 | h1
        · exact hty.2.2 l (by simp [Expr.fvarLeaves, h1])
        · exact ha0.2.2 l h1
      exact ih h hfr1 (fun x hx => ha x (.tail _ hx))
    | _ => simp [uInstPisWith] at h

theorem uInstPisWith_fvarLeaves :
    ∀ (args : List (Expr md)) {ty rest : Expr md},
      uInstPisWith args ty = some rest →
      ∀ l ∈ rest.fvarLeaves, l ∈ ty.fvarLeaves ∨ ∃ a ∈ args, l ∈ a.fvarLeaves := by
  intro args
  induction args with
  | nil => intro ty rest h _ hl; cases h; exact Or.inl hl
  | cons a as ih =>
    intro ty rest h l hl
    cases ty with
    | forallE dom body mb =>
      simp only [uInstPisWith] at h
      rcases ih h l hl with h1 | ⟨x, hx, h1⟩
      · rcases Expr.fvarLeaves_instantiate1 body 0 h1 with h2 | h2
        · exact Or.inl (by simp [Expr.fvarLeaves, h2])
        · exact Or.inr ⟨a, List.mem_cons_self, h2⟩
      · exact Or.inr ⟨x, .tail _ hx, h1⟩
    | _ => simp [uInstPisWith] at h

theorem fvarLeaves_instantiateLevelParams_eq_nil {lps : List LevelParam} {us : List Level}
    {e : Expr md} (h : e.hasFvar = false) :
    (e.instantiateLevelParams lps us).fvarLeaves = [] := by
  have : (e.instantiateLevelParams lps us).hasFvar = false := by
    induction e with
    | bvar _ | sort _ | const _ _ | lit _ => rfl
    | fvar _ _ _ => simp [Expr.hasFvar] at h
    | app f a ihf iha =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simp [Expr.instantiateLevelParams, Expr.hasFvar, ihf h.1, iha h.2]
    | lam t b _ iht ihb | forallE t b _ iht ihb =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1, ihb h.2]
    | letE t v b _ iht ihv ihb =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1.1, ihv h.1.2, ihb h.2]
    | proj _ _ e ihe =>
      simp only [Expr.hasFvar] at h
      simp [Expr.instantiateLevelParams, Expr.hasFvar, ihe h]
  exact fvarLeaves_eq_nil_of_not_hasFvar this

theorem looseBVarsBounded_instantiateLevelParams {lps : List LevelParam} {us : List Level}
    {e : Expr md} : ∀ {k : Nat}, e.looseBVarsBounded k = true →
      (e.instantiateLevelParams lps us).looseBVarsBounded k = true := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro k h; exact h
  | fvar _ _ _ => intro k _; rfl
  | app f a ihf iha =>
    intro k h
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro k h
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro k h
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ e ihe =>
    intro k h
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded] at h ⊢
    exact ihe h

theorem holeFam_mem_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {w : Nat} {ρ : Nat → V} {g : List V → V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      (∀ as, SpineFit ρ (ab.map (·.2.2)) as → g as ∈ˢ (univ w : V)) →
      holeFam ρ (ab.map (·.2.2)) g ∈ˢ interp V ρ (mkPisAV ab (.sort w))
  | [], w, ρ, g, _, hg => by
    simpa [holeFam, mkPisAV, interp_sort] using hg [] trivial
  | (u, v, A) :: ab, w, ρ, g, hpos, hg => by
    have hv : v ≠ 0 := hpos (u, v, A) List.mem_cons_self
    simp only [List.map_cons, holeFam, mkPisAV, interp_pi, piR, hv, ↓reduceIte]
    have hmem : lamR 1 (interp V ρ A)
        (fun a => holeFam (cons a ρ) (ab.map (·.2.2)) (fun as => g (a :: as))) ∈ˢ
        piR 1 (interp V ρ A) (fun x => interp V (cons x ρ) (mkPisAV ab (.sort w))) :=
      lamR_mem fun a ha => holeFam_mem_mkPisAV (fun d hd => hpos d (.tail _ hd))
        (fun as hfit => hg (a :: as) ⟨ha, hfit⟩)
    simpa [piR] using hmem

theorem wellDenotedV_mkPisAV_drop :
    ∀ {ρ : Nat → V} {ab : List (Nat × Nat × AnnotTerm)} {ret : AnnotTerm} {as : List V},
      as.length ≤ ab.length →
      WellDenotedV V ρ (mkPisAV ab ret) →
      SpineFit ρ ((ab.take as.length).map (·.2.2)) as →
      WellDenotedV V (consList as ρ) (mkPisAV (ab.drop as.length) ret)
  | _, _, _, [], _, hwd, _ => hwd
  | _, [], _, _ :: _, hle, _, _ => by simp at hle
  | ρ, (u, v, A) :: ab, ret, a :: as, hle, hwd, ⟨ha, hfit⟩ => by
    have hwd1 : WellDenoted V (cons a ρ) (mkPisAV ab ret) :=
      (WellDenoted_pi V ρ u v A (mkPisAV ab ret) ▸ hwd.1).2 a ha
    have hav1 : AnnotValid V (cons a ρ) (mkPisAV ab ret) :=
      (AnnotValid_pi V ρ u v A (mkPisAV ab ret) ▸ hwd.2).2.1 a ha
    exact wellDenotedV_mkPisAV_drop (ρ := cons a ρ) (by simpa using hle) ⟨hwd1, hav1⟩ (by simpa using hfit)

theorem sat_reverse_of_spineFit :
    ∀ {Ds : List AnnotTerm} {as : List V} {ρ : Nat → V},
      SpineFit ρ Ds as → Sat V Ds.reverse (consList as ρ)
  | [], [], _, _ => fun _ _ h => by simp at h
  | _ :: _, [], _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | D :: Ds, a :: as, ρ, ⟨ha, hrest⟩ => by
    have h1 : Sat V (D :: []) (cons a ρ) := Sat_cons V (fun _ _ h => by simp at h) ha
    have h2 : Sat V Ds.reverse (consList as (cons a ρ)) := sat_reverse_of_spineFit hrest
    -- Direct induction on `Ds` with an accumulator `Δ`!
    have go : ∀ (Fs Δ : List AnnotTerm) (xs : List V) (σ : Nat → V),
        Sat V Δ σ → SpineFit σ Fs xs → Sat V (Fs.reverse ++ Δ) (consList xs σ) := by
      intro Fs
      induction Fs with
      | nil =>
        intro Δ xs σ hΔ hsp
        cases xs with
        | nil => simpa using hΔ
        | cons _ _ => exact hsp.elim
      | cons F Fs ih =>
        intro Δ xs σ hΔ hsp
        cases xs with
        | nil => exact hsp.elim
        | cons x xs =>
          have := ih (F :: Δ) xs (cons x σ) (Sat_cons V hΔ hsp.1) hsp.2
          simpa [List.reverse_cons, List.append_assoc, consList] using this
    have := go (D :: Ds) [] (a :: as) ρ (fun _ _ h => by simp at h) ⟨ha, hrest⟩
    simpa using this

theorem spineFit_of_sat_reverse :
    ∀ {Ds : List AnnotTerm} {as : List V} {ρ : Nat → V},
      as.length = Ds.length →
      Sat V Ds.reverse (consList as ρ) → SpineFit ρ Ds as := by
  have go : ∀ (Fs Δ : List AnnotTerm) (xs : List V) (σ : Nat → V),
      xs.length = Fs.length → Sat V (Fs.reverse ++ Δ) (consList xs σ) → SpineFit σ Fs xs := by
    intro Fs
    induction Fs with
    | nil =>
      intro Δ xs σ hlen _
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      trivial
    | cons F Fs ih =>
      intro Δ xs σ hlen hsat
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        have hlen' : xs.length = Fs.length := by simpa using hlen
        have hsat' : Sat V (Fs.reverse ++ (F :: Δ)) (consList xs (cons x σ)) := by
          simpa [List.reverse_cons, List.append_assoc, consList] using hsat
        have hx : x ∈ˢ interp V σ F := by
          have h0 := hsat' Fs.length F (by
            rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]; rfl)
          have hconsAt : consList xs (cons x σ) Fs.length = x := by
            have go2 : ∀ (ys : List V) (τ : Nat → V), consList ys τ ys.length = τ 0 := by
              intro ys
              induction ys with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro τ
                simp only [List.length_cons, consList]
                have := ihy (cons y τ)
                have hgt : consList ys (cons y τ) (ys.length + 1) = (cons y τ) 1 := by
                  have hge : ∀ (zs : List V) (π : Nat → V) (i : Nat), zs.length ≤ i →
                      consList zs π i = π (i - zs.length) := by
                    intro zs; induction zs with
                    | nil => intro _ _ _; simp [consList]
                    | cons z zs ihz =>
                      intro π i hi
                      simp only [List.length_cons] at hi ⊢
                      simp only [consList]
                      rw [ihz (cons z π) i (by omega),
                        show i - zs.length = (i - (zs.length + 1)) + 1 by omega, cons_succ]
                  rw [hge ys (cons y τ) (ys.length + 1) (by omega), Nat.add_sub_cancel_left]
                exact hgt
            rw [← hlen']; exact go2 xs (cons x σ)
          have htail : (fun j => consList xs (cons x σ) (j + Fs.length + 1)) = σ := by
            funext j
            have hge : ∀ (zs : List V) (π : Nat → V) (i : Nat), zs.length ≤ i →
                consList zs π i = π (i - zs.length) := by
              intro zs; induction zs with
              | nil => intro _ _ _; simp [consList]
              | cons z zs ihz =>
                intro π i hi
                simp only [List.length_cons] at hi ⊢
                simp only [consList]
                rw [ihz (cons z π) i (by omega),
                  show i - zs.length = (i - (zs.length + 1)) + 1 by omega, cons_succ]
            rw [hge xs (cons x σ) (j + Fs.length + 1) (by omega),
              show j + Fs.length + 1 - xs.length = j + 1 by omega, cons_succ]
          rw [hconsAt, htail] at h0
          exact h0
        exact ⟨hx, ih (F :: Δ) xs (cons x σ) hlen' hsat'⟩
  intro Ds as ρ hlen hsat
  exact go Ds [] as ρ hlen (by simpa using hsat)

omit [SetTheory V] in
theorem consN_eq_consList : ∀ (vs : List V) (ρ : Nat → V), consN vs ρ = consList vs ρ
  | [], _ => rfl
  | v :: vs, ρ => by
    simp only [consN, consList]
    exact consN_eq_consList vs (cons v ρ)

theorem chain_eq_consList (ρ : Nat → V) (ws : List AnnotTerm) :
    chain V ρ ws = consList (ws.map (interp V ρ)) ρ :=
  consN_eq_consList _ ρ

/-- Full semantic package for an instantiated container former `instTy`:
frame, `CtxOk`, reading `instTyA`, grading at `ρ` whenever `pArgs` fits `D.pars`,
and membership `D.holeVal ψC ρp Y mc ∈ˢ interp V ρ instTyA`. -/
theorem denoteMeta_uInstPisWith_former {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {D : LfpDatum V md} {lps : List LevelParam} {us : List Level}
    {mc d nI : Nat} {cvCm : ConstantVal md} {capsCm : IndCaps md}
    {pArgs : List (Expr md)} {instTy : Expr md} {ibs : List (Expr md × BinderMeta)} {sC : Level}
    {Δ : List AnnotTerm} {paAs : List AnnotTerm}
    (hFind : env.find? (D.member mc) = some (.indInfo cvCm capsCm))
    (hmc : mc < D.k)
    (hlps : cvCm.levelParams = lps) (hus : us.length = lps.length)
    (hpLen : pArgs.length = capsCm.nparams)
    (hinst : uInstPisWith pArgs (cvCm.type.instantiateLevelParams lps us) = some instTy)
    (hstrip : instTy.stripPis nI = some (ibs, .sort sC))
    (hOwn : LfpOwn env D) (hReads : LfpReads m.acval env D) (hClause : LfpClause m.acval D)
    (hTypeWd : ∀ ta, denoteMeta m.acval env (Level.substFn φ lps us) 0 cvCm.type = some ta →
      ∀ ρ : Nat → V, WellDenotedV V ρ ta)
    (hΔlen : Δ.length = d)
    (hpFr : ∀ a ∈ pArgs, Rules.Frame d a)
    (hpC : ∀ a ∈ pArgs, CtxOk m φ d Δ a)
    (hpSp : DenoteMetaSpine m.acval env φ d pArgs paAs) :
    let ψC := Level.substFn φ lps us
    Rules.Frame d instTy ∧ CtxOk m φ d Δ instTy ∧
    ∃ (instTyA : AnnotTerm) (abI : List (Nat × Nat × AnnotTerm)),
      denoteMeta m.acval env φ d instTy = some instTyA ∧
      abI.map (·.2.2) = D.ids mc ψC ∧
      instTyA = Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1)
        (mkPisAV abI (.sort (D.w ψC))) ∧
      (∀ ρ : Nat → V, (∀ a ∈ paAs, WellDenotedV V ρ a) →
        Sat V (D.params ψC).reverse (consList (paAs.map (interp V ρ)) ρ) →
        WellDenotedV V ρ instTyA ∧
        ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (paAs.map (interp V ρ)) ρ)) Y →
          D.holeVal ψC (consList (paAs.map (interp V ρ)) ρ) Y mc ∈ˢ interp V ρ instTyA) := by
  intro ψC
  have hwfC := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hFind)
  have hnf0 : cvCm.type.hasFvar = false := hwfC.1
  have hlb0 : cvCm.type.looseBVarsBounded 0 = true := hwfC.2.2.2.1
  have hnfInst : (cvCm.type.instantiateLevelParams lps us).fvarLeaves = [] :=
    fvarLeaves_instantiateLevelParams_eq_nil hnf0
  have hnfBoolInst : (cvCm.type.instantiateLevelParams lps us).hasFvar = false := by
    have go : ∀ (e : Expr md), e.hasFvar = false → (e.instantiateLevelParams lps us).hasFvar = false := by
      intro e
      induction e with
      | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
      | fvar _ _ _ => intro h; simp [Expr.hasFvar] at h
      | app f a ihf iha =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, ihf h.1, iha h.2]
      | lam t b _ iht ihb | forallE t b _ iht ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1, ihb h.2]
      | letE t v b _ iht ihv ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, iht h.1.1, ihv h.1.2, ihb h.2]
      | proj _ _ e ihe =>
        intro h; simp only [Expr.hasFvar] at h
        simp [Expr.instantiateLevelParams, Expr.hasFvar, ihe h]
    exact go cvCm.type hnf0
  have hfrTy : Rules.Frame d (cvCm.type.instantiateLevelParams lps us) :=
    ⟨Expr.WScoped.of_not_hasFvar hnfBoolInst, looseBVarsBounded_instantiateLevelParams hlb0,
     fun l hl => by rw [hnfInst] at hl; exact nomatch hl⟩
  have hfrInst : Rules.Frame d instTy := uInstPisWith_frame pArgs hinst hfrTy hpFr
  have hCInst : CtxOk m φ d Δ instTy :=
    CtxOk.of_cover hΔlen hpC fun l hl => by
      rcases uInstPisWith_fvarLeaves pArgs hinst l hl with h0 | h0
      · rw [hnfInst] at h0; exact nomatch h0
      · exact h0
  -- Syntactic stripPis and `LfpReads` give `denoteMeta ... 0 cvCm.type = some (mkPisAV ab (.sort (D.w ψC)))`
  obtain ⟨⟨bs₀, s₀, hsp0⟩, hfsEval⟩ :=
    hOwn.formerSort mc hmc cvCm capsCm hFind lps us pArgs instTy nI ibs sC
      hlps.symm hus hpLen hinst hstrip
  obtain ⟨cvR, capsR, hFR, hRψ⟩ := hReads mc hmc
  rw [hFind] at hFR
  injection hFR with hFR
  injection hFR with hcvEq hcapsEq
  subst hcvEq; subst hcapsEq
  obtain ⟨ta, ab, hta0, _, habMap, habPos, habSyn⟩ := hRψ ψC
  have htaEq : ta = mkPisAV ab (.sort (D.w ψC)) := habSyn _ bs₀ s₀ hsp0
  subst htaEq
  have htaInst0 : denoteMeta m.acval env φ 0 (cvCm.type.instantiateLevelParams lps us) =
      some (mkPisAV ab (.sort (D.w ψC))) := by
    rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ 0 cvCm.type]
    exact hta0
  have htaInstD : denoteMeta m.acval env φ d (cvCm.type.instantiateLevelParams lps us) =
      some (mkPisAV ab (.sort (D.w ψC))) :=
    denoteMeta_depth_of_closed m.acval_closed hnfBoolInst
      (fun k => denoteMeta_closed m.acval_erase m.cval_closed hnfBoolInst
        (looseBVarsBounded_instantiateLevelParams hlb0) htaInst0 1 k)
      htaInst0 d
  obtain ⟨dsPis, hinstAt⟩ := uInstPisWith_eq_instPisAt pArgs hinst
  obtain ⟨restA, hrestDen, hpeel⟩ :=
    Rules.denoteMeta_instPisAt_peel m.acval_closed (acval_inst_self_of m) pArgs hinstAt
      (Expr.WScoped.of_not_hasFvar hnfBoolInst)
      (fun a ha => ⟨(hpFr a ha).1, (hpFr a ha).2.1⟩)
      htaInstD hpSp
  have hlenPa : paAs.length = capsCm.nparams := by
    rw [← denoteMetaSpine_length_eq hpSp, hpLen]
  have hlenPar : (D.pars mc ψC).length = capsCm.nparams := by
    rw [hClause.parsLen mc hmc ψC, (hOwn.capsCtors mc hmc cvCm capsCm hFind).2.2 ψC]
  have habLen : ab.length = capsCm.nparams + (D.ids mc ψC).length := by
    have := congrArg List.length habMap
    simp only [List.length_map, List.length_append] at this
    omega
  have hsplit : ab = ab.take capsCm.nparams ++ ab.drop capsCm.nparams :=
    (List.take_append_drop _ _).symm
  have htele : PiTeleAV capsCm.nparams (mkPisAV ab (.sort (D.w ψC)))
      (((ab.take capsCm.nparams).map (·.2.2)).reverse)
      (mkPisAV (ab.drop capsCm.nparams) (.sort (D.w ψC))) := by
    have h := piTeleAV_mkPisAV (ab.take capsCm.nparams) (mkPisAV (ab.drop capsCm.nparams) (.sort (D.w ψC)))
    rw [← mkPisAV_append, ← hsplit, List.length_take, habLen,
      show min capsCm.nparams (capsCm.nparams + (D.ids mc ψC).length) = capsCm.nparams by omega] at h
    exact h
  have hpeel' := peelPis_of_piTeleAV capsCm.nparams htele hlenPa
  rw [hpeel] at hpeel'
  have hrestEq : restA = Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1)
      (mkPisAV (ab.drop capsCm.nparams) (.sort (D.w ψC))) := by
    rw [hlenPa]
    exact Option.some.inj hpeel'
  have htakeMap : (ab.take capsCm.nparams).map (·.2.2) = D.pars mc ψC := by
    have h := congrArg (List.take (D.pars mc ψC).length) habMap
    rw [← List.map_take, List.take_left, hlenPar] at h
    exact h
  have hdropMap : (ab.drop capsCm.nparams).map (·.2.2) = D.ids mc ψC := by
    have h := congrArg (List.drop (D.pars mc ψC).length) habMap
    rw [← List.map_drop, List.drop_left, hlenPar] at h
    exact h
  refine ⟨hfrInst, hCInst, restA, ab.drop capsCm.nparams, hrestDen, hdropMap, hrestEq,
    fun ρ hpaWd hSatPar => ?_⟩
  have hSatPars : Sat V (D.pars mc ψC).reverse (consList (paAs.map (interp V ρ)) ρ) :=
    hClause.parsSat mc hmc ψC _ hSatPar
  have hFitPars : SpineFit ρ ((ab.take paAs.length).map (·.2.2)) (paAs.map (interp V ρ)) := by
    rw [hlenPa, htakeMap]
    exact spineFit_of_sat_reverse (by simp [hlenPa, hlenPar]) hSatPars
  have hWdDrop : WellDenotedV V (chain V ρ paAs)
      (mkPisAV (ab.drop capsCm.nparams) (.sort (D.w ψC))) := by
    rw [chain_eq_consList, ← hlenPa]
    have hlenVal : (paAs.map (interp V ρ)).length = paAs.length := by simp
    have hWd0 := hTypeWd _ hta0 ρ
    have h := wellDenotedV_mkPisAV_drop (as := paAs.map (interp V ρ)) (by rw [hlenVal, hlenPa, habLen]; omega)
      hWd0 (by rw [hlenVal]; exact hFitPars)
    rwa [hlenVal] at h
  refine ⟨by rw [hrestEq]; exact wellDenotedV_instSeq paAs hpaWd hWdDrop, fun Y hY => ?_⟩
  rw [hrestEq, interp_instSeq, chain_eq_consList]
  have hposDrop : ∀ d ∈ ab.drop capsCm.nparams, d.2.1 ≠ 0 :=
    fun d hd => habPos d (List.mem_of_mem_drop hd)
  have hmN : mc < D.N := Nat.lt_of_lt_of_le hmc hClause.kN
  unfold LfpDatum.holeVal
  rw [← hdropMap]
  refine holeFam_mem_mkPisAV hposDrop fun as hfit => ?_
  rw [hdropMap] at hfit
  exact famSpace_app (hY mc hmN) (tupW_mem hfit)

theorem exprNoFvarIn_of_stripPis_sort {lo hi : Nat} :
    ∀ {n : Nat} {e : Expr md} {ibs : List (Expr md × BinderMeta)} {s : Level},
      e.stripPis n = some (ibs, .sort s) →
      (∀ b ∈ ibs, exprNoFvarIn lo hi b.1 = true) →
      exprNoFvarIn lo hi e = true
  | 0, .sort _, _, _, hsp, _ => by cases hsp; rfl
  | 0, .bvar _, _, _, hsp, _ | 0, .fvar _ _, _, _, hsp, _ | 0, .const _ _, _, _, hsp, _
  | 0, .app _ _, _, _, hsp, _ | 0, .lam _ _ _, _, _, hsp, _ | 0, .forallE _ _ _, _, _, hsp, _
  | 0, .letE _ _ _ _, _, _, hsp, _ | 0, .lit _, _, _, hsp, _ | 0, .proj _ _ _, _, _, hsp, _ => by
      simp [Expr.stripPis] at hsp
  | n + 1, .forallE ty b _, ibs, s, hsp, hibs => by
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hsp
      obtain ⟨⟨ibs0, _⟩, hb, heq⟩ := hsp
      cases heq
      simp only [exprNoFvarIn, Bool.and_eq_true]
      exact ⟨hibs _ (.head _), exprNoFvarIn_of_stripPis_sort hb fun x hx => hibs x (.tail _ hx)⟩
  | _ + 1, .bvar _, _, _, hsp, _ | _ + 1, .fvar _ _, _, _, hsp, _ | _ + 1, .sort _, _, _, hsp, _
  | _ + 1, .const _ _, _, _, hsp, _ | _ + 1, .app _ _, _, _, hsp, _ | _ + 1, .lam _ _ _, _, _, hsp, _
  | _ + 1, .letE _ _ _ _, _, _, hsp, _ | _ + 1, .lit _, _, _, hsp, _ | _ + 1, .proj _ _ _, _, _, hsp, _ => by
      simp [Expr.stripPis] at hsp

theorem interp_instSeq_consList :
    ∀ (ws : List AnnotTerm) (e : AnnotTerm) (vs : List V) (ρ : Nat → V),
      interp V (consList vs ρ) (Ix.Kernel.Model.AnnotTerm.instSeq ws (ws.length - 1 + vs.length) e)
        = interp V (consList vs (consList (ws.map (interp V ρ)) ρ)) e
  | [], e, vs, ρ => by simp [Ix.Kernel.Model.AnnotTerm.instSeq]
  | w :: ws, e, vs, ρ => by
    have ht : (w :: ws).length - 1 + vs.length = ws.length + vs.length := by simp
    rw [ht, AnnotTerm.instSeq_cons]
    have hge : ∀ (ys : List V) (τ : Nat → V) (j : Nat), ys.length ≤ j →
        consList ys τ j = τ (j - ys.length) := by
      intro ys
      induction ys with
      | nil => intro _ _ _; simp [consList]
      | cons y ys ihy =>
        intro τ j hj
        simp only [List.length_cons] at hj ⊢
        simp only [consList]
        rw [ihy (cons y τ) j (by omega), show j - ys.length = (j - (ys.length + 1)) + 1 by omega, cons_succ]
    have hlt_eq : ∀ (xs : List V) (σ₁ σ₂ : Nat → V) (k : Nat), k < xs.length →
        consList xs σ₁ k = consList xs σ₂ k := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hk; simp at hk
      | cons x xs ih =>
        intro σ₁ σ₂ k hk
        simp only [consList]
        by_cases hkl : k < xs.length
        · exact ih _ _ k hkl
        · have hkeq : k = xs.length := by simp at hk; omega
          subst hkeq
          rw [hge xs _ xs.length (Nat.le_refl _), hge xs _ xs.length (Nat.le_refl _)]
          simp
    cases ws with
    | nil =>
      simp only [List.length_nil, Nat.zero_add, Ix.Kernel.Model.AnnotTerm.instSeq, interp_inst,
        List.map_cons, List.map_nil, consList]
      congr 1
      funext i
      rw [shiftE_consList]
      unfold instE
      by_cases hi : i < vs.length
      · simp only [hi, ↓reduceIte]
        exact (hlt_eq vs _ _ i hi).symm
      · simp only [hi, ↓reduceIte]
        rw [hge vs (cons (interp V ρ w) ρ) i (by omega)]
        by_cases heq : i = vs.length
        · subst heq; simp
        · simp only [heq, ↓reduceIte]
          rw [hge vs ρ (i - 1) (by omega), show i - vs.length = (i - 1 - vs.length) + 1 by omega, cons_succ]
    | cons w' ws' =>
      have hsub : (w' :: ws').length + vs.length - 1 = (w' :: ws').length - 1 + vs.length := by
        simp
      rw [hsub, interp_instSeq_consList (w' :: ws') (e.inst w ((w' :: ws').length + vs.length)) vs ρ,
        interp_inst]
      congr 1
      funext i
      let tailVals : List V := (w' :: ws').map (interp V ρ)
      have htailLen : tailVals.length = (w' :: ws').length := by simp [tailVals]
      have hcat2 : consList vs (consList tailVals ρ) = consList (tailVals ++ vs) ρ := by
        rw [consList_append]
      have hcat1 : consList vs (consList ((w :: w' :: ws').map (interp V ρ)) ρ) =
          consList (tailVals ++ vs) (cons (interp V ρ w) ρ) := by
        rw [List.map_cons, consList, consList_append]
      have hsh : shiftE ((w' :: ws').length + vs.length) 0 (consList vs (consList tailVals ρ)) = ρ := by
        rw [hcat2, ← htailLen, ← List.length_append, shiftE_consList]
      change instE ((w' :: ws').length + vs.length)
          (interp V (shiftE ((w' :: ws').length + vs.length) 0 (consList vs (consList tailVals ρ))) w)
          (consList vs (consList tailVals ρ)) i =
        consList vs (consList ((w :: w' :: ws').map (interp V ρ)) ρ) i
      rw [hsh, hcat1]
      unfold instE
      have hlenApp : (tailVals ++ vs).length = (w' :: ws').length + vs.length := by
        simp [tailVals]; omega
      by_cases hi : i < (w' :: ws').length + vs.length
      · simp only [hi, ↓reduceIte]
        rw [hcat2]
        exact hlt_eq (tailVals ++ vs) _ _ i (hlenApp.symm ▸ hi)
      · simp only [hi, ↓reduceIte]
        rw [hge (tailVals ++ vs) (cons (interp V ρ w) ρ) i (by omega)]
        by_cases heq : i = (w' :: ws').length + vs.length
        · subst heq
          simp only [↓reduceIte, hlenApp, Nat.sub_self, cons_zero]
        · simp only [heq, ↓reduceIte]
          rw [hcat2, hge (tailVals ++ vs) ρ (i - 1) (by omega),
            show i - (tailVals ++ vs).length = (i - 1 - (tailVals ++ vs).length) + 1 by omega,
            cons_succ]

theorem teleOfFields_eq_of_instSeq_noBVar {paAs : List AnnotTerm} :
    ∀ {abI : List (Nat × Nat × AnnotTerm)} {P : Nat → Prop} {wC : Nat}
      {vs : List V} {ρ₁ ρ₂ : Nat → V},
      NoBVar P (Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1 + vs.length)
        (mkPisAV abI (.sort wC))) →
      AgreeOff P (consList vs ρ₁) (consList vs ρ₂) →
      Ix.Kernel.Semantics.teleOfFields
        (consList vs (consList (paAs.map (interp V ρ₁)) ρ₁)) (abI.map (·.2.2)) =
      Ix.Kernel.Semantics.teleOfFields
        (consList vs (consList (paAs.map (interp V ρ₂)) ρ₂)) (abI.map (·.2.2))
  | [], _, _, _, _, _, _, _ => rfl
  | d :: rest, P, wC, vs, ρ₁, ρ₂, hnb, hag => by
    have hle : paAs.length ≤ (paAs.length - 1 + vs.length) + 1 := by omega
    simp only [mkPisAV] at hnb
    rw [instSeqAV_pi paAs (paAs.length - 1 + vs.length) d.1 d.2.1 d.2.2 _ hle] at hnb
    have hnbA : NoBVar P (Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1 + vs.length) d.2.2) :=
      hnb.1
    have hnbB : NoBVar (shiftP P)
        (Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1 + (vs.length + 1))
          (mkPisAV rest (.sort wC))) := by
      simpa [Nat.add_assoc] using hnb.2
    have hdomEq : interp V (consList vs (consList (paAs.map (interp V ρ₁)) ρ₁)) d.2.2 =
        interp V (consList vs (consList (paAs.map (interp V ρ₂)) ρ₂)) d.2.2 := by
      rw [← interp_instSeq_consList paAs d.2.2 vs ρ₁, ← interp_instSeq_consList paAs d.2.2 vs ρ₂]
      exact interp_congr_noBVar _ hnbA hag
    show Ix.Kernel.SetTheory.Tower.TeleS.cons
        (interp V (consList vs (consList (paAs.map (interp V ρ₁)) ρ₁)) d.2.2)
        (fun x => Ix.Kernel.Semantics.teleOfFields
          (cons x (consList vs (consList (paAs.map (interp V ρ₁)) ρ₁))) (rest.map (·.2.2))) =
      Ix.Kernel.SetTheory.Tower.TeleS.cons
        (interp V (consList vs (consList (paAs.map (interp V ρ₂)) ρ₂)) d.2.2)
        (fun x => Ix.Kernel.Semantics.teleOfFields
          (cons x (consList vs (consList (paAs.map (interp V ρ₂)) ρ₂))) (rest.map (·.2.2)))
    rw [hdomEq]
    congr 1
    funext x
    have hcons : ∀ (σ : Nat → V), cons x (consList vs σ) = consList (vs ++ [x]) σ := by
      intro σ; rw [consList_append]; rfl
    rw [hcons, hcons]
    refine teleOfFields_eq_of_instSeq_noBVar (wC := wC) (vs := vs ++ [x]) (P := shiftP P) ?_ ?_
    · simpa [List.length_append] using hnbB
    · rw [← hcons ρ₁, ← hcons ρ₂]
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact hag i hi

/-- **N2 index-set invariance**: if every index binder of an instantiated container
former `instTy` is hole-free (`exprNoFvarIn lo hi b.1 = true`), then `D.idx ψC (ρp σ) mc`
is identical across any two frames agreeing off `[d - hi, d - lo)`. -/
theorem idxSet_eq_of_instTy_noFvarIn {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {D : LfpDatum V md} {ψC : LevelParam → Nat} {mc d lo hi nI wC : Nat}
    {paAs : List AnnotTerm} {abI : List (Nat × Nat × AnnotTerm)}
    {instTy : Expr md} {ibs : List (Expr md × BinderMeta)} {sC : Level}
    (hhi : hi ≤ d)
    (hstrip : instTy.stripPis nI = some (ibs, .sort sC))
    (hibs : ∀ b ∈ ibs, exprNoFvarIn lo hi b.1 = true)
    (hws : Expr.WScoped d instTy)
    (hden : denoteMeta m.acval env φ d instTy =
      some (Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1) (mkPisAV abI (.sort wC))))
    (hdrop : abI.map (·.2.2) = D.ids mc ψC)
    {ρ₁ ρ₂ : Nat → V} (hag : AgreeOff (fun b => d - hi ≤ b ∧ b < d - lo) ρ₁ ρ₂) :
    D.idx ψC (consList (paAs.map (interp V ρ₁)) ρ₁) mc =
    D.idx ψC (consList (paAs.map (interp V ρ₂)) ρ₂) mc := by
  have hnf : exprNoFvarIn lo hi instTy = true := exprNoFvarIn_of_stripPis_sort hstrip hibs
  have hnb : NoBVar (fun b => d - hi ≤ b ∧ b < d - lo)
      (Ix.Kernel.Model.AnnotTerm.instSeq paAs (paAs.length - 1) (mkPisAV abI (.sort wC))) :=
    denoteMeta_noBVar_of_noFvarIn m.cval_closed hhi hden hws hnf
  unfold LfpDatum.idx idxSet
  rw [← hdrop]
  congr 1
  exact teleOfFields_eq_of_instSeq_noBVar (vs := []) (by simpa using hnb) (by simpa [consList] using hag)

/-! ## 4. `uNestCrest` ↔ `LfpCtorReads`'s canonical crest `A_cj` -/

theorem level_subst_map_param :
    ∀ {lps : List LevelParam} {us : List Level},
      lps.Nodup → us.length = lps.length →
      (lps.map Level.param).map (Level.subst lps us) = us
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | p :: ps, u :: us, hnd, hlen => by
    obtain ⟨hpNotMem, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · simp [Level.subst, Level.subst.go]
    · have hsub : ∀ q ∈ ps, Level.subst (p :: ps) (u :: us) (.param q) = Level.subst ps us (.param q) := by
        intro q hq
        have hne : p ≠ q := fun heq => hpNotMem (heq ▸ hq)
        simp [Level.subst, Level.subst.go, hne]
      have hmap : (ps.map Level.param).map (Level.subst (p :: ps) (u :: us)) =
          (ps.map Level.param).map (Level.subst ps us) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun q hq => hsub q hq
      rw [hmap]
      exact level_subst_map_param hnd' (by simpa using hlen)

theorem uNestPhs_instLevels (lps : List LevelParam) (us : List Level) (n : Nat) :
    (uNestPhs (md := md) n).map (Expr.instantiateLevelParams lps us) = uNestPhs n := by
  unfold uNestPhs
  rw [List.map_map]
  refine List.map_congr_left fun _ _ => rfl

theorem instantiateLevelParams_instantiate1_gen (lps : List LevelParam) (us : List Level)
    (a : Expr md) :
    ∀ (e : Expr md) (k : Nat),
      (e.instantiate1 a k).instantiateLevelParams lps us =
        (e.instantiateLevelParams lps us).instantiate1 (a.instantiateLevelParams lps us) k := by
  intro e
  induction e <;> intro k <;> simp_all [Expr.instantiate1, Expr.instantiateLevelParams]
  case bvar i =>
    split
    · rfl
    · split <;> simp [Expr.instantiateLevelParams]

theorem uInstPisWith_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ (args : List (Expr md)) {e res : Expr md},
      uInstPisWith args e = some res →
      uInstPisWith (args.map (Expr.instantiateLevelParams lps us))
        (e.instantiateLevelParams lps us) = some (res.instantiateLevelParams lps us) := by
  intro args
  induction args with
  | nil => intro e res h; cases h; rfl
  | cons a as ih =>
    intro e res h
    cases e with
    | forallE _ body _ =>
      simp only [uInstPisWith] at h
      simp only [List.map_cons, Expr.instantiateLevelParams, uInstPisWith]
      rw [← instantiateLevelParams_instantiate1_gen]
      exact ih h
    | _ => simp [uInstPisWith] at h

theorem uPhApp?_instantiateLevelParams (lps : List LevelParam) (us : List Level) {b : Nat} :
    ∀ {n : Nat} {e : Expr md} {c : Key md} {vs : List Level},
      uPhApp? b e n = some (c, vs) →
      uPhApp? b (e.instantiateLevelParams lps us) n = some (c, vs.map (Level.subst lps us))
  | 0, .const _ _, _, _, h => by cases h; rfl
  | n + 1, .app f (.fvar j _), c, vs, h => by
    simp only [uPhApp?] at h
    split at h
    · rename_i hj
      simp only [Expr.instantiateLevelParams, uPhApp?, hj, ite_true]
      exact uPhApp?_instantiateLevelParams lps us h
    · exact nomatch h
  | 0, .bvar _, _, _, h | 0, .fvar _ _, _, _, h | 0, .sort _, _, _, h
  | 0, .app _ _, _, _, h | 0, .lam _ _ _, _, _, h | 0, .forallE _ _ _, _, _, h
  | 0, .letE _ _ _ _, _, _, h | 0, .lit _, _, _, h | 0, .proj _ _ _, _, _, h => by
    simp [uPhApp?] at h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h | _ + 1, .forallE _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [uPhApp?] at h
  | _ + 1, .app _ (.bvar _), _, _, h | _ + 1, .app _ (.sort _), _, _, h
  | _ + 1, .app _ (.const _ _), _, _, h | _ + 1, .app _ (.app _ _), _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, h | _ + 1, .app _ (.lit _), _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, h => by simp [uPhApp?] at h

theorem uPhApp?_of_instantiateLevelParams (lps : List LevelParam) (us : List Level) {b : Nat} :
    ∀ {n : Nat} {e : Expr md} {c : Key md} {vs : List Level},
      uPhApp? b (e.instantiateLevelParams lps us) n = some (c, vs) →
      ∃ vs₀, uPhApp? b e n = some (c, vs₀) ∧ vs = vs₀.map (Level.subst lps us)
  | 0, .const c' vs₀, c, vs, h => by
    simp only [Expr.instantiateLevelParams, uPhApp?, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨vs₀, by rw [h.1]; rfl, h.2.symm⟩
  | n + 1, .app f (.fvar j _), c, vs, h => by
    simp only [Expr.instantiateLevelParams, uPhApp?] at h
    split at h
    · rename_i hj
      obtain ⟨vs₀, h1, h2⟩ := uPhApp?_of_instantiateLevelParams lps us h
      exact ⟨vs₀, by simp [uPhApp?, hj, h1], h2⟩
    · exact nomatch h
  | 0, .bvar _, _, _, h | 0, .fvar _ _, _, _, h | 0, .sort _, _, _, h
  | 0, .app _ _, _, _, h | 0, .lam _ _ _, _, _, h | 0, .forallE _ _ _, _, _, h
  | 0, .letE _ _ _ _, _, _, h | 0, .lit _, _, _, h | 0, .proj _ _ _, _, _, h => by
    simp [Expr.instantiateLevelParams, uPhApp?] at h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h | _ + 1, .forallE _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.instantiateLevelParams, uPhApp?] at h
  | _ + 1, .app _ (.bvar _), _, _, h | _ + 1, .app _ (.sort _), _, _, h
  | _ + 1, .app _ (.const _ _), _, _, h | _ + 1, .app _ (.app _ _), _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, h | _ + 1, .app _ (.lit _), _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, h => by simp [Expr.instantiateLevelParams, uPhApp?] at h

/-- If `e` has `uPhApp? 0 e k = some (c, vs)` with `k < n`, then `uPhApp? 0 e n = none`,
so `uReplaceApps (uNestCanonSub names ...) 0 n e` leaves `c` unreplaced and has `uNestOcc = true`
whenever `c ∈ names`. -/
theorem uPhApp?_depth_lt_none {b : Nat} :
    ∀ {k n : Nat} {e : Expr md} {c : Key md} {vs : List Level},
      k < n → uPhApp? b e k = some (c, vs) → uPhApp? b e n = none
  | 0, n + 1, .const _ _, _, _, _, _ => rfl
  | k + 1, n + 1, .app f (.fvar j _), c, vs, hlt, h => by
    simp only [uPhApp?] at h ⊢
    split at h
    · rename_i hj
      split
      · rename_i hj'; omega
      · rfl
    · exact nomatch h
  | 0, _ + 1, .bvar _, _, _, _, h | 0, _ + 1, .fvar _ _, _, _, _, h | 0, _ + 1, .sort _, _, _, _, h
  | 0, _ + 1, .app _ _, _, _, _, h | 0, _ + 1, .lam _ _ _, _, _, _, h
  | 0, _ + 1, .forallE _ _ _, _, _, _, h | 0, _ + 1, .letE _ _ _ _, _, _, _, h
  | 0, _ + 1, .lit _, _, _, _, h | 0, _ + 1, .proj _ _ _, _, _, _, h => by simp [uPhApp?] at h
  | _ + 1, _ + 1, .bvar _, _, _, _, h | _ + 1, _ + 1, .fvar _ _, _, _, _, h
  | _ + 1, _ + 1, .sort _, _, _, _, h | _ + 1, _ + 1, .const _ _, _, _, _, h
  | _ + 1, _ + 1, .lam _ _ _, _, _, _, h | _ + 1, _ + 1, .forallE _ _ _, _, _, _, h
  | _ + 1, _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, _ + 1, .lit _, _, _, _, h
  | _ + 1, _ + 1, .proj _ _ _, _, _, _, h => by simp [uPhApp?] at h
  | _ + 1, _ + 1, .app _ (.bvar _), _, _, _, h | _ + 1, _ + 1, .app _ (.sort _), _, _, _, h
  | _ + 1, _ + 1, .app _ (.const _ _), _, _, _, h | _ + 1, _ + 1, .app _ (.app _ _), _, _, _, h
  | _ + 1, _ + 1, .app _ (.lam _ _ _), _, _, _, h | _ + 1, _ + 1, .app _ (.forallE _ _ _), _, _, _, h
  | _ + 1, _ + 1, .app _ (.letE _ _ _ _), _, _, _, h | _ + 1, _ + 1, .app _ (.lit _), _, _, _, h
  | _ + 1, _ + 1, .app _ (.proj _ _ _), _, _, _, h => by simp [uPhApp?] at h

theorem uNestOcc_true_of_uPhApp?_lt {names : List (Key md)} {us : List Level} {n : Nat} :
    ∀ {k : Nat} {e : Expr md} {c : Key md} {vs : List Level},
      k < n → uPhApp? 0 e k = some (c, vs) → c ∈ names →
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) 0 n e) = true
  | 0, .const c' vs', c, vs, hlt, h, hc => by
    cases h
    have hnone : uPhApp? 0 (.const c' vs' : Expr md) n = none := by
      cases n with
      | zero => omega
      | succ _ => rfl
    simp [uReplaceApps, uAppHole?, hnone, uNestOcc, hc]
  | k + 1, .app f (.fvar j ty), c, vs, hlt, h, hc => by
    have hnone : uPhApp? 0 (.app f (.fvar j ty)) n = none := uPhApp?_depth_lt_none hlt h
    simp only [uPhApp?] at h
    split at h
    · simp only [uReplaceApps, uAppHole?, hnone, Option.bind_none, Option.getD_none, uNestOcc,
        Bool.or_eq_true]
      exact Or.inl (uNestOcc_true_of_uPhApp?_lt (by omega) h hc)
    · exact nomatch h
  | 0, .bvar _, _, _, _, h, _ | 0, .fvar _ _, _, _, _, h, _ | 0, .sort _, _, _, _, h, _
  | 0, .app _ _, _, _, _, h, _ | 0, .lam _ _ _, _, _, _, h, _ | 0, .forallE _ _ _, _, _, _, h, _
  | 0, .letE _ _ _ _, _, _, _, h, _ | 0, .lit _, _, _, _, h, _ | 0, .proj _ _ _, _, _, _, h, _ => by
    simp [uPhApp?] at h
  | _ + 1, .bvar _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, h, _ | _ + 1, .sort _, _, _, _, h, _
  | _ + 1, .const _ _, _, _, _, h, _ | _ + 1, .lam _ _ _, _, _, _, h, _
  | _ + 1, .forallE _ _ _, _, _, _, h, _ | _ + 1, .letE _ _ _ _, _, _, _, h, _
  | _ + 1, .lit _, _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, _, h, _ => by simp [uPhApp?] at h
  | _ + 1, .app _ (.bvar _), _, _, _, h, _ | _ + 1, .app _ (.sort _), _, _, _, h, _
  | _ + 1, .app _ (.const _ _), _, _, _, h, _ | _ + 1, .app _ (.app _ _), _, _, _, h, _
  | _ + 1, .app _ (.lam _ _ _), _, _, _, h, _ | _ + 1, .app _ (.forallE _ _ _), _, _, _, h, _
  | _ + 1, .app _ (.letE _ _ _ _), _, _, _, h, _ | _ + 1, .app _ (.lit _), _, _, _, h, _
  | _ + 1, .app _ (.proj _ _ _), _, _, _, h, _ => by simp [uPhApp?] at h

theorem findIdx?_go_shift {α : Type _} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat),
      List.findIdx?.go p xs i = (List.findIdx?.go p xs 0).map (· + i)
  | [], _ => rfl
  | x :: xs, i => by
    simp only [List.findIdx?.go]
    cases p x with
    | true => simp
    | false =>
      rw [findIdx?_go_shift p xs (i + 1), findIdx?_go_shift p xs 1]
      cases List.findIdx?.go p xs 0 with
      | none => rfl
      | some k => simp only [Option.map_some]; exact congrArg some (by dsimp only; omega)

theorem findIdx?_cons_eq {α : Type _} (p : α → Bool) (y : α) (ys : List α) :
    (y :: ys).findIdx? p = if p y then some 0 else (ys.findIdx? p).map (· + 1) := by
  simp only [List.findIdx?, List.findIdx?.go]
  cases p y with
  | true => rfl
  | false => exact findIdx?_go_shift p ys 1

theorem findIdx?_eq_some_of_mem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs →
      ∃ idx, xs.findIdx? (· == x) = some idx ∧ idx < xs.length ∧ xs[idx]? = some x
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rw [findIdx?_cons_eq]
    by_cases hxy : y = x
    · subst hxy
      exact ⟨0, by simp, by simp, rfl⟩
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxy
      · obtain ⟨idx, h1, h2, h3⟩ := findIdx?_eq_some_of_mem hmem
        have hbeq : (y == x) = false := beq_false_of_ne hxy
        exact ⟨idx + 1, by simp [hbeq, h1], by simp; omega, by simpa using h3⟩

theorem findIdx?_eq_some_getElem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {x : α} {idx : Nat},
      xs.findIdx? (· == x) = some idx → idx < xs.length ∧ xs[idx]? = some x
  | [], _, _, h => by simp [List.findIdx?, List.findIdx?.go] at h
  | y :: ys, x, idx, h => by
    rw [findIdx?_cons_eq] at h
    split at h
    · rename_i hbeq
      cases h
      exact ⟨by simp, by simp [eq_of_beq hbeq]⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨h1, h2⟩ := findIdx?_eq_some_getElem hj
      exact ⟨by simp; omega, by simpa using h2⟩

theorem findIdx?_nodup_getElem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {idx : Nat} {x : α},
      xs.Nodup → xs[idx]? = some x → xs.findIdx? (· == x) = some idx
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, x, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [findIdx?_cons_eq]
    simp
  | y :: ys, idx + 1, x, hnd, h => by
    obtain ⟨hyn, hnd'⟩ := List.nodup_cons.mp hnd
    have hmem : x ∈ ys := List.mem_of_getElem? (by simpa using h)
    have hne : y ≠ x := fun heq => hyn (heq ▸ hmem)
    rw [findIdx?_cons_eq, if_neg (by simp [hne])]
    rw [findIdx?_nodup_getElem hnd' (by simpa using h)]
    rfl

theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hxMem : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ z, z ∈ xs → z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun heq => hxn (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (.tail _ hz))
    have ih := nodup_length_le_of_subset hnd' hsub'
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hxMem]
      have : 0 < ys.length := List.length_pos_of_mem hxMem
      omega
    simp only [List.length_cons]
    omega

theorem nodup_length_eq_of_iff {α : Type _} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset hx fun x h => (hiff x).mp h)
    (nodup_length_le_of_subset hy fun x h => (hiff x).mpr h)

theorem uReplaceApps_replaceFVars_comm
    {names grpNames : List (Key md)} {lps : List LevelParam} {us : List Level}
    {pArgs holes permHoles : List (Expr md)}
    (hlpsNd : lps.Nodup) (husLen : us.length = lps.length)
    (hholes : grpNames.length ≤ holes.length)
    (hiff : ∀ x, x ∈ grpNames ↔ x ∈ names)
    (hperm : ∀ m c, m < names.length → names[m]? = some c →
      ∀ g, grpNames.findIdx? (· == c) = some g → permHoles[m]? = holes[g]?) :
    ∀ (e : Expr md),
      (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < pArgs.length) →
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names (lps.map .param) pArgs.length) 0 pArgs.length e) = false →
      uReplaceFVars (uNestKeyMap pArgs holes)
        (uReplaceApps (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length
          (e.instantiateLevelParams lps us)) =
      uReplaceFVars (uNestKeyMap pArgs permHoles)
        ((uReplaceApps (uNestCanonSub names (lps.map .param) pArgs.length) 0 pArgs.length e).instantiateLevelParams lps us) := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _ _; rfl
  | fvar i ty _ =>
    intro hfv _
    have hi : i < pArgs.length := hfv i ty (by simp [Expr.fvarLeaves])
    simp [Expr.instantiateLevelParams, uReplaceApps, uReplaceFVars, uNestKeyMap, hi]
  | const c vs =>
    intro _ hocc
    simp only [Expr.instantiateLevelParams, uReplaceApps] at hocc ⊢
    cases h1 : uAppHole? (uNestCanonSub names (lps.map .param) pArgs.length) 0 pArgs.length (.const c vs) with
    | some r =>
      simp only [uAppHole?, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨c', vs'⟩, hph, hsub⟩ := h1
      have hp0 : pArgs.length = 0 := by
        cases hlen : pArgs.length with
        | zero => rfl
        | succ _ => rw [hlen] at hph; simp [uPhApp?] at hph
      rw [hp0] at hph
      simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hph
      obtain ⟨rfl, rfl⟩ := hph
      simp only [uNestCanonSub] at hsub
      split at hsub
      · rename_i hveq
        have hvs : vs = lps.map .param := eq_of_beq hveq
        subst hvs
        simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m, hm, rfl⟩ := hsub
        obtain ⟨hmLt, hmGet⟩ := findIdx?_eq_some_getElem hm
        have hcGrp : c ∈ grpNames := (hiff c).mpr (List.mem_of_getElem? hmGet)
        obtain ⟨g, hg, hgLt, _⟩ := findIdx?_eq_some_of_mem hcGrp
        have hvsub : (lps.map .param).map (Level.subst lps us) = us :=
          level_subst_map_param hlpsNd husLen
        have h2 : uAppHole? (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length
            (.const c (List.map (Level.subst lps us) (lps.map .param))) =
            some (.fvar (pArgs.length + g) (.sort .zero)) := by
          simp [uAppHole?, hp0, uPhApp?, uNestCanonSub, hvsub, hg]
        rw [h2]
        simp only [Option.getD_some, Expr.instantiateLevelParams, uReplaceFVars, uNestKeyMap,
          show ¬ (pArgs.length + g < pArgs.length) by omega,
          show ¬ (pArgs.length + m < pArgs.length) by omega, ite_false, Nat.add_sub_cancel_left]
        rw [hperm m c hmLt hmGet g hg]
        have hgs : holes[g]? = some holes[g] := List.getElem?_eq_getElem (by omega)
        rw [hgs]; rfl
      · exact nomatch hsub
    | none =>
      rw [h1] at hocc
      simp only [Option.getD_none, uNestOcc, List.contains_eq_mem, decide_eq_false_iff_not] at hocc
      have hcNotGrp : c ∉ grpNames := fun hm => hocc ((hiff c).mp hm)
      have h2 : uAppHole? (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length
          (.const c (vs.map (Level.subst lps us))) = none := by
        cases hlen : pArgs.length with
        | zero =>
          simp only [uAppHole?, uPhApp?, Option.bind_some, uNestCanonSub]
          split
          · have hfn : grpNames.findIdx? (· == c) = none := by
              cases hf : grpNames.findIdx? (· == c) with
              | none => rfl
              | some g =>
                exact absurd (List.mem_of_getElem? (findIdx?_eq_some_getElem hf).2) hcNotGrp
            simp [hfn]
          · rfl
        | succ _ => simp [uAppHole?, uPhApp?]
      rw [h2]
      simp [Option.getD_none, Expr.instantiateLevelParams, uReplaceFVars]
  | app a x iha ihx =>
    intro hfv hocc
    simp only [Expr.instantiateLevelParams, uReplaceApps] at hocc ⊢
    cases h1 : uAppHole? (uNestCanonSub names (lps.map .param) pArgs.length) 0 pArgs.length (.app a x) with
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
        have hcGrp : c' ∈ grpNames := (hiff c').mpr (List.mem_of_getElem? hmGet)
        obtain ⟨g, hg, hgLt, _⟩ := findIdx?_eq_some_of_mem hcGrp
        have hph' := uPhApp?_instantiateLevelParams lps us hph
        rw [level_subst_map_param hlpsNd husLen] at hph'
        have h2 : uAppHole? (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length
            (.app (a.instantiateLevelParams lps us) (x.instantiateLevelParams lps us)) =
            some (.fvar (pArgs.length + g) (.sort .zero)) := by
          simp only [uAppHole?]
          change (uPhApp? 0 ((Expr.app a x).instantiateLevelParams lps us) pArgs.length).bind _ = _
          rw [hph']
          simp [uNestCanonSub, hg]
        rw [h2]
        simp only [Option.getD_some, Expr.instantiateLevelParams, uReplaceFVars, uNestKeyMap,
          show ¬ (pArgs.length + g < pArgs.length) by omega,
          show ¬ (pArgs.length + m < pArgs.length) by omega, ite_false, Nat.add_sub_cancel_left]
        rw [hperm m c' hmLt hmGet g hg]
        have hgs : holes[g]? = some holes[g] := List.getElem?_eq_getElem (by omega)
        rw [hgs]; rfl
      · exact nomatch hsub
    | none =>
      rw [h1] at hocc
      simp only [Option.getD_none, uNestOcc, Bool.or_eq_false_iff] at hocc
      have h2 : uAppHole? (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length
          (.app (a.instantiateLevelParams lps us) (x.instantiateLevelParams lps us)) = none := by
        cases h2' : uAppHole? (uNestCanonSub grpNames us pArgs.length) 0 pArgs.length
            (.app (a.instantiateLevelParams lps us) (x.instantiateLevelParams lps us)) with
        | none => rfl
        | some r =>
          exfalso
          simp only [uAppHole?, Option.bind_eq_some_iff] at h2'
          obtain ⟨⟨c', vs'⟩, hph', hsub'⟩ := h2'
          simp only [uNestCanonSub] at hsub'
          split at hsub'
          · simp only [Option.map_eq_some_iff] at hsub'
            obtain ⟨g, hg, _⟩ := hsub'
            have hcNames : c' ∈ names := (hiff c').mp (List.mem_of_getElem? (findIdx?_eq_some_getElem hg).2)
            have hph'' : uPhApp? 0 ((Expr.app a x).instantiateLevelParams lps us) pArgs.length = some (c', vs') := hph'
            obtain ⟨vs₀, hph0, _⟩ := uPhApp?_of_instantiateLevelParams lps us hph''
            cases hn : pArgs.length with
            | zero => rw [hn] at hph0; simp [uPhApp?] at hph0
            | succ n' =>
              rw [hn] at hph0
              cases x with
              | fvar j ty =>
                simp only [uPhApp?] at hph0
                split at hph0
                · have htrue := uNestOcc_true_of_uPhApp?_lt (names := names) (us := lps.map .param)
                    (n := pArgs.length) (by omega) hph0 hcNames
                  rw [hocc.1] at htrue
                  exact nomatch htrue
                · exact nomatch hph0
              | _ => simp [uPhApp?] at hph0
          · exact nomatch hsub'
      rw [h2]
      simp only [Option.getD_none, Expr.instantiateLevelParams, uReplaceFVars]
      rw [iha (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])) hocc.1,
          ihx (fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm])) hocc.2]
  | lam ty b m iht ihb | forallE ty b m iht ihb =>
    intro hfv hocc
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at hocc
    simp only [Expr.instantiateLevelParams, uReplaceApps, uReplaceFVars]
    rw [iht (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hocc.1,
        ihb (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hocc.2]
  | letE ty v b lm iht ihv ihb =>
    intro hfv hocc
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at hocc
    simp only [Expr.instantiateLevelParams, uReplaceApps, uReplaceFVars]
    rw [iht (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hocc.1.1,
        ihv (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hocc.1.2,
        ihb (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hocc.2]
  | proj s idx sub ih =>
    intro hfv hocc
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at hocc
    simp only [Expr.instantiateLevelParams, uReplaceApps, uReplaceFVars]
    rw [ih (fun i t hm => hfv i t (by simpa [Expr.fvarLeaves] using hm)) hocc.2]

theorem uNestPhs_fvarLeaves_lt {n : Nat} :
    ∀ a ∈ uNestPhs (md := md) n, ∀ i ty, (i, ty) ∈ a.fvarLeaves → i < n := by
  intro a ha i ty hm
  simp only [uNestPhs, List.mem_map, List.mem_range] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, _⟩ := Prod.mk.inj hm
  exact hk

/-- Relates `Positivity.lean`'s `uNestCrest` at `grpNames` and `us` directly to
`LfpCtorReads`'s canonical crest `A_cj` (with `permHoles` permuting `holes` into
`names` order). -/
theorem uNestCrest_eq_replaceFVars_canon
    {names grpNames : List (Key md)} {lps : List LevelParam} {us : List Level}
    {pArgs holes permHoles : List (Expr md)} {cty A_cj instCur : Expr md}
    (hlpsNd : lps.Nodup) (husLen : us.length = lps.length)
    (hholes : grpNames.length ≤ holes.length)
    (hctyNf : cty.hasFvar = false)
    (hiff : ∀ x, x ∈ grpNames ↔ x ∈ names)
    (hperm : ∀ m c, m < names.length → names[m]? = some c →
      ∀ g, grpNames.findIdx? (· == c) = some g → permHoles[m]? = holes[g]?)
    (hA : uNestCanonCrest names (lps.map .param) pArgs.length cty = some A_cj)
    (hOcc : uNestOcc names 0 0 A_cj = false)
    (hInst : uNestCrest grpNames us pArgs holes (cty.instantiateLevelParams lps us) = some instCur) :
    instCur = uReplaceFVars (uNestKeyMap pArgs permHoles) (A_cj.instantiateLevelParams lps us) := by
  simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA
  obtain ⟨e0, he0, rfl⟩ := hA
  have heInst : uInstPisWith (uNestPhs pArgs.length) (cty.instantiateLevelParams lps us) =
      some (e0.instantiateLevelParams lps us) := by
    have h := uInstPisWith_instantiateLevelParams lps us (uNestPhs pArgs.length) he0
    rwa [uNestPhs_instLevels] at h
  simp only [uNestCrest, uNestCanonCrest, heInst, Option.map_some, Option.some.injEq] at hInst
  subst hInst
  have hfv : ∀ i ty, (i, ty) ∈ e0.fvarLeaves → i < pArgs.length := by
    intro i ty hm
    rcases uInstPisWith_fvarLeaves (uNestPhs pArgs.length) he0 (i, ty) hm with h1 | ⟨a, ha, h1⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar hctyNf] at h1; exact nomatch h1
    · exact uNestPhs_fvarLeaves_lt a ha i ty h1
  exact uReplaceApps_replaceFVars_comm hlpsNd husLen hholes hiff hperm e0 hfv hOcc

/-! ## 5. Framing, `CtxOk`, and `denoteMeta` agreement across `uReplaceFVars` -/

theorem uReplaceFVars_wscoped {d : Nat} {f : Nat → Option (Expr md)}
    (hf : ∀ i r, f i = some r → Expr.WScoped d r) :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → f i = none → i < d ∧ Expr.WScoped i ty) →
      Expr.WScoped d (uReplaceFVars f e) := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; simp [uReplaceFVars, Expr.WScoped]
  | fvar i ty _ =>
    intro h
    simp only [uReplaceFVars]
    cases hfi : f i with
    | some r => exact hf i r hfi
    | none => simpa [Expr.WScoped] using h i ty (by simp [Expr.fvarLeaves]) hfi
  | app a b iha ihb =>
    intro h
    simp only [uReplaceFVars, Expr.WScoped]
    exact ⟨iha fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => h i t (by simp [Expr.fvarLeaves, hm])⟩
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro h
    simp only [uReplaceFVars, Expr.WScoped]
    exact ⟨iht fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => h i t (by simp [Expr.fvarLeaves, hm])⟩
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [uReplaceFVars, Expr.WScoped]
    exact ⟨iht fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
           ihv fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
           ihb fun i t hm => h i t (by simp [Expr.fvarLeaves, hm])⟩
  | proj _ _ e ihe =>
    intro h
    simp only [uReplaceFVars, Expr.WScoped]
    exact ihe fun i t hm => h i t (by simpa [Expr.fvarLeaves] using hm)

theorem uReplaceFVars_looseBVarsBounded {f : Nat → Option (Expr md)}
    (hf : ∀ i r, f i = some r → r.looseBVarsBounded 0 = true) :
    ∀ {e : Expr md} {k : Nat}, e.looseBVarsBounded k = true →
      (uReplaceFVars f e).looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro k h; exact h
  | fvar i ty _ =>
    intro k _
    simp only [uReplaceFVars]
    cases hfi : f i with
    | none => rfl
    | some r => exact Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le k) (hf i r hfi)
  | app a b iha ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceFVars, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceFVars, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceFVars, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ e ihe =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceFVars] at h ⊢
    exact ihe h

theorem uReplaceFVars_fvarLeaves {f : Nat → Option (Expr md)} :
    ∀ {e : Expr md} {l : Nat × Expr md},
      l ∈ (uReplaceFVars f e).fvarLeaves →
      (∃ i r, f i = some r ∧ l ∈ r.fvarLeaves) ∨ l ∈ e.fvarLeaves := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ h; simp [uReplaceFVars, Expr.fvarLeaves] at h
  | fvar i ty _ =>
    intro l h
    simp only [uReplaceFVars] at h
    cases hfi : f i with
    | some r =>
      rw [hfi] at h; simp only [Option.getD_some] at h
      exact Or.inl ⟨i, r, hfi, h⟩
    | none =>
      rw [hfi] at h; exact Or.inr h
  | app a b iha ihb =>
    intro l h
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · rcases iha h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
    · rcases ihb h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro l h
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · rcases iht h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
    · rcases ihb h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
  | letE ty v b _ iht ihv ihb =>
    intro l h
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at h
    rcases h with (h | h) | h
    · rcases iht h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
    · rcases ihv h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
    · rcases ihb h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [Expr.fvarLeaves, h1])
  | proj _ _ e ihe =>
    intro l h
    simp only [uReplaceFVars, Expr.fvarLeaves] at h
    rcases ihe h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by simpa [Expr.fvarLeaves] using h1)

theorem uReplaceFVars_fvarLeaves_of_total {M : Nat} {f : Nat → Option (Expr md)}
    (htot : ∀ i, i < M → (f i).isSome = true) :
    ∀ {e : Expr md} {l : Nat × Expr md},
      (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M) →
      l ∈ (uReplaceFVars f e).fvarLeaves →
      ∃ i r, i < M ∧ f i = some r ∧ l ∈ r.fvarLeaves := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ h; simp [uReplaceFVars, Expr.fvarLeaves] at h
  | fvar i ty _ =>
    intro l hfv h
    have hi : i < M := hfv i ty (by simp [Expr.fvarLeaves])
    have hsome := htot i hi
    cases hfi : f i with
    | none => rw [hfi] at hsome; exact nomatch hsome
    | some r =>
      simp only [uReplaceFVars, hfi, Option.getD_some] at h
      exact ⟨i, r, hi, hfi, h⟩
  | app a b iha ihb =>
    intro l hfv h
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · exact iha (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
    · exact ihb (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro l hfv h
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · exact iht (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
    · exact ihb (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
  | letE ty v b _ iht ihv ihb =>
    intro l hfv h
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at h
    rcases h with (h | h) | h
    · exact iht (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
    · exact ihv (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
    · exact ihb (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) h
  | proj _ _ e ihe =>
    intro l hfv h
    simp only [uReplaceFVars, Expr.fvarLeaves] at h
    exact ihe (fun i t hm => hfv i t (by simpa [Expr.fvarLeaves] using hm)) h

theorem uReplaceApps_fvarLeaves_lt {M : Nat} {f : Key md → List Level → Option (Expr md)}
    {b n : Nat} (hf : ∀ c us r, f c us = some r → ∀ i ty, (i, ty) ∈ r.fvarLeaves → i < M) :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M) →
      ∀ i ty, (i, ty) ∈ (uReplaceApps f b n e).fvarLeaves → i < M := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _ _ _ h; simp [uReplaceApps, Expr.fvarLeaves] at h
  | fvar idx ty _ => intro hfv i t hm; exact hfv i t hm
  | const c vs =>
    intro _ i t hm
    simp only [uReplaceApps] at hm
    cases h : uAppHole? f b n (.const c vs) with
    | none => rw [h] at hm; simp [Expr.fvarLeaves] at hm
    | some r =>
      rw [h] at hm; simp only [Option.getD_some] at hm
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', vs'⟩, _, hfr⟩ := h
      exact hf c' vs' r hfr i t hm
  | app a x iha ihx =>
    intro hfv i t hm
    simp only [uReplaceApps] at hm
    cases h : uAppHole? f b n (.app a x) with
    | none =>
      rw [h] at hm; simp only [Option.getD_none, Expr.fvarLeaves, List.mem_append] at hm
      rcases hm with hm | hm
      · exact iha (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
      · exact ihx (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    | some r =>
      rw [h] at hm; simp only [Option.getD_some] at hm
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', vs'⟩, _, hfr⟩ := h
      exact hf c' vs' r hfr i t hm
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro hfv i t hm
    simp only [uReplaceApps, Expr.fvarLeaves, List.mem_append] at hm
    rcases hm with hm | hm
    · exact iht (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihb (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
  | letE ty v body _ iht ihv ihb =>
    intro hfv i t hm
    simp only [uReplaceApps, Expr.fvarLeaves, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact iht (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihv (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihb (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
  | proj _ _ sub ih =>
    intro hfv i t hm
    simp only [uReplaceApps, Expr.fvarLeaves] at hm
    exact ih (fun i' t' h' => hfv i' t' (by simpa [Expr.fvarLeaves] using h')) i t hm

theorem uReplaceApps_looseBVarsBounded {f : Key md → List Level → Option (Expr md)}
    {b n : Nat} (hf : ∀ c us r, f c us = some r → r.looseBVarsBounded 0 = true) :
    ∀ {e : Expr md} {k : Nat}, e.looseBVarsBounded k = true →
      (uReplaceApps f b n e).looseBVarsBounded k = true := by
  intro e
  induction e with
  | bvar _ | sort _ | fvar _ _ _ | lit _ => intro k h; exact h
  | const c vs =>
    intro k _
    simp only [uReplaceApps]
    cases h : uAppHole? f b n (.const c vs) with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', vs'⟩, _, hfr⟩ := h
      exact Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le k) (hf c' vs' r hfr)
  | app a x iha ihx =>
    intro k h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [uReplaceApps]
    cases ha : uAppHole? f b n (.app a x) with
    | none =>
      simp only [Option.getD_none, Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨iha h.1, ihx h.2⟩
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at ha
      obtain ⟨⟨c', vs'⟩, _, hfr⟩ := ha
      exact Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le k) (hf c' vs' r hfr)
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceApps, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v body _ iht ihv ihb =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceApps, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ sub ih =>
    intro k h
    simp only [Expr.looseBVarsBounded, uReplaceApps] at h ⊢
    exact ih h

theorem uInstPisWith_looseBVarsBounded :
    ∀ (args : List (Expr md)) {e res : Expr md},
      (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      e.looseBVarsBounded 0 = true →
      uInstPisWith args e = some res →
      res.looseBVarsBounded 0 = true := by
  intro args
  induction args with
  | nil => intro e res _ he h; cases h; exact he
  | cons a as ih =>
    intro e res ha he h
    cases e with
    | forallE _ body _ =>
      simp only [uInstPisWith] at h
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at he
      exact ih (fun x hx => ha x (.tail _ hx))
        (Ix.Kernel.Expr.looseBVarsBounded_instantiate1_gen (ha a List.mem_cons_self) he.2) h
    | _ => simp [uInstPisWith] at h

theorem instantiate1_of_looseBVarsBounded {v : Expr md} :
    ∀ (e : Expr md) {k : Nat}, e.looseBVarsBounded k = true → e.instantiate1 v k = e := by
  intro e
  induction e with
  | bvar idx =>
    intro k h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    split
    · omega
    · split
      · omega
      · rfl
  | sort _ | const _ _ | fvar _ _ _ | lit _ => intro _ _; rfl
  | app a b iha ihb =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, iha h.1, ihb h.2]
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, iht h.1, ihb h.2]
  | letE ty val b _ iht ihv ihb =>
    intro k h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ sub ih =>
    intro k h; simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.instantiate1, ih h]

theorem uReplaceFVars_instantiate1 {f : Nat → Option (Expr md)} {v : Expr md}
    (hf : ∀ i r, f i = some r → r.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (k : Nat),
      (uReplaceFVars f e).instantiate1 (uReplaceFVars f v) k =
      uReplaceFVars f (e.instantiate1 v k) := by
  intro e
  induction e with
  | bvar idx =>
    intro k
    simp only [uReplaceFVars, Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | fvar i ty _ =>
    intro k
    simp only [uReplaceFVars, Expr.instantiate1]
    cases hfi : f i with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      exact instantiate1_of_looseBVarsBounded r
        (Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le k) (hf i r hfi))
  | sort _ | const _ _ | lit _ => intro _; rfl
  | app a b iha ihb =>
    intro k; simp only [uReplaceFVars, Expr.instantiate1, iha k, ihb k]
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro k; simp only [uReplaceFVars, Expr.instantiate1, iht k, ihb (k + 1)]
  | letE ty val b _ iht ihv ihb =>
    intro k; simp only [uReplaceFVars, Expr.instantiate1, iht k, ihv k, ihb (k + 1)]
  | proj _ _ sub ih =>
    intro k; simp only [uReplaceFVars, Expr.instantiate1, ih k]

theorem uReplaceFVars_congr {f g : Nat → Option (Expr md)} :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → f i = g i) →
      uReplaceFVars f e = uReplaceFVars g e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar i ty _ =>
    intro h; simp only [uReplaceFVars, h i ty (by simp [Expr.fvarLeaves])]
  | app a b iha ihb =>
    intro h
    simp only [uReplaceFVars,
      iha fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
      ihb fun i t hm => h i t (by simp [Expr.fvarLeaves, hm])]
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro h
    simp only [uReplaceFVars,
      iht fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
      ihb fun i t hm => h i t (by simp [Expr.fvarLeaves, hm])]
  | letE ty v b _ iht ihv ihb =>
    intro h
    simp only [uReplaceFVars,
      iht fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
      ihv fun i t hm => h i t (by simp [Expr.fvarLeaves, hm]),
      ihb fun i t hm => h i t (by simp [Expr.fvarLeaves, hm])]
  | proj _ _ sub ih =>
    intro h
    simp only [uReplaceFVars, ih fun i t hm => h i t (by simpa [Expr.fvarLeaves] using hm)]

theorem denoteMeta_liftN_of_wscoped {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {e : Expr md} {ea : AnnotTerm}
    (hws : Expr.WScoped d e) (hden : denoteMeta m.acval env φ d e = some ea) :
    denoteMeta m.acval env φ (d + 1) e = some (ea.liftN 1 0) := by
  have hsh := denoteMeta_shiftFrom (env := env) (acval := m.acval) (φ := φ) (p := d)
    m.acval_closed e d (Nat.le_refl d) hws
  have hfix : e.shiftFrom d = e := Ix.Kernel.Expr.shiftFrom_eq_self hws.fvarsBelow
  rw [hfix, hden, Nat.sub_self] at hsh
  exact hsh

theorem fvarLeaves_instantiateLevelParams_lt {M : Nat} {lps : List LevelParam} {us : List Level} :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M) →
      ∀ i ty, (i, ty) ∈ (e.instantiateLevelParams lps us).fvarLeaves → i < M := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _ hm; simp [Expr.instantiateLevelParams, Expr.fvarLeaves] at hm
  | fvar idx ty ih =>
    intro h i t hm
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.mem_cons] at hm
    rcases hm with hm | hm
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hm
      exact h i ty (by simp [Expr.fvarLeaves])
    · exact ih (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
  | app a b iha ihb =>
    intro h i t hm
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.mem_append] at hm
    rcases hm with hm | hm
    · exact iha (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihb (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro h i t hm
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.mem_append] at hm
    rcases hm with hm | hm
    · exact iht (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihb (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
  | letE ty v b _ iht ihv ihb =>
    intro h i t hm
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact iht (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihv (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
    · exact ihb (fun i' t' h' => h i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
  | proj _ _ sub ih =>
    intro h i t hm
    simp only [Expr.instantiateLevelParams, Expr.fvarLeaves] at hm
    exact ih (fun i' t' h' => h i' t' (by simpa [Expr.fvarLeaves] using h')) i t hm

theorem noBVar_of_bvarsBelow_all {t : AnnotTerm} :
    ∀ {k : Nat}, Term.bvarsBelow k t.erase → NoBVar (fun b => k ≤ b) t := by
  induction t with
  | bvar i =>
    intro k h
    simp only [AnnotTerm.erase, Term.bvarsBelow] at h
    exact fun hle => by omega
  | sort _ | const _ _ | prf => intro _ _; trivial
  | app _ _ iha ihb => intro _ h; exact ⟨iha h.1, ihb h.2⟩
  | fst _ ih | snd _ ih | bgraph _ _ ih => intro _ h; exact ih h
  | eqE _ _ iha ihb => intro _ h; exact ⟨iha h.1, ihb h.2⟩
  | lam _ _ _ iha ihb =>
    intro k h
    refine ⟨iha h.1, NoBVar.mono (fun j hj => ?_) (ihb (k := k + 1) h.2)⟩
    cases j with
    | zero => exact False.elim hj
    | succ j => exact Nat.succ_le_succ hj
  | pi _ _ _ _ iha ihb =>
    intro k h
    refine ⟨iha h.1, NoBVar.mono (fun j hj => ?_) (ihb (k := k + 1) h.2)⟩
    cases j with
    | zero => exact False.elim hj
    | succ j => exact Nat.succ_le_succ hj
  | chain _ _ ihg ihe =>
    intro _ h; exact ⟨fun m => ihg m (h.1 m), ihe h.2⟩

theorem interp_eq_of_closed {t : AnnotTerm} (hcl : Term.Closed t.erase) (σ₁ σ₂ : Nat → V) :
    interp V σ₁ t = interp V σ₂ t := by
  have hnb : NoBVar (fun b => 0 ≤ b) t := noBVar_of_bvarsBelow_all hcl
  exact interp_congr_noBVar t hnb (fun b hb => absurd (Nat.zero_le b) hb)

/-- **Interpretation agreement across `uReplaceFVars` + `instantiateLevelParams`**:
if `e` at depth `M` under `ψC = Level.substFn φ lps us` reads to `ea`, and
`uReplaceFVars f (e.instantiateLevelParams lps us)` at depth `d` under `φ` reads to `eb`,
where each `i < M` maps under `f` to a `WScoped d`, `looseBVarsBounded 0` expression `r_i`
reading to `ra i`, then for any frames `σ_A, σ_B` matching on `0 ..< M`,
`interp V σ_A ea = interp V σ_B eb`. -/
theorem denoteMeta_uReplaceFVars_agree {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {lps : List LevelParam} {us : List Level}
    (e : Expr md) (M d : Nat) (f : Nat → Option (Expr md)) (ra : Nat → AnnotTerm)
    (ea eb : AnnotTerm)
    (hfv : ∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M)
    (hf : ∀ i, i < M → ∃ r, f i = some r ∧ Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ d r = some (ra i))
    (hfall : ∀ i r, f i = some r → Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true)
    (hA : denoteMeta m.acval env (Level.substFn φ lps us) M e = some ea)
    (hB : denoteMeta m.acval env φ d (uReplaceFVars f (e.instantiateLevelParams lps us)) = some eb)
    (σ_A σ_B : Nat → V)
    (hσ : ∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) :
    interp V σ_A ea = interp V σ_B eb := by
  match e with
  | .bvar _ =>
    rw [denoteMeta.eq_def] at hA; exact nomatch hA
  | .sort u =>
    simp only [denoteMeta_sort, Option.some.injEq] at hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars, denoteMeta_sort, Option.some.injEq] at hB
    subst hA; subst hB
    simp only [interp_sort, Level.eval_subst]
  | .const n vs =>
    have hA' : denoteMeta m.acval env φ M ((Expr.const n vs).instantiateLevelParams lps us) = some ea := by
      rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ M (.const n vs)]
      exact hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars] at hA' hB
    cases hfind : env.find? n with
    | none => simp [denoteMeta, hfind] at hB
    | some ci =>
      simp only [denoteMeta, hfind] at hA' hB
      split at hB
      · rename_i hlen
        simp only [hlen, ↓reduceIte, Option.some.injEq] at hA' hB
        rw [← hA', ← hB]
        exact interp_eq_of_closed (m.cval_closed _ _) σ_A σ_B
      · exact nomatch hB
  | .lit l =>
    have hA' : denoteMeta m.acval env φ M ((Expr.lit l).instantiateLevelParams lps us) = some ea := by
      rw [denoteMeta_instLevels (acvalParamsAt_of_core m) φ M (.lit l)]
      exact hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars] at hA' hB
    cases l with
    | natVal n =>
      simp only [denoteMeta] at hA' hB
      split at hB
      · rename_i hg
        simp only [hg, ↓reduceIte, Option.some.injEq] at hA' hB
        have hA0 : denoteMeta m.acval env φ 0 (.lit (.natVal n)) = some ea := by
          rw [← hA']; simp [denoteMeta, hg]
        rw [← hB, hA']
        exact interp_eq_of_closed
          (denote_closed m.cval_closed (e := .lit (.natVal n)) rfl rfl
            (denoteMeta_erase m.acval_erase 0 _ hA0)) σ_A σ_B
      · exact nomatch hB
    | strVal s =>
      simp only [denoteMeta] at hA' hB
      split at hB
      · rename_i hg
        simp only [hg, ↓reduceIte, Option.some.injEq] at hA' hB
        have hA0 : denoteMeta m.acval env φ 0 (.lit (.strVal s)) = some eb := by
          rw [← hB]; simp [denoteMeta, hg]
        rw [← hA', hB]
        exact interp_eq_of_closed
          (denote_closed m.cval_closed (e := .lit (.strVal s)) rfl rfl
            (denoteMeta_erase m.acval_erase 0 _ hA0)) σ_A σ_B
      · exact nomatch hB
  | .fvar i ty =>
    have hi : i < M := hfv i ty (by simp [Expr.fvarLeaves])
    obtain ⟨r, hfi, _, _, hrden⟩ := hf i hi
    simp only [denoteMeta_fvar, Option.some.injEq] at hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars, hfi, Option.getD_some] at hB
    rw [← hA]
    obtain rfl : eb = ra i := Option.some.inj (hB.symm.trans hrden)
    rw [interp_bvar]
    exact hσ i hi
  | .app a b =>
    obtain ⟨aa, ba, haA, hbA, rfl⟩ := denoteMeta_app_inv hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars] at hB
    obtain ⟨ab, bb, haB, hbB, rfl⟩ := denoteMeta_app_inv hB
    have h1 := denoteMeta_uReplaceFVars_agree m a M d f ra aa ab
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall haA haB σ_A σ_B hσ
    have h2 := denoteMeta_uReplaceFVars_agree m b M d f ra ba bb
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall hbA hbB σ_A σ_B hσ
    rw [interp_app, interp_app, h1, h2]
  | .lam ty b mb =>
    obtain ⟨ta, ba, htaA, hbaA, rfl⟩ := denoteMeta_lam_inv hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars] at hB
    obtain ⟨tb, bb, htbB, hbbB, rfl⟩ := denoteMeta_lam_inv hB
    have hdomEq := denoteMeta_uReplaceFVars_agree m ty M d f ra ta tb
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall htaA htbB σ_A σ_B hσ
    have hpw : Ix.Kernel.Model.pwBit (Level.substFn φ lps us) mb.pw =
        Ix.Kernel.Model.pwBit φ (Ix.Kernel.Level.substPW lps us mb.pw) :=
      (Ix.Kernel.Model.pwBit_substPW φ lps us mb.pw).symm
    let tyB : Expr md := uReplaceFVars f (ty.instantiateLevelParams lps us)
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
      · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi
        subst hfi
        exact ⟨by simpa only [Expr.WScoped] using And.intro (Nat.lt_succ_self d) htyBws, rfl⟩
      · simp only [f', heq, ↓reduceIte] at hfi
        exact ⟨(hfall i r hfi).1.mono (Nat.le_succ d), (hfall i r hfi).2⟩
    have hf' : ∀ i, i < M + 1 → ∃ r, f' i = some r ∧ Expr.WScoped (d + 1) r ∧
        r.looseBVarsBounded 0 = true ∧ denoteMeta m.acval env φ (d + 1) r = some (ra' i) := by
      intro i hi
      by_cases heq : i = M
      · subst heq
        exact ⟨.fvar d tyB, by simp [f'],
          by simpa only [Expr.WScoped] using And.intro (Nat.lt_succ_self d) htyBws, rfl,
          by simp [ra', denoteMeta_fvar]⟩
      · obtain ⟨r, hfi, hws, hlb, hden⟩ := hf i (by omega)
        exact ⟨r, by simp [f', heq, hfi], hws.mono (Nat.le_succ d), hlb,
          by simp only [ra', heq, ↓reduceIte]; exact denoteMeta_liftN_of_wscoped hws hden⟩
    have hfvBody : ∀ i t, (i, t) ∈ (b.instantiate1 (.fvar M ty)).fvarLeaves → i < M + 1 := by
      intro i t hm
      rcases Expr.fvarLeaves_instantiate1 b 0 hm with h1 | h1
      · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
      · simp only [Expr.fvarLeaves, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
        · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
    have hbodyEq : uReplaceFVars f' ((b.instantiate1 (.fvar M ty)).instantiateLevelParams lps us) =
        (uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0 := by
      rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1,
        ← uReplaceFVars_instantiate1 (fun i r hr => (hfall' i r hr).2)]
      have harg : uReplaceFVars f' (.fvar M (ty.instantiateLevelParams lps us)) = .fvar d tyB := by
        simp [uReplaceFVars, f']
      rw [harg]
      congr 1
      refine uReplaceFVars_congr fun i t hm => ?_
      have hi : i < M := fvarLeaves_instantiateLevelParams_lt
        (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
      simp [f', Nat.ne_of_lt hi]
    have hbbB' : denoteMeta m.acval env φ (d + 1)
        (uReplaceFVars f' ((b.instantiate1 (.fvar M ty)).instantiateLevelParams lps us)) = some bb := by
      rw [hbodyEq]; exact hbbB
    simp only [interp_lam, hpw, hdomEq]
    refine lamR_congr fun x _ => ?_
    exact denoteMeta_uReplaceFVars_agree m (b.instantiate1 (.fvar M ty)) (M + 1) (d + 1) f' ra' ba bb
      hfvBody hf' hfall' hbaA hbbB' (cons x σ_A) (cons x σ_B) fun i hi => by
        by_cases heq : i = M
        · subst heq; simp [ra', interp_bvar]
        · simp only [ra', heq, ↓reduceIte]
          rw [show M + 1 - 1 - i = (M - 1 - i) + 1 by omega, cons_succ,
            interp_liftN, shiftE_succ_cons, shiftE_zero_zero]
          exact hσ i (by omega)
  | .forallE ty b mb =>
    obtain ⟨ta, ba, htaA, hbaA, rfl⟩ := denoteMeta_forallE_inv hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars] at hB
    obtain ⟨tb, bb, htbB, hbbB, rfl⟩ := denoteMeta_forallE_inv hB
    have hdomEq := denoteMeta_uReplaceFVars_agree m ty M d f ra ta tb
      (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall htaA htbB σ_A σ_B hσ
    have hpw : Ix.Kernel.Model.pwBit (Level.substFn φ lps us) mb.pw =
        Ix.Kernel.Model.pwBit φ (Ix.Kernel.Level.substPW lps us mb.pw) :=
      (Ix.Kernel.Model.pwBit_substPW φ lps us mb.pw).symm
    let tyB : Expr md := uReplaceFVars f (ty.instantiateLevelParams lps us)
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
      · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi
        subst hfi
        exact ⟨by simpa only [Expr.WScoped] using And.intro (Nat.lt_succ_self d) htyBws, rfl⟩
      · simp only [f', heq, ↓reduceIte] at hfi
        exact ⟨(hfall i r hfi).1.mono (Nat.le_succ d), (hfall i r hfi).2⟩
    have hf' : ∀ i, i < M + 1 → ∃ r, f' i = some r ∧ Expr.WScoped (d + 1) r ∧
        r.looseBVarsBounded 0 = true ∧ denoteMeta m.acval env φ (d + 1) r = some (ra' i) := by
      intro i hi
      by_cases heq : i = M
      · subst heq
        exact ⟨.fvar d tyB, by simp [f'],
          by simpa only [Expr.WScoped] using And.intro (Nat.lt_succ_self d) htyBws, rfl,
          by simp [ra', denoteMeta_fvar]⟩
      · obtain ⟨r, hfi, hws, hlb, hden⟩ := hf i (by omega)
        exact ⟨r, by simp [f', heq, hfi], hws.mono (Nat.le_succ d), hlb,
          by simp only [ra', heq, ↓reduceIte]; exact denoteMeta_liftN_of_wscoped hws hden⟩
    have hfvBody : ∀ i t, (i, t) ∈ (b.instantiate1 (.fvar M ty)).fvarLeaves → i < M + 1 := by
      intro i t hm
      rcases Expr.fvarLeaves_instantiate1 b 0 hm with h1 | h1
      · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
      · simp only [Expr.fvarLeaves, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
        · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
    have hbodyEq : uReplaceFVars f' ((b.instantiate1 (.fvar M ty)).instantiateLevelParams lps us) =
        (uReplaceFVars f (b.instantiateLevelParams lps us)).instantiate1 (.fvar d tyB) 0 := by
      rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1,
        ← uReplaceFVars_instantiate1 (fun i r hr => (hfall' i r hr).2)]
      have harg : uReplaceFVars f' (.fvar M (ty.instantiateLevelParams lps us)) = .fvar d tyB := by
        simp [uReplaceFVars, f']
      rw [harg]
      congr 1
      refine uReplaceFVars_congr fun i t hm => ?_
      have hi : i < M := fvarLeaves_instantiateLevelParams_lt
        (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
      simp [f', Nat.ne_of_lt hi]
    have hbbB' : denoteMeta m.acval env φ (d + 1)
        (uReplaceFVars f' ((b.instantiate1 (.fvar M ty)).instantiateLevelParams lps us)) = some bb := by
      rw [hbodyEq]; exact hbbB
    simp only [interp_pi, hpw, hdomEq]
    refine piR_congr fun x _ => ?_
    exact denoteMeta_uReplaceFVars_agree m (b.instantiate1 (.fvar M ty)) (M + 1) (d + 1) f' ra' ba bb
      hfvBody hf' hfall' hbaA hbbB' (cons x σ_A) (cons x σ_B) fun i hi => by
        by_cases heq : i = M
        · subst heq; simp [ra', interp_bvar]
        · simp only [ra', heq, ↓reduceIte]
          rw [show M + 1 - 1 - i = (M - 1 - i) + 1 by omega, cons_succ,
            interp_liftN, shiftE_succ_cons, shiftE_zero_zero]
          exact hσ i (by omega)
  | .letE _ _ _ _ =>
    rw [denoteMeta.eq_def] at hA; exact nomatch hA
  | .proj s idx sub =>
    obtain ⟨sa, hsaA, hcaseA⟩ := denoteMeta_proj_inv hA
    simp only [Expr.instantiateLevelParams, uReplaceFVars] at hB
    obtain ⟨sb, hsbB, hcaseB⟩ := denoteMeta_proj_inv hB
    have hsubEq := denoteMeta_uReplaceFVars_agree m sub M d f ra sa sb
      (fun i t hm => hfv i t (by simpa [Expr.fvarLeaves] using hm)) hf hfall hsaA hsbB σ_A σ_B hσ
    rcases hcaseA with ⟨entryA, hfpA, hprojA⟩ | ⟨hfpA, hprojA⟩
    · rcases hcaseB with ⟨entryB, hfpB, hprojB⟩ | ⟨hfpB, _⟩
      · rw [hfpA] at hfpB; cases hfpB
        simp only [projNodeAV?] at hprojA hprojB
        split at hprojA
        · rename_i hle
          simp only [hle, ↓reduceIte, Option.some.injEq] at hprojA hprojB
          rw [← hprojA, ← hprojB]
          have go : ∀ k x y, interp V σ_A x = interp V σ_B y →
              interp V σ_A (projAV k x) = interp V σ_B (projAV k y) := by
            intro k
            induction k with
            | zero => intro x y h; simpa [projAV, interp_fst] using congrArg sfst h
            | succ k ih => intro x y h; exact ih _ _ (by simpa [interp_snd] using congrArg ssnd h)
          exact go _ _ _ hsubEq
        · rename_i hgt
          simp only [hgt, ↓reduceIte] at hprojA hprojB
          split at hprojA
          · rename_i hsome
            simp only [hsome, ↓reduceIte, Option.some.injEq] at hprojA hprojB
            rw [← hprojA, ← hprojB, interp_chain, interp_chain, hsubEq]
            congr 1; funext n
            exact interp_eq_of_closed (m.cval_closed _ _) σ_A σ_B
          · exact nomatch hprojA
      · rw [hfpA] at hfpB; exact nomatch hfpB
    · rcases hcaseB with ⟨_, hfpB, _⟩ | ⟨_, hprojB⟩
      · rw [hfpA] at hfpB; exact nomatch hfpB
      · rcases idx with _ | _ | idx
        · simp only [AnnotTerm.projPair?, Option.some.injEq] at hprojA hprojB
          rw [← hprojA, ← hprojB, interp_fst, interp_fst, hsubEq]
        · simp only [AnnotTerm.projPair?, Option.some.injEq] at hprojA hprojB
          rw [← hprojA, ← hprojB, interp_snd, interp_snd, hsubEq]
        · simp [AnnotTerm.projPair?] at hprojA
termination_by e.sizeB
decreasing_by all_goals (simp [Expr.sizeB, Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]; try omega)

theorem list_eq_dropLast_append_getLast {α : Type _} :
    ∀ {xs : List α} (hne : xs ≠ []), xs = xs.dropLast ++ [xs.getLast hne]
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: ys, _ => by
    have ih := list_eq_dropLast_append_getLast (xs := y :: ys) (by simp)
    simpa [List.dropLast, List.getLast] using congrArg (x :: ·) ih

theorem mkAppN_snoc (hd : AnnotTerm) :
    ∀ (xs : List AnnotTerm) (x : AnnotTerm),
      AnnotTerm.mkAppN hd (xs ++ [x]) = .app (AnnotTerm.mkAppN hd xs) x
  | [], _ => rfl
  | y :: ys, x => by
    simp only [List.cons_append, AnnotTerm.mkAppN]
    exact mkAppN_snoc (.app hd y) ys x

theorem expr_mkAppN_snoc (hd : Expr md) :
    ∀ (xs : List (Expr md)) (x : Expr md),
      Expr.mkAppN hd (xs ++ [x]) = .app (Expr.mkAppN hd xs) x
  | [], _ => rfl
  | y :: ys, x => by
    simp only [List.cons_append, Expr.mkAppN]
    exact expr_mkAppN_snoc (.app hd y) ys x

theorem denoteMeta_uReplaceFVars_mkAppN_agree {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {lps : List LevelParam} {us : List Level}
    {M d : Nat} {f : Nat → Option (Expr md)} {ra : Nat → AnnotTerm}
    (hf : ∀ i, i < M → ∃ r, f i = some r ∧ Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ d r = some (ra i))
    (hfall : ∀ i r, f i = some r → Expr.WScoped d r ∧ r.looseBVarsBounded 0 = true) :
    ∀ {n : Nat} {eA hdE : Expr md} {hdA hdB : AnnotTerm}
      {resArgsB : List (Expr md)} {asA asB : List AnnotTerm},
      asA.length = n → resArgsB.length = n → asB.length = n →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → i < M) →
      uReplaceFVars f (eA.instantiateLevelParams lps us) = Expr.mkAppN hdE resArgsB →
      denoteMeta m.acval env (Level.substFn φ lps us) M eA = some (AnnotTerm.mkAppN hdA asA) →
      denoteMeta m.acval env φ d (Expr.mkAppN hdE resArgsB) = some (AnnotTerm.mkAppN hdB asB) →
      ∀ {σ_A σ_B : Nat → V},
        (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
        ∀ k, k < n →
          interp V σ_A (asA.getD k default) = interp V σ_B (asB.getD k default) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk; omega
  | succ n ih =>
    intro eA hdE hdA hdB resArgsB asA asB hlenA hlenE hlenB hfv hEq hA hB σ_A σ_B hσ k hk
    have hneA : asA ≠ [] := by intro h; rw [h] at hlenA; simp at hlenA
    have hneE : resArgsB ≠ [] := by intro h; rw [h] at hlenE; simp at hlenE
    have hneB : asB ≠ [] := by intro h; rw [h] at hlenB; simp at hlenB
    have hspA : asA = asA.dropLast ++ [asA.getLast hneA] := list_eq_dropLast_append_getLast hneA
    have hspE : resArgsB = resArgsB.dropLast ++ [resArgsB.getLast hneE] :=
      list_eq_dropLast_append_getLast hneE
    have hspB : asB = asB.dropLast ++ [asB.getLast hneB] := list_eq_dropLast_append_getLast hneB
    rw [hspA, mkAppN_snoc] at hA
    rw [hspE, expr_mkAppN_snoc] at hEq hB
    rw [hspB, mkAppN_snoc] at hB
    match eA with
    | .app eFn eArg =>
      simp only [Expr.instantiateLevelParams, uReplaceFVars, Expr.app.injEq] at hEq
      obtain ⟨hEqFn, hEqArg⟩ := hEq
      obtain ⟨faA, aaA, hfA, haA, heqA⟩ := denoteMeta_app_inv hA
      obtain ⟨faB, aaB, hfB, haB, heqB⟩ := denoteMeta_app_inv hB
      obtain ⟨rfl, rfl⟩ := AnnotTerm.app.inj heqA
      obtain ⟨rfl, rfl⟩ := AnnotTerm.app.inj heqB
      have hlenA' : asA.dropLast.length = n := by simp [hlenA]
      have hlenE' : resArgsB.dropLast.length = n := by simp [hlenE]
      have hlenB' : asB.dropLast.length = n := by simp [hlenB]
      by_cases hkn : k < n
      · have hgetA : asA.getD k default = asA.dropLast.getD k default := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          have h := congrArg (·[k]?) hspA
          rw [List.getElem?_append_left (by omega : k < asA.dropLast.length)] at h
          rw [h]
        have hgetB : asB.getD k default = asB.dropLast.getD k default := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          have h := congrArg (·[k]?) hspB
          rw [List.getElem?_append_left (by omega : k < asB.dropLast.length)] at h
          rw [h]
        rw [hgetA, hgetB]
        exact ih hlenA' hlenE' hlenB'
          (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hEqFn hfA hfB hσ k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have hgetA : asA.getD k default = asA.getLast hneA := by
          rw [List.getD_eq_getElem?_getD]
          have h := congrArg (·[k]?) hspA
          rw [List.getElem?_append_right (by omega : asA.dropLast.length ≤ k), hlenA', Nat.sub_self] at h
          rw [h]; rfl
        have hgetB : asB.getD k default = asB.getLast hneB := by
          rw [List.getD_eq_getElem?_getD]
          have h := congrArg (·[k]?) hspB
          rw [List.getElem?_append_right (by omega : asB.dropLast.length ≤ k), hlenB', Nat.sub_self] at h
          rw [h]; rfl
        rw [hgetA, hgetB]
        rw [← hEqArg] at haB
        exact denoteMeta_uReplaceFVars_agree m eArg M d f ra _ _
          (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall haA haB σ_A σ_B hσ
    | .fvar i _ =>
      simp only [denoteMeta_fvar, Option.some.injEq] at hA
      exact nomatch hA
    | .bvar _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _
    | .lit _ | .proj _ _ _ =>
      simp [Expr.instantiateLevelParams, uReplaceFVars] at hEq

/-- **Full telescope correspondence across `uReplaceFVars`**: walking a `PosTeleD`
derivation on `eB = uReplaceFVars f (eA.instantiateLevelParams lps us)` alongside
`denoteMeta ... M eA = some (mkPisAV ab (AnnotTerm.mkAppN hdA resAsA))` equates
the declared field domains (`domAs` vs `ab.map (·.2.2)`) and the result indices
(`resAs` vs `resAsA`) on every matching pair of frames `(σ_A, σ_B)` and every
spine `fs` of length `nF`. -/
theorem denoteMeta_uReplaceFVars_tele_agree {env : Env md} (m : EnvModel V env)
    {J : JudgementsW md} {ctx : PosCtx md} {φ : LevelParam → Nat}
    {lps : List LevelParam} {us : List Level} :
    ∀ {nF j mm M base : Nat} {eA eB : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
      {f : Nat → Option (Expr md)} {ra : Nat → AnnotTerm}
      {ab abB : List (Nat × Nat × AnnotTerm)} {hdA hdB : AnnotTerm}
      {resAsA domAs resAs : List AnnotTerm},
      PosTeleD J env ctx base nF j eB ords nfs mm resArgs →
      ab.length = nF → domAs.length = nF → abB.map (·.2.2) = domAs →
      resAsA.length = resArgs.length → resAs.length = resArgs.length →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → i < M) →
      (∀ i, i < M → ∃ r, f i = some r ∧ Expr.WScoped (base + j) r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ (base + j) r = some (ra i)) →
      (∀ i r, f i = some r → Expr.WScoped (base + j) r ∧ r.looseBVarsBounded 0 = true) →
      uReplaceFVars f (eA.instantiateLevelParams lps us) = eB →
      denoteMeta m.acval env (Level.substFn φ lps us) M eA =
        some (mkPisAV ab (AnnotTerm.mkAppN hdA resAsA)) →
      denoteMeta m.acval env φ (base + j) eB =
        some (mkPisAV abB (AnnotTerm.mkAppN hdB resAs)) →
      ∀ {σ_A σ_B : Nat → V},
        (∀ i, i < M → σ_A (M - 1 - i) = interp V σ_B (ra i)) →
        (∀ fs : List V, SpineFit σ_A (ab.map (·.2.2)) fs ↔ SpineFit σ_B domAs fs) ∧
        (∀ i F_A F_B, (ab.map (·.2.2))[i]? = some F_A → domAs[i]? = some F_B →
          ∀ vs : List V, vs.length = i →
            interp V (consList vs σ_A) F_A = interp V (consList vs σ_B) F_B) ∧
        ∀ fs : List V, fs.length = nF → ∀ k, k < resAsA.length →
          interp V (consList fs σ_A) (resAsA.getD k default) =
          interp V (consList fs σ_B) (resAs.getD k default) := by
  intro nF
  induction nF with
  | zero =>
    intro j mm M base eA eB ords nfs resArgs f ra ab abB hdA hdB resAsA domAs resAs
      hpt habLen hdomLen hmapB hresALen hresLen hfv hf hfall hEq hA hB σ_A σ_B hσ
    cases hpt with
    | @nil _ _ _ _ hty _ hmm hlen hargs =>
      obtain rfl := List.eq_nil_of_length_eq_zero habLen
      obtain rfl := List.eq_nil_of_length_eq_zero hdomLen
      have habB0 : abB = [] := by cases abB with | nil => rfl | cons _ _ => simp at hmapB
      subst habB0
      refine ⟨fun fs => by cases fs <;> simp [SpineFit],
        fun _ _ _ h => by simp at h, fun fs hfs k hk => ?_⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hfs
      exact denoteMeta_uReplaceFVars_mkAppN_agree m hf hfall rfl hresALen.symm
        (hresLen.trans hresALen.symm) hfv hEq (by simpa [mkPisAV] using hA)
        (by simpa [mkPisAV] using hB) hσ k hk
  | succ nF ih =>
    intro j mm M base eA eB ords nfs resArgs f ra ab abB hdA hdB resAsA domAs resAs
      hpt habLen hdomLen hmapB hresALen hresLen hfv hf hfall hEq hA hB σ_A σ_B hσ
    cases hpt with
    | @cons _ _ _ _ _ domB bodyB domNf mbB ord0 ords' restNfs _ hfd hord hu4 hrest =>
      cases ab with
      | nil => simp at habLen
      | cons dA abRest =>
      cases domAs with
      | nil => simp at hdomLen
      | cons domA0 domAsRest =>
      cases abB with
      | nil => simp at hmapB
      | cons dB abBRest =>
        simp only [List.map_cons, List.cons.injEq] at hmapB
        obtain ⟨rfl, hmapRest⟩ := hmapB
        obtain ⟨daB, baB, hdomB, hbodyB, hpiB⟩ := denoteMeta_forallE_inv hB
        obtain ⟨_, _, hdaBeq, hbaBeq⟩ := AnnotTerm.pi.inj hpiB
        subst hdaBeq
        match eA with
        | .forallE domA bodyA mbA =>
          simp only [Expr.instantiateLevelParams, uReplaceFVars, Expr.forallE.injEq] at hEq
          obtain ⟨hEqDom, hEqBody, _⟩ := hEq
          obtain ⟨daA, baA, hdomA, hbodyA, hpiA⟩ := denoteMeta_forallE_inv hA
          obtain ⟨_, _, hdaAeq, hbaAeq⟩ := AnnotTerm.pi.inj hpiA
          subst hdaAeq
          have hdomEq : interp V σ_A dA.2.2 = interp V σ_B dB.2.2 := by
            rw [← hEqDom] at hdomB
            exact denoteMeta_uReplaceFVars_agree m domA M (base + j) f ra dA.2.2 dB.2.2
              (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm])) hf hfall hdomA hdomB σ_A σ_B hσ
          have hdomBws : Expr.WScoped (base + j) domB := by
            rw [← hEqDom]
            exact uReplaceFVars_wscoped (fun i r hr => (hfall i r hr).1) fun i t hm hnone => by
              have hi : i < M := fvarLeaves_instantiateLevelParams_lt
                (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
              obtain ⟨r0, hr0, _⟩ := hf i hi
              rw [hr0] at hnone; exact nomatch hnone
          let f' : Nat → Option (Expr md) := fun i => if i = M then some (.fvar (base + j) domB) else f i
          let ra' : Nat → AnnotTerm := fun i => if i = M then .bvar 0 else (ra i).liftN 1 0
          have hfall' : ∀ i r, f' i = some r →
              Expr.WScoped (base + (j + 1)) r ∧ r.looseBVarsBounded 0 = true := by
            intro i r hfi
            by_cases heq : i = M
            · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi
              subst hfi
              refine ⟨?_, rfl⟩
              rw [show base + (j + 1) = base + j + 1 by omega]
              exact by simpa only [Expr.WScoped] using And.intro (Nat.lt_succ_self (base + j)) hdomBws
            · simp only [f', heq, ↓reduceIte] at hfi
              exact ⟨(hfall i r hfi).1.mono (by omega), (hfall i r hfi).2⟩
          have hf' : ∀ i, i < M + 1 → ∃ r, f' i = some r ∧ Expr.WScoped (base + (j + 1)) r ∧
              r.looseBVarsBounded 0 = true ∧ denoteMeta m.acval env φ (base + (j + 1)) r = some (ra' i) := by
            intro i hi
            by_cases heq : i = M
            · subst heq
              refine ⟨.fvar (base + j) domB, by simp [f'], ?_, rfl, ?_⟩
              · rw [show base + (j + 1) = base + j + 1 by omega]
                exact by simpa only [Expr.WScoped] using And.intro (Nat.lt_succ_self (base + j)) hdomBws
              · simp only [ra', ↓reduceIte, denoteMeta_fvar, show base + (j + 1) - 1 - (base + j) = 0 by omega]
            · obtain ⟨r, hfi, hws, hlb, hden⟩ := hf i (by omega)
              refine ⟨r, by simp [f', heq, hfi], hws.mono (by omega), hlb, ?_⟩
              simp only [ra', heq, ↓reduceIte]
              rw [show base + (j + 1) = base + j + 1 by omega]
              exact denoteMeta_liftN_of_wscoped hws hden
          have hfvBody : ∀ i t, (i, t) ∈ (bodyA.instantiate1 (.fvar M domA)).fvarLeaves → i < M + 1 := by
            intro i t hm
            rcases Expr.fvarLeaves_instantiate1 bodyA 0 hm with h1 | h1
            · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
            · simp only [Expr.fvarLeaves, List.mem_cons] at h1
              rcases h1 with h1 | h1
              · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
              · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
          have hEqBody' : uReplaceFVars f' ((bodyA.instantiate1 (.fvar M domA)).instantiateLevelParams lps us) =
              bodyB.instantiate1 (.fvar (base + j) domB) := by
            rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1,
              ← uReplaceFVars_instantiate1 (fun i r hr => (hfall' i r hr).2)]
            have harg : uReplaceFVars f' (.fvar M (domA.instantiateLevelParams lps us)) =
                .fvar (base + j) domB := by
              simp [uReplaceFVars, f']
            rw [harg, ← hEqBody]
            congr 1
            refine uReplaceFVars_congr fun i t hm => ?_
            have hi : i < M := fvarLeaves_instantiateLevelParams_lt
              (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
            simp [f', Nat.ne_of_lt hi]
          have hbodyB' : denoteMeta m.acval env φ (base + (j + 1))
              (bodyB.instantiate1 (.fvar (base + j) domB)) =
              some (mkPisAV abBRest (AnnotTerm.mkAppN hdB resAs)) := by
            rw [show base + (j + 1) = base + j + 1 by omega, hbaBeq]
            exact hbodyB
          have hbodyA' : denoteMeta m.acval env (Level.substFn φ lps us) (M + 1)
              (bodyA.instantiate1 (.fvar M domA)) =
              some (mkPisAV abRest (AnnotTerm.mkAppN hdA resAsA)) := by
            rw [hbaAeq]; exact hbodyA
          have hStep : ∀ x : V,
              (∀ fs : List V, SpineFit (cons x σ_A) (abRest.map (·.2.2)) fs ↔
                SpineFit (cons x σ_B) domAsRest fs) ∧
              (∀ i F_A F_B, (abRest.map (·.2.2))[i]? = some F_A → domAsRest[i]? = some F_B →
                ∀ vs : List V, vs.length = i →
                  interp V (consList vs (cons x σ_A)) F_A = interp V (consList vs (cons x σ_B)) F_B) ∧
              ∀ fs : List V, fs.length = nF → ∀ k, k < resAsA.length →
                interp V (consList fs (cons x σ_A)) (resAsA.getD k default) =
                interp V (consList fs (cons x σ_B)) (resAs.getD k default) := by
            intro x
            exact ih hrest (by simpa using habLen) (by simpa using hdomLen) hmapRest hresALen hresLen
              hfvBody hf' hfall' hEqBody' hbodyA' hbodyB'
              fun i hi => by
                by_cases heq : i = M
                · subst heq; simp [ra', interp_bvar]
                · simp only [ra', heq, ↓reduceIte]
                  rw [show M + 1 - 1 - i = (M - 1 - i) + 1 by omega, cons_succ,
                    interp_liftN, shiftE_succ_cons, shiftE_zero_zero]
                  exact hσ i (by omega)
          refine ⟨fun fs => ?_, fun i F_A F_B hFA hFB vs hvs => ?_, fun fs hfs k hk => ?_⟩
          · cases fs with
            | nil => simp [SpineFit]
            | cons x fs =>
              simp only [List.map_cons, SpineFit, hdomEq]
              exact and_congr_right fun _ => (hStep x).1 fs
          · cases i with
            | zero =>
              obtain rfl := List.eq_nil_of_length_eq_zero hvs
              simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hFA hFB
              subst hFA; subst hFB; exact hdomEq
            | succ i =>
              cases vs with
              | nil => simp at hvs
              | cons x vs =>
                simp only [List.map_cons, List.getElem?_cons_succ] at hFA
                simp only [List.getElem?_cons_succ] at hFB
                exact (hStep x).2.1 i F_A F_B hFA hFB vs (by simpa using hvs)
          · cases fs with
            | nil => simp at hfs
            | cons x fs =>
              simp only [consList]
              exact (hStep x).2.2 fs (by simpa using hfs) k hk
        | .fvar i _ =>
          simp only [denoteMeta_fvar, Option.some.injEq] at hA
          exact nomatch hA
        | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _
        | .lit _ | .proj _ _ _ =>
          simp [Expr.instantiateLevelParams, uReplaceFVars] at hEq

theorem expr_mkAppN_fvar_len :
    ∀ {n : Nat} {xs ys : List (Expr md)} {i j : Nat} {t1 t2 : Expr md},
      xs.length = n →
      Expr.mkAppN (.fvar i t1) xs = Expr.mkAppN (.fvar j t2) ys → xs.length = ys.length := by
  intro n
  induction n with
  | zero =>
    intro xs ys i j t1 t2 hlen hEq
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hsp := list_eq_dropLast_append_getLast (xs := y :: ys) (by simp)
      rw [hsp, expr_mkAppN_snoc] at hEq
      exact nomatch hEq
  | succ n ih =>
    intro xs ys i j t1 t2 hlen hEq
    have hneX : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hspX := list_eq_dropLast_append_getLast hneX
    rw [hspX, expr_mkAppN_snoc] at hEq
    cases ys with
    | nil => exact nomatch hEq
    | cons y ys' =>
      have hneY : y :: ys' ≠ [] := by simp
      have hspY := list_eq_dropLast_append_getLast hneY
      rw [hspY, expr_mkAppN_snoc, Expr.app.injEq] at hEq
      have h1 := ih (by simp [hlen]) hEq.1
      have h2 : xs.dropLast.length + 1 = xs.length := by simp [hlen]
      have h3 : (y :: ys').dropLast.length + 1 = (y :: ys').length := by simp
      omega

theorem expr_mkAppN_fvar_isFvarOrApp (j : Nat) (hty : Expr md) :
    ∀ (xs : List (Expr md)),
      (∃ i t, Expr.mkAppN (.fvar j hty) xs = .fvar i t) ∨
      (∃ f a, Expr.mkAppN (.fvar j hty) xs = .app f a)
  | [] => Or.inl ⟨j, hty, rfl⟩
  | x :: xs => by
    have hsp := list_eq_dropLast_append_getLast (xs := x :: xs) (by simp)
    rw [hsp, expr_mkAppN_snoc]
    exact Or.inr ⟨_, _, rfl⟩

theorem denoteMeta_mkAppN_bvar_uReplaceFVars_len {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {lps : List LevelParam} {us : List Level} :
    ∀ {n : Nat} {M : Nat} {eA : Expr md} {b : Nat} {asA : List AnnotTerm}
      {f : Nat → Option (Expr md)} {j : Nat} {hty : Expr md} {resArgs : List (Expr md)},
      asA.length = n →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → i < M) →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → b = M - 1 - i → ∃ j' ty', f i = some (.fvar j' ty')) →
      uReplaceFVars f (eA.instantiateLevelParams lps us) = Expr.mkAppN (.fvar j hty) resArgs →
      denoteMeta m.acval env (Level.substFn φ lps us) M eA = some (AnnotTerm.mkAppN (.bvar b) asA) →
      asA.length = resArgs.length := by
  intro n
  induction n with
  | zero =>
    intro M eA b asA f j hty resArgs hlen hfv hfb hEq hA
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp only [AnnotTerm.mkAppN] at hA
    cases eA with
    | fvar i ty =>
      simp only [denoteMeta_fvar, Option.some.injEq, AnnotTerm.bvar.injEq] at hA
      obtain ⟨j', ty', hfi⟩ := hfb i ty (by simp [Expr.fvarLeaves]) hA.symm
      simp only [Expr.instantiateLevelParams, uReplaceFVars, hfi, Option.getD_some] at hEq
      exact expr_mkAppN_fvar_len (xs := []) rfl hEq
    | app _ _ =>
      obtain ⟨_, _, _, _, h⟩ := denoteMeta_app_inv hA; exact nomatch h
    | bvar _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rcases expr_mkAppN_fvar_isFvarOrApp j hty resArgs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        rw [h] at hEq <;> simp [Expr.instantiateLevelParams, uReplaceFVars] at hEq
  | succ n ih =>
    intro M eA b asA f j hty resArgs hlen hfv hfb hEq hA
    have hneA : asA ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hspA := list_eq_dropLast_append_getLast hneA
    rw [hspA, mkAppN_snoc] at hA
    cases eA with
    | app eFn eArg =>
      obtain ⟨fa, aa, hfa, _, hpair⟩ := denoteMeta_app_inv hA
      obtain ⟨rfl, rfl⟩ := AnnotTerm.app.inj hpair
      simp only [Expr.instantiateLevelParams, uReplaceFVars] at hEq
      cases resArgs with
      | nil => exact nomatch hEq
      | cons r rs =>
        have hneR : r :: rs ≠ [] := by simp
        have hspR := list_eq_dropLast_append_getLast hneR
        rw [hspR, expr_mkAppN_snoc, Expr.app.injEq] at hEq
        have h1 := ih (by simp [hlen])
          (fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))
          (fun i t hm hb => hfb i t (by simp [Expr.fvarLeaves, hm]) hb)
          hEq.1 hfa
        have h2 : asA.dropLast.length + 1 = asA.length := by simp [hlen]
        have h3 : (r :: rs).dropLast.length + 1 = (r :: rs).length := by simp
        omega
    | fvar _ _ =>
      simp only [denoteMeta_fvar, Option.some.injEq] at hA; exact nomatch hA
    | bvar _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rcases expr_mkAppN_fvar_isFvarOrApp j hty resArgs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        rw [h] at hEq <;> simp [Expr.instantiateLevelParams, uReplaceFVars] at hEq

theorem denoteMeta_uReplaceFVars_tele_resLen {env : Env md} (m : EnvModel V env)
    {J : JudgementsW md} {ctx : PosCtx md} {φ : LevelParam → Nat}
    {lps : List LevelParam} {us : List Level} :
    ∀ {nF j mm M base : Nat} {eA eB : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
      {f : Nat → Option (Expr md)} {ab : List (Nat × Nat × AnnotTerm)}
      {b : Nat} {resAsA : List AnnotTerm},
      PosTeleD J env ctx base nF j eB ords nfs mm resArgs →
      ab.length = nF →
      (∀ i ty, (i, ty) ∈ eA.fvarLeaves → i < M) →
      (∀ i r, f i = some r → r.looseBVarsBounded 0 = true) →
      (∀ i, i < M → b = nF + (M - 1 - i) → ∃ j' ty', f i = some (.fvar j' ty')) →
      uReplaceFVars f (eA.instantiateLevelParams lps us) = eB →
      denoteMeta m.acval env (Level.substFn φ lps us) M eA =
        some (mkPisAV ab (AnnotTerm.mkAppN (.bvar b) resAsA)) →
      resAsA.length = resArgs.length := by
  intro nF
  induction nF with
  | zero =>
    intro j mm M base eA eB ords nfs resArgs f ab b resAsA hpt habLen hfv _ hfb hEq hA
    cases hpt with
    | @nil _ _ _ _ hty _ hmm hlen hargs =>
      obtain rfl := List.eq_nil_of_length_eq_zero habLen
      exact denoteMeta_mkAppN_bvar_uReplaceFVars_len m rfl hfv
        (fun i ty hm hb => hfb i (hfv i ty hm) (by simpa using hb)) hEq (by simpa [mkPisAV] using hA)
  | succ nF ih =>
    intro j mm M base eA eB ords nfs resArgs f ab b resAsA hpt habLen hfv hflb hfb hEq hA
    cases hpt with
    | @cons _ _ _ _ _ domB bodyB domNf mbB ord0 ords' restNfs _ hfd hord hu4 hrest =>
      cases ab with
      | nil => simp at habLen
      | cons dA abRest =>
        match eA with
        | .forallE domA bodyA mbA =>
          simp only [Expr.instantiateLevelParams, uReplaceFVars, Expr.forallE.injEq] at hEq
          obtain ⟨_, hEqBody, _⟩ := hEq
          obtain ⟨daA, baA, _, hbodyA, hpiA⟩ := denoteMeta_forallE_inv hA
          obtain ⟨_, _, _, hbaAeq⟩ := AnnotTerm.pi.inj hpiA
          let f' : Nat → Option (Expr md) := fun i => if i = M then some (.fvar (base + j) domB) else f i
          have hflb' : ∀ i r, f' i = some r → r.looseBVarsBounded 0 = true := by
            intro i r hfi
            by_cases heq : i = M
            · simp only [f', heq, ↓reduceIte, Option.some.injEq] at hfi; subst hfi; rfl
            · simp only [f', heq, ↓reduceIte] at hfi; exact hflb i r hfi
          have hfvBody : ∀ i t, (i, t) ∈ (bodyA.instantiate1 (.fvar M domA)).fvarLeaves → i < M + 1 := by
            intro i t hm
            rcases Expr.fvarLeaves_instantiate1 bodyA 0 hm with h1 | h1
            · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
            · simp only [Expr.fvarLeaves, List.mem_cons] at h1
              rcases h1 with h1 | h1
              · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; omega
              · exact Nat.lt_succ_of_lt (hfv i t (by simp [Expr.fvarLeaves, h1]))
          have hEqBody' : uReplaceFVars f' ((bodyA.instantiate1 (.fvar M domA)).instantiateLevelParams lps us) =
              bodyB.instantiate1 (.fvar (base + j) domB) := by
            rw [Ix.Kernel.Expr.instantiateLevelParams_instantiate1,
              ← uReplaceFVars_instantiate1 hflb']
            have harg : uReplaceFVars f' (.fvar M (domA.instantiateLevelParams lps us)) =
                .fvar (base + j) domB := by simp [uReplaceFVars, f']
            rw [harg, ← hEqBody]
            congr 1
            refine uReplaceFVars_congr fun i t hm => ?_
            have hi : i < M := fvarLeaves_instantiateLevelParams_lt
              (fun i' t' h' => hfv i' t' (by simp [Expr.fvarLeaves, h'])) i t hm
            simp [f', Nat.ne_of_lt hi]
          exact ih (b := b) hrest (by simpa using habLen) hfvBody hflb'
            (fun i hi hb => by
              by_cases heq : i = M
              · subst heq; exact ⟨base + j, domB, by simp [f']⟩
              · obtain ⟨j', ty', hfi⟩ := hfb i (by omega) (by omega)
                exact ⟨j', ty', by simp [f', heq, hfi]⟩)
            hEqBody' (by rw [← hbaAeq] at hbodyA; exact hbodyA)
        | .fvar i _ => simp only [denoteMeta_fvar, Option.some.injEq] at hA; exact nomatch hA
        | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _
        | .lit _ | .proj _ _ _ => simp [Expr.instantiateLevelParams, uReplaceFVars] at hEq

/-! ## 6. Frame projection (`projRel`) & reflexive domain closure (`refDomRel`) -/

/-- Drop the innermost `k` slots from a frame. -/
def shiftFrame (k : Nat) (ρ : Nat → V) : Nat → V :=
  fun j => ρ (j + k)

theorem sat_drop :
    ∀ {k : Nat} {Δ : List AnnotTerm} {ρ : Nat → V},
      Sat V Δ ρ → Sat V (Δ.drop k) (shiftFrame k ρ)
  | 0, _, _, h => h
  | _ + 1, [], _, _ => fun _ _ h => by simp at h
  | k + 1, _ :: Δ, ρ, h => by
    have htl := Sat_tail h
    have ih := sat_drop (k := k) htl
    have hfn : shiftFrame k (fun j => ρ (j + 1)) = shiftFrame (k + 1) ρ := by
      funext j; simp only [shiftFrame]; rw [show j + k + 1 = j + (k + 1) by omega]
    rwa [hfn] at ih

/-- Project a frame relation at depth `dep` down by `k` slots (e.g. `k = dep - ctxBase.hi`). -/
def projRel (k : Nat) (R : FrameRel V) : FrameRel V :=
  fun σ₁ σ₂ => ∃ ρ₁ ρ₂, R ρ₁ ρ₂ ∧ σ₁ = shiftFrame k ρ₁ ∧ σ₂ = shiftFrame k ρ₂

omit [SetTheory V] in
theorem projRel_symm {k : Nat} {R : FrameRel V} (h : R.Symm) : (projRel k R).Symm := by
  rintro σ₁ σ₂ ⟨ρ₁, ρ₂, hR, rfl, rfl⟩
  exact ⟨ρ₂, ρ₁, h ρ₁ ρ₂ hR, rfl, rfl⟩

omit [SetTheory V] in
theorem projRel_agreesOff {k : Nat} {R : FrameRel V} {ctx ctxBase : PosCtx md} {dep : Nat}
    (hbase : ctxBase = ctx ∨ ctxBase = ctx.resetCont) (hdep : ctx.hi ≤ dep) (hk : k = dep - ctxBase.hi)
    (hAg : R.AgreesOff (ctx.isHolePos dep)) :
    (projRel k R).AgreesOff (ctxBase.isHolePos ctxBase.hi) := by
  have hle : ctxBase.hi ≤ ctx.hi := by
    rcases hbase with rfl | rfl
    · exact Nat.le_refl _
    · simp only [PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, List.length_nil, Nat.add_zero]
      omega
  rintro _ _ ⟨ρ₁, ρ₂, hR, rfl, rfl⟩ i hi
  simp only [PosCtx.isHolePos, Nat.sub_self, Nat.zero_le, true_and, Nat.not_lt] at hi
  have hnP : ctxBase.nP = ctx.nP := by rcases hbase with rfl | rfl <;> rfl
  refine hAg ρ₁ ρ₂ hR (i + k) ?_
  simp only [PosCtx.isHolePos]
  omega

theorem projRel_richOn {k : Nat} {R : FrameRel V} {ctx ctxBase : PosCtx md} {dep : Nat}
    (hbase : ctxBase = ctx ∨ ctxBase = ctx.resetCont) (hdep : ctx.hi ≤ dep) (hk : k = dep - ctxBase.hi)
    (hrich : RichOn (ctx.holeQ dep) R) :
    RichOn (ctxBase.holeQ ctxBase.hi) (projRel k R) := by
  have hle : ctxBase.hi ≤ ctx.hi := by
    rcases hbase with rfl | rfl
    · exact Nat.le_refl _
    · simp only [PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, List.length_nil, Nat.add_zero]
      omega
  have hnP : ctxBase.nP = ctx.nP := by rcases hbase with rfl | rfl <;> rfl
  have hQsub : ∀ (i : Nat) (vs : List V), ctxBase.holeQ ctxBase.hi i vs.length →
      ctx.holeQ dep (i + k) vs.length := by
    intro i vs ⟨m, hm, hi, har⟩
    rcases hbase with rfl | rfl
    · refine ⟨m, hm, ?_, har⟩
      simp only [PosCtx.hi] at hi hk hdep ⊢
      omega
    · have hmk : m < ctx.k := by
        simpa [PosCtx.resetCont, PosCtx.totalHoles, PosCtx.k] using hm
      have hmk' : m < ctx.names.length := hmk
      have htot : m < ctx.totalHoles := by unfold PosCtx.totalHoles; omega
      refine ⟨m, htot, ?_, ?_⟩
      · dsimp only [PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
          List.length_nil, Nat.add_zero] at hi hk hdep hmk ⊢
        omega
      · rw [PosCtx.holeAr_lt_k hmk]
        simp only [PosCtx.resetCont, PosCtx.holeAr, PosCtx.k, hmk', ↓reduceIte] at har
        exact har
  rintro _ _ ⟨ρ₁, ρ₀, hR, rfl, rfl⟩ i vs hQ hpt
  obtain ⟨ρ'', hR'', hle'', z₀, hz₀, hne⟩ := hrich ρ₁ ρ₀ hR (i + k) vs (hQsub i vs hQ) hpt
  refine ⟨shiftFrame k ρ'', ⟨ρ₁, ρ'', hR'', rfl, rfl⟩, ?_, z₀, hz₀, hne⟩
  rintro ⟨j, us, y⟩ hQj hy
  exact hle'' (j + k, us, y) (hQsub j us hQj) hy

/-- Reflexive closure of `R` on its domain: preserves `Symm`, `AgreesOff`, `Sat`, and `RichOn`. -/
def refDomRel (R : FrameRel V) : FrameRel V :=
  fun σ₁ σ₂ => R σ₁ σ₂ ∨ (σ₁ = σ₂ ∧ ∃ σ₀, R σ₁ σ₀)

omit [SetTheory V] in
theorem refDomRel_symm {R : FrameRel V} (h : R.Symm) : (refDomRel R).Symm := by
  rintro σ₁ σ₂ (hR | ⟨rfl, σ₀, hR⟩)
  · exact Or.inl (h σ₁ σ₂ hR)
  · exact Or.inr ⟨rfl, σ₀, hR⟩

omit [SetTheory V] in
theorem refDomRel_agreesOff {R : FrameRel V} {P : Nat → Prop} (h : R.AgreesOff P) :
    (refDomRel R).AgreesOff P := by
  rintro σ₁ σ₂ (hR | ⟨rfl, _⟩) i hi
  · exact h σ₁ σ₂ hR i hi
  · rfl

theorem refDomRel_richOn {Q : Nat → Nat → Prop} {R : FrameRel V} (h : RichOn Q R) :
    RichOn Q (refDomRel R) := by
  rintro σ₁ σ₀ (hR | ⟨rfl, σ', hR⟩) i vs hQ hpt
  · obtain ⟨σ'', hR'', hle, z₀, hz₀, hne⟩ := h σ₁ σ₀ hR i vs hQ hpt
    exact ⟨σ'', Or.inl hR'', hle, z₀, hz₀, hne⟩
  · obtain ⟨σ'', hR'', hle, z₀, hz₀, hne⟩ := h σ₁ σ' hR i vs hQ hpt
    exact ⟨σ'', Or.inl hR'', hle, z₀, hz₀, hne⟩

/-- Iterated weakening of `denoteMeta` on a `d₀`-scoped expression. -/
theorem denoteMeta_weaken_add {env : Env md} (m : EnvModel V env) {φ : LevelParam → Nat} :
    ∀ (k : Nat) {d₀ : Nat} {e : Expr md}, Expr.WScoped d₀ e →
      denoteMeta m.acval env φ (d₀ + k) e =
        (denoteMeta m.acval env φ d₀ e).map (AnnotTerm.liftN k · 0)
  | 0, _, _, _ => by
      cases h : denoteMeta m.acval env φ _ _ with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        exact (AnnotTerm.liftN_zero a 0).symm
  | k + 1, d₀, e, hws => by
      have hws' : Expr.WScoped (d₀ + k) e := hws.mono (by omega)
      rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega,
        denoteMeta_weaken_top (fun n ψ j => m.acval_closed n ψ j) hws',
        denoteMeta_weaken_add m k hws]
      cases denoteMeta m.acval env φ d₀ e with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        rw [AnnotTerm.liftN_liftN a 1 k 0, Nat.add_comm]

/-- `denoteMeta` on a `d₀`-scoped expression lowers from `d ≥ d₀` to `d₀` with `liftN (d - d₀) 0`. -/
theorem denoteMeta_drop_wscoped {env : Env md} (m : EnvModel V env) {φ : LevelParam → Nat}
    {e : Expr md} {d₀ d : Nat} {ea : AnnotTerm}
    (hle : d₀ ≤ d) (hws : Expr.WScoped d₀ e)
    (hden : denoteMeta m.acval env φ d e = some ea) :
    ∃ ea₀, denoteMeta m.acval env φ d₀ e = some ea₀ ∧ ea = ea₀.liftN (d - d₀) 0 := by
  have h := denoteMeta_weaken_add m (φ := φ) (d - d₀) hws
  rw [show d₀ + (d - d₀) = d by omega, hden] at h
  cases h0 : denoteMeta m.acval env φ d₀ e with
  | none => rw [h0] at h; simp at h
  | some ea₀ =>
    rw [h0] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨ea₀, rfl, h⟩

/-- Prefix-closed context currency: every fvar leaf `(i, ty)` of `e` is well-denoted
and agrees with `Δa[d - 1 - i]` already at the prefix `Δa.drop (d - i)` where fvar `i`
was introduced. Strictly implies `CtxOk` at EVERY prefix `d₀ ≤ d` (even when dropped
binders in `Δa.take (d - d₀)` are uninhabited, e.g. `False → List T`). -/
def CtxOkPrefix {env : Env md} (m : EnvModel V env) (φ : LevelParam → Nat)
    (d : Nat) (Δa : List AnnotTerm) (e : Expr md) : Prop :=
  Δa.length = d ∧
  ∀ l ∈ e.fvarLeaves, l.1 < d ∧ Expr.WScoped l.1 l.2 ∧
    ∃ Aa,
      denoteMeta m.acval env φ l.1 l.2 = some Aa ∧
      Δa[d - 1 - l.1]? = some Aa ∧
      (∀ σ : Nat → V, Sat V (Δa.drop (d - l.1)) σ → WellDenotedV V σ Aa)

theorem CtxOkPrefix.of_subset {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {Δa : List AnnotTerm} {e₁ e₂ : Expr md}
    (h : CtxOkPrefix m φ d Δa e₂) (hsub : Rules.LeavesSub e₁ e₂) :
    CtxOkPrefix m φ d Δa e₁ :=
  ⟨h.1, fun l hl => h.2 l (hsub l hl)⟩

theorem CtxOkPrefix.toCtxOk {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {Δa : List AnnotTerm} {e : Expr md}
    (h : CtxOkPrefix m φ d Δa e) : CtxOk m φ d Δa e := by
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨hlt, hws, Aa, hden0, hget, hwd⟩ := h.2 l hl
  have hdenD : denoteMeta m.acval env φ d l.2 = some (Aa.liftN (d - l.1) 0) := by
    have heq := denoteMeta_weaken_add m (φ := φ) (d - l.1) hws
    rw [show l.1 + (d - l.1) = d by omega, hden0] at heq
    simpa using heq
  refine ⟨hlt, hws.fvarsBelow, Aa.liftN (d - l.1) 0, Aa, hdenD, hget, ?_, ?_⟩
  · intro ρ _
    rw [interp_liftN]
    congr 1; funext j
    simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]
    congr 1; omega
  · intro ρ hρ
    have hsat : Sat V (Δa.drop (d - l.1)) (shiftFrame (d - l.1) ρ) := sat_drop hρ
    have hsh : shiftE (d - l.1) 0 ρ = shiftFrame (d - l.1) ρ := by
      funext j; simp [shiftE, shiftFrame]
    constructor
    · rw [WellDenoted_liftN, hsh]; exact (hwd _ hsat).1
    · rw [AnnotValid_liftN, hsh]; exact (hwd _ hsat).2

theorem CtxOkPrefix.open {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {Δa : List AnnotTerm} {body dom : Expr md} {da : AnnotTerm}
    (hB : CtxOkPrefix m φ d Δa body) (hD : CtxOkPrefix m φ d Δa dom)
    (hwsD : Expr.WScoped d dom) (hda : denoteMeta m.acval env φ d dom = some da)
    (hgD : Rules.Graded V Δa da) :
    CtxOkPrefix m φ (d + 1) (da :: Δa) (body.instantiate1 (.fvar d dom)) := by
  refine ⟨by simp [hB.1], fun l hl => ?_⟩
  rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
  · obtain ⟨hlt, hws, Aa, hden0, hget, hwd⟩ := hB.2 l hl'
    refine ⟨Nat.lt_succ_of_lt hlt, hws, Aa, hden0, ?_, ?_⟩
    · rw [show d + 1 - 1 - l.1 = (d - 1 - l.1) + 1 by omega]; simpa using hget
    · rw [show d + 1 - l.1 = (d - l.1) + 1 by omega]; simpa using hwd
  · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
    rcases hl' with rfl | hl'
    · refine ⟨Nat.lt_succ_self d, hwsD, da, hda, ?_, ?_⟩
      · simp
      · rw [show d + 1 - d = 1 by omega, List.drop_succ_cons, List.drop_zero]
        exact fun σ hσ => ⟨(hgD σ hσ).1, (hgD σ hσ).2⟩
    · obtain ⟨hlt, hws, Aa, hden0, hget, hwd⟩ := hD.2 l hl'
      refine ⟨Nat.lt_succ_of_lt hlt, hws, Aa, hden0, ?_, ?_⟩
      · rw [show d + 1 - 1 - l.1 = (d - 1 - l.1) + 1 by omega]; simpa using hget
      · rw [show d + 1 - l.1 = (d - l.1) + 1 by omega]; simpa using hwd

theorem CtxOkPrefix.drop {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d₀ d : Nat} {Δa : List AnnotTerm} {e : Expr md}
    (hle : d₀ ≤ d) (hws : Expr.WScoped d₀ e)
    (h : CtxOkPrefix m φ d Δa e) :
    CtxOkPrefix m φ d₀ (Δa.drop (d - d₀)) e := by
  refine ⟨by simp [h.1]; omega, fun l hl => ?_⟩
  obtain ⟨_, hwsL, Aa, hden0, hget, hwd⟩ := h.2 l hl
  have hlt0 : l.1 < d₀ := Expr.fvarLeaves_lt_of_wscoped hws l hl
  refine ⟨hlt0, hwsL, Aa, hden0, ?_, ?_⟩
  · rw [List.getElem?_drop, show (d - d₀) + (d₀ - 1 - l.1) = d - 1 - l.1 by omega]
    exact hget
  · rw [List.drop_drop, show (d - d₀) + (d₀ - l.1) = d - l.1 by omega]
    exact hwd

theorem CtxOkPrefix.weaken_cons {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {Δa : List AnnotTerm} {e : Expr md} (da : AnnotTerm)
    (h : CtxOkPrefix m φ d Δa e) :
    CtxOkPrefix m φ (d + 1) (da :: Δa) e := by
  refine ⟨by simp [h.1], fun l hl => ?_⟩
  obtain ⟨hlt, hwsL, Aa, hden0, hget, hwd⟩ := h.2 l hl
  refine ⟨Nat.lt_succ_of_lt hlt, hwsL, Aa, hden0, ?_, ?_⟩
  · rw [show d + 1 - 1 - l.1 = (d - 1 - l.1) + 1 by omega]; simpa using hget
  · rw [show d + 1 - l.1 = (d - l.1) + 1 by omega]; simpa using hwd

theorem CtxOkPrefix.weaken_append {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {Δa : List AnnotTerm} {e : Expr md} :
    ∀ (pre : List AnnotTerm), CtxOkPrefix m φ d Δa e →
      CtxOkPrefix m φ (d + pre.length) (pre ++ Δa) e
  | [], h => by simpa using h
  | a :: pre, h => by
      have ih := CtxOkPrefix.weaken_append pre h
      simpa [List.length_cons, Nat.add_assoc] using ih.weaken_cons a

end Ix.Kernel.Model.Uniform


