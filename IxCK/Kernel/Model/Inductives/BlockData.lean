module

public import IxCK.Kernel.Model.Inductives.SumKit
public import IxCK.Kernel.Verify.Inductives.SumInv
import IxCK.Kernel.Model.Annot.BitLevels
public section

/-!
# A block constructor's data

A constructor of a block member, read at an environment holding ALL
the block's formers.  The sum's data (`CtorDataI`, the readings of the constructor's telescope) together
with its opening at the canonical variables (parameters at `0 ..< nP`,
fields at `nP ..< nP + nF`): every field's opened domain reads to its
entry (`domRead`), and the opened residual is the member at the
parameter variables and the index arguments (`resShape`).  No field is
classified: what a field reading a member looks like is the stored
field shape facts' (`StoredFieldShapes`).
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal RecFieldKind IndCaps
  BinderMeta)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode} {env : (Env md)}

/-! ## The constructor's data -/

/-- The leading Π-entries of a Π-telescope's reading carry the reading's
bits: domain bit `0`, codomain bit a `pwBit` (so at most `1`). -/
theorem stripPisAV_denoteMeta_bits {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)}
    {φ : LevelParam → Nat} :
    ∀ (n : Nat) {d : Nat} {e : (Expr md)} {fvs : List (Expr md)} {o : (Expr md)} {ea : AnnotTerm}
      {pps : List (Nat × Nat × AnnotTerm)} {b : AnnotTerm},
      openPisAtFvars n e d = some (fvs, o) → denoteMeta acval env φ d e = some ea →
      stripPisAV n ea = some (pps, b) → ∀ p ∈ pps, p.1 = 0 ∧ p.2.1 ≤ 1
  | 0, _, _, _, _, _, _, _, _, _, hst => by
    simp only [stripPisAV, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, -⟩ := hst
    exact fun _ h => nomatch h
  | n + 1, d, e, fvs, o, ea, pps, b, hop, hr, hst => by
    match e, hop with
    | .forallE ty bd mb, hop =>
      obtain ⟨ta, ba, -, hba, rfl⟩ := denoteMeta_forallE_inv hr
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [stripPisAV] at hst
        cases hst' : stripPisAV n ba with
        | none => rw [hst'] at hst; exact nomatch hst
        | some q =>
          rw [hst'] at hst
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, -⟩ := hst
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · refine ⟨rfl, ?_⟩
            show pwBit φ mb.pw ≤ 1
            unfold pwBit; split <;> omega
          · exact stripPisAV_denoteMeta_bits n hop' hba hst' p hp
      · exact nomatch hop
    | .bvar _, hop => nomatch hop
    | .fvar _ _, hop => nomatch hop
    | .sort _, hop => nomatch hop
    | .const _ _, hop => nomatch hop
    | .app _ _, hop => nomatch hop
    | .lam _ _ _, hop => nomatch hop
    | .letE _ _ _ _, hop => nomatch hop
    | .proj _ _ _, hop => nomatch hop
    | .lit _, hop => nomatch hop

/-- **A block constructor's data** at a carrier storing ALL the
block's formers (see the module docstring). -/
structure BlockCtorDataI {env : (Env md)} (m : EnvModel V env) (T : Key md)
    (lps : List LevelParam) (cvC : (ConstantVal md)) (nP nF nIdx : Nat) (resSort : Level)
    (isProp large : Bool) (idxArgs : List (Expr md))
    (ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)) (Es : (LevelParam → Nat) → List AnnotTerm)
    (srcs : List (Option Nat)) (fvsP xFvs : List (Expr md)) (xrest : (Expr md)) : Prop
    extends CtorDataI m T lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs where
  opens : ∃ crest, openPisAtFvars nP cvC.type 0 = some (fvsP, crest) ∧
    openPisAtFvars nF crest nP = some (xFvs, xrest)
  xLen : xFvs.length = nF
  pLen : fvsP.length = nP
  xIdx : ∀ k x, xFvs[k]? = some x → ∃ ty, x = Expr.fvar (nP + k) ty
  pIdx : ∀ k x, fvsP[k]? = some x → ∃ ty, x = Expr.fvar k ty
  idxEq : idxArgs = xrest.getAppArgs.drop nP
  domRead : ∀ ψ i x, xFvs[i]? = some x →
    denoteMeta m.acval env ψ (nP + i) x.fvarTypeD = some ((ds ψ).getD (nP + i) default).2.2
  /-- the opened residual is the member at the parameter variables and the
  index arguments (the result the hole reading abstracts) -/
  resShape : xrest = Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)

end Ix.Kernel.Model

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal RecFieldKind IndCaps BinderMeta)

universe w'

variable {md : Ix.Kernel.Mode}
variable {V : Type w'} [SetTheory V] {μ : CheckMode} {env : (Env md)}

/-- The parameter variables read to the parameter spine at depth `D`. -/
theorem denoteMetaSpine_params {acval : Key md → (LevelParam → Nat) → AnnotTerm} {φ : LevelParam → Nat}
    (D : Nat) {fvsP : List (Expr md)} {nP : Nat} (hlen : fvsP.length = nP)
    (hidx : ∀ k x, fvsP[k]? = some x → ∃ ty, x = Expr.fvar k ty) :
    DenoteMetaSpine acval env φ D fvsP (paramBvarsAt nP D) := by
  have := denoteMetaSpine_fvars (acval := acval) (env := env) (φ := φ) D fvsP 0
    (fun k x hx => by
      obtain ⟨ty, h⟩ := hidx k x hx
      exact ⟨ty, by rw [h, Nat.zero_add]⟩)
  rw [hlen] at this
  have he : ((List.range nP).map fun k => AnnotTerm.bvar (D - 1 - (0 + k))) = paramBvarsAt nP D := by
    unfold paramBvarsAt
    apply List.map_congr_left
    intro k _
    rw [Nat.zero_add]
  rwa [he] at this

/-- The Π-tower's closedness, inverted: the domains under the earlier
ones, the body under all. -/
theorem bvarsBelow_mkPisAV_inv {k : Nat} :
    ∀ {ds : List (Nat × Nat × AnnotTerm)} {b : AnnotTerm}, Term.bvarsBelow k (mkPisAV ds b).erase →
      DomsBelow k ds ∧ Term.bvarsBelow (k + ds.length) b.erase
  | [], _, h => ⟨trivial, by simpa [mkPisAV] using h⟩
  | d :: ds, b, h => by
    simp only [mkPisAV, AnnotTerm.erase_pi] at h
    obtain ⟨hd, hb⟩ := h
    obtain ⟨h1, h2⟩ := bvarsBelow_mkPisAV_inv (k := k + 1) (ds := ds) hb
    exact ⟨⟨hd, h1⟩, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2⟩

omit [SetTheory V] in
/-- An opening's variables (their types) and residual resolve when the
opened term does. -/
theorem openPisAtFvars_constsResolve {env₀ : (Env md)} :
    ∀ (n : Nat) {e : (Expr md)} {d : Nat} {fvs : List (Expr md)} {o : (Expr md)},
      e.constsResolve env₀ = true → openPisAtFvars n e d = some (fvs, o) →
      (∀ x ∈ fvs, x.constsResolve env₀ = true) ∧ o.constsResolve env₀ = true
  | 0, e, d, fvs, o, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨(fun x hx => nomatch hx), he⟩
  | n + 1, e, d, fvs, o, he, hop => by
    match e, he, hop with
    | .forallE dom bd mb, he, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs₁ e₁ h₁ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        simp only [Expr.constsResolve, Bool.and_eq_true] at he
        obtain ⟨hfvs, ho⟩ := openPisAtFvars_constsResolve n
          (Expr.constsResolve_instantiate1 he.1 0 he.2) h₁
        refine ⟨fun x hx => ?_, ho⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa [Expr.constsResolve] using he.1
        · exact hfvs x hx
      · exact nomatch hop

omit [SetTheory V] in
/-- An argument of a resolving application resolves. -/
theorem Expr.constsResolve_of_mem_getAppArgs {env₀ : (Env md)} :
    ∀ (e a : (Expr md)), e.constsResolve env₀ = true → a ∈ e.getAppArgs →
      a.constsResolve env₀ = true
  | .app f a', a, h, ha => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    rcases ha with ha | rfl
    · exact Expr.constsResolve_of_mem_getAppArgs f a h.1 ha
    · exact h.2
  | .bvar _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .fvar _ _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .sort _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .const _ _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .lam _ _ _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .forallE _ _ _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .letE _ _ _ _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .proj _ _ _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])
  | .lit _, _, _, ha => absurd ha (by simp [Expr.getAppArgs])

/-- **The result's index arguments resolve where the stored type does**:
they are arguments of the opened residual. -/
theorem BlockCtorDataI.idxArgs_resolve {env : (Env md)} {m : EnvModel V env} {T : Key md}
    {lps : List LevelParam} {cvC : (ConstantVal md)} {nP nF nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {idxArgs : List (Expr md)}
    {ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)} {Es : (LevelParam → Nat) → List AnnotTerm}
    {srcs : List (Option Nat)} {fvsP xFvs : List (Expr md)} {xrest : (Expr md)}
    (h : BlockCtorDataI m T lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP xFvs
      xrest) {env₀ : (Env md)} (hres : cvC.type.constsResolve env₀ = true) :
    ∀ e ∈ idxArgs, e.constsResolve env₀ = true := by
  intro e he
  obtain ⟨crest, hopP, hopX⟩ := h.opens
  have hopAll : openPisAtFvars (nP + nF) cvC.type 0 = some (fvsP ++ xFvs, xrest) :=
    openPisAtFvars_add nP hopP (by rw [Nat.zero_add]; exact hopX)
  obtain ⟨-, hxr⟩ := openPisAtFvars_constsResolve (nP + nF) hres hopAll
  rw [h.idxEq] at he
  exact Expr.constsResolve_of_mem_getAppArgs xrest e hxr (List.mem_of_mem_drop he)

/-- The constructor's data, from its stage at the environment holding the
former (over a judgement package): `sumCtorDataJ` with the former's stored
sort `sT` only equal in value to the block's `resSort`. -/
theorem sumCtorDataJ_sortEq {J : Judgements md} {m : EnvModel V env} (hJ : JudgeSound J m)
    (hI : JudgeInv J) (hS : ∀ ψ, SortClaimJ J m ψ)
    {T : Key md} {lps : List LevelParam} {nP nF nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC cvTa cvCa cvS : ConstantVal md} {env₀ : Env md} {caps : IndCaps md}
    {sorts : List Level}
    (hCtor : SumCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts)
    (hfT : env.find? T = some (.indInfo cvS caps))
    (hlpsS : cvS.levelParams = lps)
    (hZ : (cvS = cvTa ∧ ∃ (sT : Level) (bs : List (Expr md × Ix.Kernel.BinderMeta)),
        (∀ ψ : LevelParam → Nat, sT.eval ψ = resSort.eval ψ) ∧
        cvTa.type.stripPis (nP + nIdx) = some (bs, .sort sT)) ∨
      ctorZeroOk T (Level.zeronessOf resSort) cvCa.type = true) :
    ∃ (idxArgs : List (Expr md)) (ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm))
      (Es : (LevelParam → Nat) → List AnnotTerm) (srcs : List (Option Nat)),
      (∀ e ∈ idxArgs, e.constsResolve env₀ = true) ∧
      (∃ (fvsP : List (Expr md)) (crest : Expr md) (xFvs : List (Expr md)) (xrest : Expr md),
        openPisAtFvars nP cvCa.type 0 = some (fvsP, crest) ∧
        openPisAtFvars nF crest nP = some (xFvs, xrest) ∧
        idxArgs = xrest.getAppArgs.drop nP) ∧
      CtorDataI m T lps cvCa nP nF nIdx resSort isProp large idxArgs ds Es srcs := by
  obtain ⟨_, hccv⟩ := hCtor.check
  obtain ⟨-, hresid, fvsP, crest, tfvs, trest, xFvs, idxArgs, hopC, -, -, hopX, hlenI,
    -, hres, hsorts⟩ := hCtor
  obtain ⟨type', ⟨-, -, -, -, hlbt, hitf, hann', htp', -, stype, u, hst, hens⟩, rfl⟩ := hccv
  obtain ⟨htf', hbt'⟩ := hJ.annot_syntax hann' hitf hlbt
  simp only at htf' hbt' htp' hst hens hopC hresid
  have hw : Expr.WScoped 0 type' := Expr.WScoped.of_not_hasFvar htf'
  have hL : Expr.LeavesBounded type' := Expr.LeavesBounded.of_not_hasFvar htf'
  have hnil : type'.fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'
  have hlenP : fvsP.length = nP := openPisAtFvars_length _ hopC
  have hopAll := openPisAtFvars_add nP hopC (by rw [Nat.zero_add]; exact hopX)
  have hidx := openPisAtFvars_index nP type' 0 hopC
  obtain ⟨hlenX, hidxX, -⟩ := opening_vars_at hopX
  -- the binders' bits: the result sort's zero-ness, read off the stored telescope's typing
  -- or carried by the constructor
  have hbits : ∀ φ, PiBitsOpen φ (Level.eval φ resSort = 0) (nP + nF) 0 type' := by
    rcases hZ with ⟨rfl, sT, bs, hsT, hstripT⟩ | hz
    · obtain ⟨tb, vb, hib, hensb, -, hbits⟩ := piBitsJ hI (nP + nF) hopAll hst hens
      rw [Nat.zero_add] at hib hensb
      have hstripI : ((ConstantInfo.indInfo cvS caps).toConstantVal.type.instantiateLevelParams
          (ConstantInfo.indInfo cvS caps).toConstantVal.levelParams (lps.map .param)).stripPis
          (fvsP ++ idxArgs).length = some (bs, .sort sT) := by
        rw [show (ConstantInfo.indInfo cvS caps).toConstantVal = cvS from rfl,
          hlpsS, Expr.instantiateLevelParams_self, List.length_append, hlenP, hlenI]
        exact hstripT
      obtain rfl := hI.infer_spine_sort hib hfT hstripI
      have hvb := hI.sort_sort hensb
      rw [hvb] at hbits
      intro φ
      rw [← hsT φ]
      exact hbits φ
    · exact (ctorZeroOk_open (nP + nF) hz hopAll).2
  -- the per-assignment reading
  have hper : ∀ ψ : LevelParam → Nat, ∃ (ds : List (Nat × Nat × AnnotTerm)) (Es : List AnnotTerm),
      denoteMeta m.acval env ψ 0 type'
        = some (mkPisAV ds (ctorBodyAVI m T nP nF ψ Es)) ∧
      ds.length = nP + nF ∧ Es.length = nIdx ∧
      DenoteMetaSpine m.acval env ψ (nP + nF) idxArgs Es ∧
      (∀ d ∈ ds, (resSort.eval ψ = 0 ↔ d.2.1 = 0)) ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds (ctorBodyAVI m T nP nF ψ Es))) ∧
      DomsBelow 0 ds ∧ (∀ E ∈ Es, Term.bvarsBelow (nP + nF) E.erase) := by
    intro ψ
    obtain ⟨Ta, hTa⟩ := hJ.accepted ψ hst hw hbt' hL
    obtain ⟨-, -, hokT, -, -⟩ := inferRowJ hJ hst hw hbt' hL (CtxOk.nil hnil) hTa
    have hokT' : ∀ ρ : Nat → V, WellDenotedV V ρ Ta := fun ρ =>
      hokT ρ (Sat_nil V ρ)
    obtain ⟨Γ, R, htele, hop'⟩ := opened_of hopAll htf' hbt' hTa hokT'
    -- the residual's spine, inverted
    obtain ⟨fa, vs, hfa, hsp, hR⟩ := denoteMeta_mkAppN_inv hop'.body
    have hfa' : fa = m.acval T ψ := by
      have hconst := denoteMeta_const (acval := m.acval) (env := env) (φ := ψ)
        (d := nP + nF) hfT
        (show (lps.map Level.param).length
          = (ConstantInfo.indInfo cvS caps).toConstantVal.levelParams.length by
          show (lps.map Level.param).length = cvS.levelParams.length
          rw [hlpsS, List.length_map])
      have hsubst : Level.substFn ψ (ConstantInfo.indInfo cvS caps).toConstantVal.levelParams
          (lps.map Level.param) = ψ := by
        show Level.substFn ψ cvS.levelParams (lps.map Level.param) = ψ
        rw [hlpsS]
        exact Level.substFn_param_self ψ _
      rw [hconst, hsubst] at hfa
      exact (Option.some.inj hfa).symm
    subst hfa'
    obtain ⟨vs₁, vs₂, rfl, hsp₁, hsp₂⟩ := DenoteMetaSpine.append_inv hsp
    have hvs₁ : vs₁ = paramBvars nP nF := by
      have := DenoteMetaSpine.unique hsp₁
        (denoteMetaSpine_indexed (acval := m.acval) (env := env) (φ := ψ) (d := nP + nF)
          fvsP 0 hidx)
      rw [this, hlenP]
      unfold paramBvars
      apply List.map_congr_left
      intro k _
      rw [Nat.zero_add]
    subst hvs₁
    have hR' : R = ctorBodyAVI m T nP nF ψ vs₂ := hR
    subst hR'
    obtain ⟨ds, hst', -⟩ := stripPisAV_of_piTeleAV htele
    obtain ⟨hTeq, hlen⟩ := stripPisAV_eq_mkPis hst'
    subst hTeq
    have hbelowAll := stripPisAV_below hst' (bvarsBelow_of_reading hw hbt' hTa)
    refine ⟨ds, vs₂, hTa, hlen, by rw [← hsp₂.length, hlenI], hsp₂, ?_, hokT', hbelowAll.1, ?_⟩
    · intro d hd
      exact (stripPisAV_bits (nP + nF) (hbits ψ) hTa hst' d hd).symm
    · intro E hE
      have hb := hbelowAll.2
      rw [Nat.zero_add] at hb
      unfold ctorBodyAVI at hb
      rw [AnnotTerm.erase_mkAppN] at hb
      exact (bvarsBelow_mkAppN_inv hb).2 _
        (List.mem_map.mpr ⟨E, List.mem_append_right _ hE, rfl⟩)
  -- the sources
  obtain ⟨hlenS, hfields⟩ := hsorts
  have hspec : ∀ ψ, _ := fun ψ => Classical.choose_spec (Classical.choose_spec (hper ψ))
  refine ⟨idxArgs, fun ψ => Classical.choose (hper ψ),
    fun ψ => Classical.choose (Classical.choose_spec (hper ψ)),
    srcsOf xFvs idxArgs sorts nF, hres, ⟨fvsP, crest, xFvs, _, hopC, hopX, ?_⟩, ?_⟩
  · rw [Expr.getAppArgs_mkAppN, show (Expr.const T (lps.map .param)).getAppArgs = [] from rfl,
      List.nil_append, List.drop_left' hlenP]
  refine ⟨hresid, fun ψ => (hspec ψ).1, fun ψ => (hspec ψ).2.1, fun ψ => (hspec ψ).2.2.1,
    hlenI, fun ψ => (hspec ψ).2.2.2.1,
    fun ψ => (hspec ψ).2.2.2.2.1, fun ψ => (hspec ψ).2.2.2.2.2.1,
    fun ψ => (hspec ψ).2.2.2.2.2.2.1, fun ψ => (hspec ψ).2.2.2.2.2.2.2, ?_,
    srcsOf_length _ _ _ _, ?_, ?_, ?_⟩
  · -- level dependence
    intro ψ₁ ψ₂ hφ
    have h2 := (hspec ψ₂).1
    have h1 : denoteMeta m.acval env ψ₂ 0 type'
        = some (mkPisAV (Classical.choose (hper ψ₁))
          (ctorBodyAVI m T nP nF ψ₁ (Classical.choose (Classical.choose_spec (hper ψ₁))))) := by
      rw [← denoteMeta_params_ext m hφ 0 type' htp']
      exact (hspec ψ₁).1
    obtain ⟨hds, hbody⟩ := mkPisAV_inj
      (by rw [(hspec ψ₁).2.1, (hspec ψ₂).2.1]) (Option.some.inj (h1.symm.trans h2))
    refine ⟨hds, ?_⟩
    obtain ⟨-, hargs⟩ := mkAppN_inj_args (f := m.acval T ψ₁) (g := m.acval T ψ₂) hbody
      (by rw [List.length_append, List.length_append, (hspec ψ₁).2.2.1, (hspec ψ₂).2.2.1])
    exact List.append_cancel_left hargs
  · -- the sources are index positions
    intro s hs l hsl
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
    have hjn : j < nF := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rwa [srcsOf_length] at this
    rw [srcsOf_getElem? _ _ _ _ _ hjn] at hj
    have hj' := Option.some.inj hj
    rw [hsl] at hj'
    split at hj'
    · exact nomatch hj'
    · have := firstIdx_some hj'
      rw [← hlenI]
      exact (List.getElem?_eq_some_iff.mp this).1
  · -- an index source reads to the field variable
    intro j l hjl ψ
    have hjn : j < nF := by
      have := (List.getElem?_eq_some_iff.mp hjl).1
      rwa [srcsOf_length] at this
    rw [srcsOf_getElem? _ _ _ _ _ hjn] at hjl
    have hjl' := Option.some.inj hjl
    split at hjl'
    · exact nomatch hjl'
    · have hidxl := firstIdx_some hjl'
      obtain ⟨fv, hfv⟩ : ∃ fv, xFvs[j]? = some fv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ty, rfl⟩ := hidxX j fv hfv
      rw [List.getD_eq_getElem?_getD, hfv, Option.getD_some] at hidxl
      obtain ⟨v, hv, hread⟩ := DenoteMetaSpine.getElem? ((hspec ψ).2.2.2.1) hidxl
      rw [denoteMeta_fvar, show nP + nF - 1 - (nP + j) = nF - 1 - j from by omega] at hread
      rw [hv, Option.some.inj hread]
  · -- the unsourced fields are propositional at a large-eliminating
    -- family instantiated at `Prop`
    intro hl ψ hw0 ρ hρ
    have hC : Opened m ψ (nP + nF) type' (fvsP ++ xFvs)
        (Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs))
        (((Classical.choose (hper ψ)).map (·.2.2)).reverse)
        (ctorBodyAVI m T nP nF ψ (Classical.choose (Classical.choose_spec (hper ψ)))) :=
      opened_of_peel hopAll htf' hbt' (hspec ψ).1 (hspec ψ).2.1 (hspec ψ).2.2.2.2.2.1
    have hlenDs : (Classical.choose (hper ψ)).length = nP + nF := (hspec ψ).2.1
    have hΓlen : ((((Classical.choose (hper ψ)).map (·.2.2)).reverse)).length = nP + nF := by
      rw [List.length_reverse, List.length_map, hlenDs]
    have hρ' : Sat V (((((Classical.choose (hper ψ)).map (·.2.2)).reverse)).drop
        (nP + nF - (nP + 0))) ρ := by
      rw [show nP + nF - (nP + 0) = nP + nF - nP from by omega,
        drop_fields_eq hlenDs nP (Nat.le_refl _), Nat.sub_self, List.drop_zero]
      exact hρ
    have hFsEq := fieldsFrom_eq_drop (ds := Classical.choose (hper ψ)) (nP := nP) (nF := nF) hlenDs
    rw [← hFsEq]
    have h := fieldsBoundSrc_of_frame (Γ := ((Classical.choose (hper ψ)).map (·.2.2)).reverse)
      (srcs := srcsOf xFvs idxArgs sorts nF) rfl hΓlen ?_ 0 (Nat.zero_le _) ρ hρ'
    · rw [List.drop_zero] at h; exact h
    intro j hj hsj ρ hρ
    obtain ⟨fv, ty, u, hfv, hu, hi, hens, hleq, hz⟩ := hfields j hj
    have hfvA : (fvsP ++ xFvs)[nP + j]? = some fv := by
      rw [List.getElem?_append_right (by omega), hlenP, Nat.add_sub_cancel_left]
      exact hfv
    obtain ⟨-, hws, hb, hL, hleaf⟩ := hC.var (nP + j) fv hfvA
    have hCtx := hC.ctx (i := nP + j) (by omega) hws hleaf
    have hread := hC.doms (nP + j) fv hfvA
    have hmem := (sortRowJ (hS ψ) hi hens hws hb hL hCtx hread ρ hρ).2
    -- the source is `none`: the sort evaluates to `0`
    have hu0 : u.eval ψ = 0 := by
      cases hp : isProp with
      | false =>
        have hle := hleq hp ψ
        omega
      | true =>
        rw [srcsOf_getElem? _ _ _ _ _ hj] at hsj
        have hsj' := Option.some.inj hsj
        have hsu : sorts.getD j .zero = u := by
          rw [List.getD_eq_getElem?_getD, hu, Option.getD_some]
        rw [hsu] at hsj'
        split at hsj'
        · next hequ => exact Level.isEquiv_sound (beq_iff_eq.mp hequ) ψ
        · rcases hz hp hl with h | h
          · exact h ψ
          · exfalso
            have hfvx : xFvs.getD j default = fv := by
              rw [List.getD_eq_getElem?_getD, hfv, Option.getD_some]
            rw [hfvx] at hsj'
            obtain ⟨i, hi'⟩ := firstIdx_of_mem (List.contains_iff_mem.mp h)
            rw [hi'] at hsj'
            exact nomatch hsj'
    rw [hu0] at hmem
    exact hmem

/-- **A block constructor's data**, from its stage at the environment
holding ALL the block's formers (over a judgement package). -/
theorem blockCtorDataJ {J : Judgements md} {m : EnvModel V env} (hJ : JudgeSound J m)
    (hI : JudgeInv J) (hS : ∀ ψ, SortClaimJ J m ψ)
    {T : Key md} {lps : List LevelParam} {nP nF nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC cvTa cvCa : ConstantVal md} {env₁ : Env md} {caps : IndCaps md}
    {bs : List (Expr md × BinderMeta)} {sorts : List Level} {sT : Level}
    (hCtor : SumCtorRunJ J env₁ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts)
    (hfT : env.find? T = some (.indInfo cvTa caps))
    (hlpsT : cvTa.levelParams = lps)
    (hsT : ∀ ψ : LevelParam → Nat, sT.eval ψ = resSort.eval ψ)
    (hstripT : cvTa.type.stripPis (nP + nIdx) = some (bs, .sort sT)) :
    ∃ (idxArgs : List (Expr md)) (ds : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm))
      (Es : (LevelParam → Nat) → List AnnotTerm) (srcs : List (Option Nat))
      (fvsP xFvs : List (Expr md)) (xrest : Expr md),
      BlockCtorDataI m T lps cvCa nP nF nIdx resSort isProp large
        idxArgs ds Es srcs fvsP xFvs xrest := by
  obtain ⟨idxArgs, ds, Es, srcs, -, ⟨fvsP, crest, xFvs, xrest, hopP, hopX, hidxEq⟩, hCD⟩ :=
    sumCtorDataJ_sortEq hJ hI hS hCtor hfT hlpsT (Or.inl ⟨rfl, sT, bs, hsT, hstripT⟩)
  obtain ⟨_, hccv⟩ := hCtor.check
  obtain ⟨type', ⟨-, -, -, -, hlbt, hitf, hann', -, -, -⟩, hty⟩ := hccv
  obtain ⟨htf', hbt'⟩ := hJ.annot_syntax hann' hitf hlbt
  have hcf : cvCa.type.hasFvar = false := by rw [hty]; exact htf'
  have hcb : cvCa.type.looseBVarsBounded 0 = true := by rw [hty]; exact hbt'
  obtain ⟨-, -, fvsP₂, crest₂, tfvs, trest, xFvs₂, idxArgs₂, hopC, -, -,
    hopX₂, -, -, -, -⟩ := hCtor
  obtain ⟨hlenP, hidxP, -⟩ := opening_vars_at hopP
  obtain ⟨hlenX, hidxX, -⟩ := opening_vars_at hopX
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hopP.symm.trans hopC))
  obtain ⟨rfl, hxr⟩ := Prod.mk.inj (Option.some.inj (hopX.symm.trans hopX₂))
  have hidxX' : ∀ k x, xFvs[k]? = some x → ∃ ty, x = Expr.fvar (nP + k) ty := hidxX
  have hidxP' : ∀ k x, fvsP[k]? = some x → ∃ ty, x = Expr.fvar k ty := fun k x hx => by
    obtain ⟨ty, h⟩ := hidxP k x hx
    exact ⟨ty, by rw [h, Nat.zero_add]⟩
  have hopAll : openPisAtFvars (nP + nF) cvCa.type 0 = some (fvsP ++ xFvs, xrest) :=
    openPisAtFvars_add nP hopP (by rw [Nat.zero_add]; exact hopX)
  -- every field's opened domain reads to its entry
  have hdomRead : ∀ ψ i x, xFvs[i]? = some x →
      denoteMeta m.acval env ψ (nP + i) x.fvarTypeD
        = some ((ds ψ).getD (nP + i) default).2.2 := by
    intro ψ i x hx
    have hO := opened_of_peel hopAll hcf hcb (hCD.read ψ) (hCD.len ψ) (hCD.okTy ψ)
    have hxA : (fvsP ++ xFvs)[nP + i]? = some x := by
      rw [List.getElem?_append_right (by omega), hlenP, Nat.add_sub_cancel_left]
      exact hx
    have hi : i < nF := by rw [← hlenX]; exact (List.getElem?_eq_some_iff.mp hx).1
    have hd := hO.doms (nP + i) x hxA
    have hget : (ds ψ)[nP + i]? = some ((ds ψ).getD (nP + i) default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hCD.len ψ]; omega)]
      rfl
    rw [getD_reverse_of_peel (hCD.len ψ) (by omega) hget] at hd
    exact hd
  refine ⟨idxArgs, ds, Es, srcs, fvsP, xFvs, xrest, ⟨hCD, ⟨crest, hopP, hopX⟩, hlenX, hlenP,
    hidxX', hidxP', hidxEq, hdomRead, ?_⟩⟩
  rw [hidxEq, hxr, Expr.getAppArgs_mkAppN]
  simp only [Expr.getAppArgs, List.nil_append]
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append]

end Ix.Kernel.Model
