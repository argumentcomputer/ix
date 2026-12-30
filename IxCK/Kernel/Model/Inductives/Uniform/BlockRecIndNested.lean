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

section NestedInductionSection
variable {V : Type w} [SetTheory V] {md : Mode}

/-! ### 5.2B.1: Telescope image sets, root `RichOn`, hole-free back-sub invariance, `posTeleD_spineFit_mono`, and tail-frame invariance -/

/-- Set-level image of a telescope `Ds` at frame `σ` under `g : List V → V`. -/
private noncomputable def teleImage (σ : Nat → V) : List AnnotTerm → (List V → V) → V
  | [], g => sing (g [])
  | D :: Ds, g =>
      sUnion (image (fun x => teleImage (cons x σ) Ds (fun xs => g (x :: xs))) (interp V σ D))

private theorem mem_teleImage :
    ∀ {σ : Nat → V} {Ds : List AnnotTerm} {g : List V → V} {u : V},
      u ∈ˢ teleImage σ Ds g ↔ ∃ xs : List V, SpineFit σ Ds xs ∧ u = g xs
  | _, [], _, _ => by
    simp only [teleImage, mem_sing]
    exact ⟨fun h => ⟨[], trivial, h⟩,
      fun ⟨xs, hsp, h⟩ => by cases xs with | nil => exact h | cons _ _ => exact hsp.elim⟩
  | σ, D :: Ds, g, u => by
    simp only [teleImage, mem_sUnion, mem_image]
    constructor
    · rintro ⟨S, ⟨x, hx, rfl⟩, hu⟩
      obtain ⟨xs, hsp, rfl⟩ := (mem_teleImage (σ := cons x σ)).mp hu
      exact ⟨x :: xs, ⟨hx, hsp⟩, rfl⟩
    · rintro ⟨xs, hsp, rfl⟩
      cases xs with
      | nil => exact hsp.elim
      | cons x xs =>
        exact ⟨_, ⟨x, hsp.1, rfl⟩, (mem_teleImage (σ := cons x σ)).mpr ⟨xs, hsp.2, rfl⟩⟩

/-- Finite union of a list of sets. -/
private noncomputable def unionList : List V → V
  | [] => empty
  | a :: as => binUnion a (unionList as)

private theorem mem_unionList :
    ∀ {ls : List V} {u : V}, u ∈ˢ unionList ls ↔ ∃ a ∈ ls, u ∈ˢ a
  | [], u => ⟨fun h => absurd h (not_mem_empty u), fun ⟨_, h, _⟩ => nomatch h⟩
  | a :: as, u => by
    simp only [unionList, mem_binUnion, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨a, Or.inl rfl, h⟩
      · obtain ⟨b, hb, hu⟩ := mem_unionList.mp h
        exact ⟨b, Or.inr hb, hu⟩
    · rintro ⟨b, rfl | hb, hu⟩
      · exact Or.inl hu
      · exact Or.inr (mem_unionList.mpr ⟨b, hb, hu⟩)

/-- Membership in an application of a positive-bit `mkPisAV` function forces the argument spine
to fit the domain telescope. -/
private theorem spineFit_of_mem_foldl_app_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {ret : AnnotTerm} {σ : Nat → V}
      {f : V} {vs : List V} {x : V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      vs.length = ab.length →
      f ∈ˢ interp V σ (mkPisAV ab ret) →
      x ∈ˢ vs.foldl app f →
      SpineFit σ (ab.map (·.2.2)) vs
  | [], _, _, _, [], _, _, _, _, _ => trivial
  | [], _, _, _, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _, _, _, [], _, _, hlen, _, _ => by simp at hlen
  | d :: ds, ret, σ, f, v :: vs, x, hpos, hlen, hf, hx => by
    have hd : d.2.1 ≠ 0 := hpos d (.head _)
    have hfPi : f ∈ˢ piSet (interp V σ d.2.2) (fun a => interp V (cons a σ) (mkPisAV ds ret)) := by
      simpa only [mkPisAV, interp_pi, piR_pos hd] using hf
    by_cases hv : v ∈ˢ interp V σ d.2.2
    · exact ⟨hv, spineFit_of_mem_foldl_app_mkPisAV (fun q hq => hpos q (.tail _ hq))
        (by simpa using hlen) (app_mem_of_mem_piSet hfPi hv) (by simpa only [List.foldl_cons] using hx)⟩
    · exfalso
      have happEmpty : app f v = (empty : V) := by
        rw [← eq_graph_app_of_mem_piSet hfPi]
        exact app_graph_of_not_mem hv
      simp only [List.foldl_cons, happEmpty, foldl_app_empty] at hx
      exact not_mem_empty x hx

/-- Membership in an application of `rb.D₀.holeVal φ (consList pVals ρ) X m` at a spine of length
`spec.posCtx.holeAr m` forces `SpineFit` on `rb.D₀.ids m φ`, pinning `mem.nIdx = (rb.D₀.ids m φ).length`
and `rb.D₀.w φ = spec.resSort.eval φ`. -/
private theorem root_hole_mem_inhab {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    {X : Nat → V} (hX : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) X)
    {m : Nat} {vs : List V} {y : V}
    (hm : m < spec.members.length) (hvsLen : vs.length = spec.posCtx.holeAr m)
    (hy : y ∈ˢ vs.foldl app (rb.D₀.holeVal φ (consList pVals ρ) X m)) :
    SpineFit (consList pVals ρ) (rb.D₀.ids m φ) vs ∧
    vs.length = (rb.D₀.ids m φ).length ∧
    rb.D₀.w φ = spec.resSort.eval φ ∧
    y ∈ˢ app (X m) (tupW (rb.D₀.u m φ) vs) := by
  let σB := consList pVals ρ
  have hDfit : SpineFit ρ (rb.D₀.params φ) pVals := (rb.hParamFit ρ pVals).mp hpFit
  obtain ⟨mem, synTy, abSyn, hmem, hsyn, _, _, habSynLen, habSynPos, hsynDen, _, _, _, hsynDrop⟩ :=
    rb.synOk m hm
  have hArEq : spec.posCtx.holeAr m = mem.nIdx := by
    simp only [UniformBlockSpec.posCtx, PosCtx.holeAr, PosCtx.k,
      UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs, List.length_map, hm, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_map, hmem, Option.map_some, Option.getD_some]
  have hhvMemPi : rb.D₀.holeVal φ σB X m ∈ˢ
      piTeleR 1 (teleOfFields σB (rb.D₀.ids m φ)) (fun _ => (univ (rb.D₀.w φ) : V)) := by
    have hmN : m < rb.D₀.N := by rw [rb.hN, rb.hK]; exact hm
    have h1 : ∀ (Fs : List AnnotTerm) (σ : Nat → V) (g : List V → V),
        (∀ as, SpineFit σ Fs as → g as ∈ˢ (univ (rb.D₀.w φ) : V)) →
        holeFam σ Fs g ∈ˢ piTeleR 1 (teleOfFields σ Fs) (fun _ => (univ (rb.D₀.w φ) : V)) := by
      intro Fs
      induction Fs with
      | nil =>
        intro σ g hg
        simpa [holeFam, teleOfFields, piTeleR] using hg [] trivial
      | cons F Fs ih =>
        intro σ g hg
        simp only [holeFam, teleOfFields, piTeleR, piR_pos (by decide : (1 : Nat) ≠ 0),
          lamR_pos (by decide : (1 : Nat) ≠ 0)]
        exact graph_mem_piSet fun a ha =>
          ih (cons a σ) (fun as => g (a :: as)) (fun as has => hg (a :: as) ⟨ha, has⟩)
    exact h1 (rb.D₀.ids m φ) σB (fun as => app (X m) (tupW (rb.D₀.u m φ) as))
      (fun as has => famSpace_app (hX m hmN) (tupW_mem has))
  have hhvMemSyn : rb.D₀.holeVal φ σB X m ∈ˢ
      interp V σB (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
    rw [rb.synDropPi m hm hsyn hsynDen ρ pVals hDfit]; exact hhvMemPi
  have hvsFitDrop : SpineFit σB ((abSyn.drop spec.nP).map (·.2.2)) vs :=
    spineFit_of_mem_foldl_app_mkPisAV (fun d hd => habSynPos d (List.mem_of_mem_drop hd))
      (by rw [List.length_drop, habSynLen, hvsLen, hArEq]; omega) hhvMemSyn hy
  have hvsFitD : SpineFit σB (rb.D₀.ids m φ) vs := ((hsynDrop ρ pVals hDfit).1 vs).mp hvsFitDrop
  obtain ⟨hnIdx, hwEq⟩ := (hsynDrop ρ pVals hDfit).2 vs hvsFitD
  have hlenD : vs.length = (rb.D₀.ids m φ).length := by rw [hvsLen, hArEq, hnIdx]
  exact ⟨hvsFitD, hlenD, hwEq, ((mem_foldl_app_holeFam_iff hlenD).mp hy).2⟩

/-- Unconditional `RichOn` for the root hole relation `holeRel rb.D₀ φ (consList pVals ρ)`
at `spec.resSort.eval φ ≠ 0`, handling even uninhabited alias root formers. -/
private theorem holeRel_richOn_root {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    (hw₀ : spec.resSort.eval φ ≠ 0) :
    RichOn (spec.posCtx.holeQ spec.posCtx.hi) (holeRel rb.D₀ φ (consList pVals ρ)) := by
  let σB := consList pVals ρ
  rintro σ σ₀ ⟨X, _, hX, _, rfl, rfl⟩ i vs hQ hpt
  obtain ⟨m, hm, hiEq, harEq⟩ := hQ
  have hmk : m < spec.members.length := by
    simpa [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames] using hm
  have hposM : i = rb.D₀.k - 1 - m := by
    rw [hiEq]
    simp only [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, List.length_map, List.length_nil, Nat.add_zero]
    have := rb.hK; omega
  have hptM : (pt : V) ∈ˢ vs.foldl app (rb.D₀.holeVal φ σB X m) := by
    rw [hposM] at hpt
    unfold LfpDatum.frame at hpt
    rwa [consList_range_map_get _ σB rb.D₀.k m (rb.hK.symm ▸ hmk)] at hpt
  obtain ⟨hvsFit, hvsLenD, hwEq, _⟩ := root_hole_mem_inhab u h φ rb hpFit hX hmk harEq hptM
  have hwD : rb.D₀.w φ ≠ 0 := hwEq.symm ▸ hw₀
  obtain ⟨z₀, hz₀, hne⟩ := exists_mem_univ_ne_pt (V := V) hwD
  have hU := univ_isTGUniverse (V := V) hwD
  have he : (empty : V) ∈ˢ (univ (rb.D₀.w φ) : V) := empty_mem_univ (rb.D₀.w φ)
  have hsing : sing z₀ ∈ˢ (univ (rb.D₀.w φ) : V) := hU.sing_mem he hz₀
  let X'' : Nat → V := fun c => graph (fun t => binUnion (app (X c) t) (sing z₀)) (rb.D₀.idx φ σB c)
  have hX'' : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ σB) X'' := fun c hc =>
    graph_mem_famSpace fun t ht => hU.binUnion_mem he (famSpace_app (hX c hc) ht) hsing
  refine ⟨rb.D₀.frame φ σB X'', ⟨X, X'', hX, hX'', rfl, rfl⟩, ?_, z₀, ?_, hne⟩
  · rintro ⟨j, us, y⟩ hQj hy
    obtain ⟨m', hm', rfl, har'⟩ := hQj
    have hm'k : m' < spec.members.length := by
      simpa [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames] using hm'
    have hpos' : spec.posCtx.hi - 1 - (spec.posCtx.nP + m') = rb.D₀.k - 1 - m' := by
      simp only [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
        UniformBlockSpec.memberNames, List.length_map, List.length_nil, Nat.add_zero]
      have := rb.hK; omega
    unfold Holds at hy ⊢
    dsimp only at hy ⊢
    rw [hpos'] at hy ⊢
    unfold LfpDatum.frame at hy ⊢
    rw [consList_range_map_get _ σB rb.D₀.k m' (rb.hK.symm ▸ hm'k)] at hy ⊢
    obtain ⟨husFit, husLenD, _, hmem⟩ := root_hole_mem_inhab u h φ rb hpFit hX hm'k har' hy
    unfold LfpDatum.holeVal
    refine (mem_foldl_app_holeFam_iff husLenD).mpr ⟨husFit, ?_⟩
    dsimp only [X'']
    have ht' : tupW (rb.D₀.u m' φ) us ∈ˢ rb.D₀.idx φ σB m' := tupW_mem husFit
    rw [app_graph ht']
    exact mem_binUnion.mpr (Or.inl hmem)
  · rw [hposM]
    unfold LfpDatum.frame
    rw [consList_range_map_get _ σB rb.D₀.k m (rb.hK.symm ▸ hmk)]
    unfold LfpDatum.holeVal
    refine (mem_foldl_app_holeFam_iff hvsLenD).mpr ⟨hvsFit, ?_⟩
    dsimp only [X'']
    have ht' : tupW (rb.D₀.u m φ) vs ∈ˢ rb.D₀.idx φ σB m := tupW_mem hvsFit
    rw [app_graph ht']
    exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))

/-- General back-substitution interpretation agreement via `denoteMeta_uReplaceFVars_agree`:
maps `< nP` to identity, `[nP, hi)` to `targets` (evaluating at `σ_nP` to `σ_hi`'s holes),
and `[hi, hi + mF)` to `.fvar (nP + r) _` (matching `pre` at both frames). -/
private theorem denoteMeta_uReplaceFVars_back_interp {env : Env md} (m : EnvModel V env)
    (φ : LevelParam → Nat) {nP hi mF : Nat} (hle : nP ≤ hi)
    {targets : List (Expr md)} {f : Nat → Option (Expr md)}
    {e : Expr md} {eA eB : AnnotTerm} {σ_hi σ_nP : Nat → V} {pre : List V}
    (hpreLen : pre.length = mF)
    (hLowEq : ∀ j, j < nP → σ_hi (hi - 1 - j) = σ_nP (nP - 1 - j))
    (hfLow : ∀ idx, idx < nP → f idx = none)
    (hfMid : ∀ r, r < hi - nP → f (nP + r) = targets[r]?)
    (hfHigh : ∀ r, r < mF → ∃ dom, f (hi + r) = some (.fvar (nP + r) dom) ∧
      Expr.WScoped (nP + r) dom)
    (hTargets : ∀ r, r < hi - nP → ∃ targ targA,
      targets[r]? = some targ ∧ Expr.WScoped nP targ ∧ targ.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ nP targ = some targA ∧
      interp V σ_nP targA = σ_hi (hi - 1 - (nP + r)))
    (hws : Expr.WScoped (hi + mF) e)
    (hdenA : denoteMeta m.acval env φ (hi + mF) e = some eA)
    (hdenB : denoteMeta m.acval env φ (nP + mF) (uReplaceFVars f e) = some eB) :
    interp V (consList pre σ_hi) eA = interp V (consList pre σ_nP) eB := by
  let fTot : Nat → Option (Expr md) := fun idx =>
    if idx < nP then some (.fvar idx (.sort .zero))
    else if idx < hi + mF then f idx
    else none
  let ra : Nat → AnnotTerm := fun idx =>
    if h1 : idx < nP then .bvar (nP + mF - 1 - idx)
    else if h2 : idx < hi then
      ((hTargets (idx - nP) (by omega)).choose_spec.choose).liftN mF 0
    else .bvar (nP + mF - 1 - (nP + (idx - hi)))
  have hfEq : ExprEqPW (uReplaceFVars fTot e) (uReplaceFVars f e) := by
    refine uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hws) fun idx hidx => ?_
    by_cases h1 : idx < nP
    · simp only [fTot, h1, ↓reduceIte, hfLow idx h1, Option.getD_some, Option.getD_none]
      exact ExprEqPW.refl _
    · simp only [fTot, h1, hidx, ↓reduceIte]
      exact ExprEqPW.refl _
  have hdenBTot : denoteMeta m.acval env φ (nP + mF) (uReplaceFVars fTot (e.instantiateLevelParams [] [])) = some eB := by
    rw [Ix.Kernel.exprInstLevelParams_nil]
    exact (denoteMeta_of_exprEqPW hfEq).trans hdenB
  have hfSpec : ∀ idx, idx < hi + mF → ∃ r, fTot idx = some r ∧
      Expr.WScoped (nP + mF) r ∧ r.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ (nP + mF) r = some (ra idx) := by
    intro idx hidx
    by_cases h1 : idx < nP
    · refine ⟨.fvar idx (.sort .zero), by simp [fTot, h1],
        by simp only [Expr.WScoped]; exact ⟨by omega, trivial⟩, rfl,
        by rw [denoteMeta_fvar]; simp [ra, h1]⟩
    · by_cases h2 : idx < hi
      · have hSpec := (hTargets (idx - nP) (by omega)).choose_spec.choose_spec
        let targ := (hTargets (idx - nP) (by omega)).choose
        let targA := (hTargets (idx - nP) (by omega)).choose_spec.choose
        have hfAt : f idx = some targ := by
          have := hfMid (idx - nP) (by omega)
          rw [show nP + (idx - nP) = idx by omega] at this
          exact this.trans hSpec.1
        have hdenL : denoteMeta m.acval env φ (nP + mF) targ = some (targA.liftN mF 0) := by
          have h1' := denoteMeta_weaken_add_acval (env := env) (φ := φ) m.acval_closed mF hSpec.2.1
          rw [hSpec.2.2.2.1, Option.map_some] at h1'; exact h1'
        refine ⟨targ, by simp [fTot, h1, hidx, hfAt], hSpec.2.1.mono (by omega), hSpec.2.2.1, ?_⟩
        simp only [ra, h1, h2, ↓reduceDIte]
        exact hdenL
      · obtain ⟨dom, hfHi, hdomWs⟩ := hfHigh (idx - hi) (by omega)
        rw [show hi + (idx - hi) = idx by omega] at hfHi
        refine ⟨.fvar (nP + (idx - hi)) dom, by simp [fTot, h1, hidx, hfHi],
          by simp only [Expr.WScoped]; exact ⟨by omega, hdomWs⟩, rfl,
          by rw [denoteMeta_fvar]; simp [ra, h1, h2]⟩
  have hfall : ∀ idx r, fTot idx = some r → Expr.WScoped (nP + mF) r ∧ r.looseBVarsBounded 0 = true := by
    intro idx r hfr
    by_cases h1 : idx < hi + mF
    · obtain ⟨r', hfr', hws', hlb', _⟩ := hfSpec idx h1
      obtain rfl := Option.some.inj (hfr.symm.trans hfr')
      exact ⟨hws', hlb'⟩
    · simp only [fTot, show ¬ idx < nP by omega, h1, ↓reduceIte] at hfr
      exact nomatch hfr
  have hdenA' : denoteMeta m.acval env (Level.substFn φ [] []) (hi + mF) e = some eA := by
    simpa [Level.substFn] using hdenA
  refine denoteMeta_uReplaceFVars_agree m e (hi + mF) (nP + mF) fTot ra eA eB
    (fvarLeaves_lt_of_wscoped hws) hfSpec hfall hdenA' hdenBTot
    (consList pre σ_hi) (consList pre σ_nP) fun idx hidx => ?_
  by_cases h1 : idx < nP
  · simp only [ra, h1, ↓reduceDIte, interp_bvar]
    rw [consList_get_ge pre σ_hi _ (by omega), consList_get_ge pre σ_nP _ (by omega), hpreLen]
    have hsub1 : hi + mF - 1 - idx - mF = hi - 1 - idx := by omega
    have hsub2 : nP + mF - 1 - idx - mF = nP - 1 - idx := by omega
    rw [hsub1, hsub2]
    exact hLowEq idx h1
  · by_cases h2 : idx < hi
    · simp only [ra, h1, h2, ↓reduceDIte]
      rw [consList_get_ge pre σ_hi _ (by omega), hpreLen]
      rw [show mF = pre.length from hpreLen.symm, interp_liftN_consList]
      have hsub1 : hi + pre.length - 1 - idx - pre.length = hi - 1 - (nP + (idx - nP)) := by omega
      rw [hsub1]
      exact ((hTargets (idx - nP) (by omega)).choose_spec.choose_spec.2.2.2.2).symm
    · simp only [ra, h1, h2, ↓reduceDIte, interp_bvar]
      have hbvEq : nP + mF - 1 - (nP + (idx - hi)) = hi + mF - 1 - idx := by omega
      rw [hbvEq]
      exact consList_get_lt pre σ_hi σ_nP _ (by omega)

/-- **Telescope `SpineFit` monotonicity along `HoldsLe`** using public `posFieldD_accJ` +
`AccOn.transfer` + `RichOn.underBoth`, plus hole-freeness (`NoBVar`) of every result index. -/
private theorem posTeleD_spineFit_mono {env : Env md} {J : JudgementsW md} {m : EnvModel V env}
    {φ : LevelParam → Nat} (hJ : JudgeSoundW J m) {w : Nat}
    {ctx : PosCtx md} (hcov : ContCoverAt m ctx φ w) :
    ∀ {nF l mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
      {Δa : List AnnotTerm} {cura : AnnotTerm} {R : FrameRel V} {nfAs resAs : List AnnotTerm},
      PosTeleD J env ctx ctx.hi nF l cur ords nfs mm resArgs →
      Rules.Frame (ctx.hi + l) cur →
      CtxOk m φ (ctx.hi + l) Δa cur →
      (ctx.sort.isSome = true → CtxOkPrefix m φ (ctx.hi + l) Δa cur) →
      denoteMeta m.acval env φ (ctx.hi + l) cur = some cura →
      Rules.Graded V Δa cura →
      R.AgreesOff (ctx.isHolePos (ctx.hi + l)) →
      R.Symm →
      (∀ τ₁ τ₂, R τ₁ τ₂ → Sat V Δa τ₁ ∧ Sat V Δa τ₂) →
      (w ≠ 0 → RichOn (ctx.holeQ (ctx.hi + l)) R) →
      nfAs.length = nF →
      TeleSmallOn V w R nfAs →
      (∀ i, i < nF → ∃ nf nfa,
        nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
        denoteMeta m.acval env φ (ctx.hi + l + i) nf = some nfa ∧
        Rules.Frame (ctx.hi + l + i) nf) →
      DenoteMetaSpine m.acval env φ (ctx.hi + l + nF) resArgs resAs →
      (∀ a ∈ resArgs, Expr.WScoped (ctx.hi + l + nF) a) →
      (∀ τ₁ τ₂, R τ₁ τ₂ → HoldsLe (ctx.holeQ (ctx.hi + l)) τ₁ τ₂ →
        ∀ fs : List V, SpineFit τ₁ nfAs fs → SpineFit τ₂ nfAs fs) ∧
      (∀ e ∈ resAs, NoBVar (ctx.isHolePos (ctx.hi + l + nF)) e)
  | 0, l, mm, cur, ords, nfs, resArgs, Δa, cura, R, nfAs, resAs,
      ht, _, _, _, _, _, _, _, _, _, hlenN, _, _, hresSp, hresWs => by
    match ht with
    | .nil _ _ hargs =>
      have hnfNil : nfAs = [] := List.eq_nil_of_length_eq_zero hlenN
      subst hnfNil
      refine ⟨fun _ _ _ _ fs hfs => by cases fs with | nil => trivial | cons _ _ => exact hfs.elim, ?_⟩
      have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
          DenoteMetaSpine m.acval env φ (ctx.hi + l + 0) xs ys →
          (∀ a ∈ xs, Expr.WScoped (ctx.hi + l + 0) a) →
          (∀ a ∈ xs, exprNoFvarIn ctx.nP ctx.hi a = true) →
          ∀ e ∈ ys, NoBVar (ctx.isHolePos (ctx.hi + l + 0)) e := by
        intro xs ys hsp
        induction hsp with
        | nil => intro _ _ _ h; exact nomatch h
        | cons hx _ ih =>
          intro hws hno e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega) hx
              (hws _ (.head _)) (hno _ (.head _))
          · exact ih (fun a ha => hws a (.tail _ ha)) (fun a ha => hno a (.tail _ ha)) e he'
      exact go hresSp hresWs (fun a ha => (hargs a ha).2)
  | nF' + 1, l, mm, cur, ords, nfs, resArgs, Δa, cura, R, nfAs, resAs,
      ht, hfr, hC, hCP, hcur, hg, hAg, hSymm, hdom, hrich, hlenN, hsmall, hstep, hresSp, hresWs => by
    match ht with
    | .cons (dom := dom) (body := body) (mb := mb) (domNf := domNf) (restNfs := restNfs)
        hfd _ _ hrest =>
      cases nfAs with
      | nil => simp at hlenN
      | cons dnfa nfAsRest =>
        obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hcur
        have hCDom : CtxOk m φ (ctx.hi + l) Δa dom :=
          hC.of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
        have hCBody : CtxOk m φ (ctx.hi + l) Δa body :=
          hC.of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
        have hwsP : Expr.WScoped (ctx.hi + l) dom ∧ Expr.WScoped (ctx.hi + l) body := by
          simpa only [Expr.WScoped] using hfr.1
        have hfrDom : Rules.Frame (ctx.hi + l) dom :=
          ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfr.2.1).1,
           fun lk hlk => hfr.2.2 lk (by simp [Expr.fvarLeaves, hlk])⟩
        have hgDom : Rules.Graded V Δa da := fun τ hτ =>
          ⟨(WellDenoted_pi V τ _ _ da ba ▸ (hg τ hτ).1).1,
           (AnnotValid_pi V τ _ _ da ba ▸ (hg τ hτ).2).1⟩
        have hgBody : Rules.Graded V (da :: Δa) ba := fun τ hτ => by
          have h0 : τ 0 ∈ˢ interp V (fun j => τ (j + 1)) da := by
            have := hτ 0 da rfl; simpa using this
          have htl : Sat V Δa (fun j => τ (j + 1)) := Sat_tail hτ
          have hcons : cons (τ 0) (fun j => τ (j + 1)) = τ := by funext i; cases i <;> rfl
          have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hg _ htl).1).2 (τ 0) h0
          have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hg _ htl).2).2.1 (τ 0) h0
          rw [hcons] at h1 h2
          exact ⟨h1, h2⟩
        have hfrOpen : Rules.Frame (ctx.hi + (l + 1)) (body.instantiate1 (.fvar (ctx.hi + l) dom)) := by
          rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
          refine ⟨hwsP.1.instantiate1 0 hwsP.2,
            Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfr.2.1).2, ?_⟩
          intro lk hlk
          rcases Expr.fvarLeaves_instantiate1 body 0 hlk with hlk' | hlk'
          · exact hfr.2.2 lk (by simp [Expr.fvarLeaves, hlk'])
          · simp only [Expr.fvarLeaves, List.mem_cons] at hlk'
            rcases hlk' with rfl | hlk'
            · exact hfrDom.2.1
            · exact hfr.2.2 lk (by simp [Expr.fvarLeaves, hlk'])
        have hCOpen : CtxOk m φ (ctx.hi + (l + 1)) (da :: Δa)
            (body.instantiate1 (.fvar (ctx.hi + l) dom)) := by
          rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
          exact CtxOk.open hCBody hCDom hda hgDom
        have hCPDom : ctx.sort.isSome = true → CtxOkPrefix m φ (ctx.hi + l) Δa dom := fun hs =>
          (hCP hs).of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk]
        have hCPOpen : ctx.sort.isSome = true →
            CtxOkPrefix m φ (ctx.hi + (l + 1)) (da :: Δa) (body.instantiate1 (.fvar (ctx.hi + l) dom)) :=
          fun hs => by
            rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
            exact CtxOkPrefix.open
              ((hCP hs).of_subset fun lk hlk => by simp [Expr.fvarLeaves, hlk])
              (hCPDom hs) hwsP.1 hda hgDom
        have hba' : denoteMeta m.acval env φ (ctx.hi + (l + 1))
            (body.instantiate1 (.fvar (ctx.hi + l) dom)) = some ba := by
          rwa [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega]
        obtain ⟨dnfa', A₀, hdnfa', heqDom, hacc₀, _, _, _, _⟩ :=
          posFieldD_accJ (M := fun _ => True) hJ hfd (by omega) hfrDom hCDom hda hgDom
            hAg hSymm hdom hrich (fun _ h => absurd trivial h) hcov hCPDom
        obtain ⟨nf0, nfa0, hst0, hst1, hden0, _⟩ := hstep 0 (by omega)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hst0 hst1
        subst hst0; subst hst1
        have hden0' : denoteMeta m.acval env φ (ctx.hi + l) domNf = some dnfa := by simpa using hden0
        obtain rfl : dnfa = dnfa' := Option.some.inj (hden0'.symm.trans hdnfa')
        have hAg' : (R.underBoth dnfa).AgreesOff (ctx.isHolePos (ctx.hi + (l + 1))) := by
          rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega, ← PosCtx.shiftP_isHolePos (by omega)]
          exact hAg.underBoth dnfa
        have hdom' : ∀ σ σ', R.underBoth dnfa σ σ' → Sat V (da :: Δa) σ ∧ Sat V (da :: Δa) σ' := by
          rintro _ _ ⟨x, τ₁, τ₂, rfl, rfl, hR, hx, hx'⟩
          have h1 : Sat V (dnfa :: Δa) (cons x τ₁) := Sat_cons V (hdom τ₁ τ₂ hR).1 hx
          have h2 : Sat V (dnfa :: Δa) (cons x τ₂) := Sat_cons V (hdom τ₁ τ₂ hR).2 hx'
          exact ⟨sat_cons_congr (fun σ hσ => (heqDom σ hσ).symm) h1,
                 sat_cons_congr (fun σ hσ => (heqDom σ hσ).symm) h2⟩
        have hrich' : w ≠ 0 → RichOn (ctx.holeQ (ctx.hi + (l + 1))) (R.underBoth dnfa) := by
          intro hw0
          rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega, ← PosCtx.shiftQ_holeQ (by omega)]
          refine (hrich hw0).underBoth fun τ₁ τ₀ τ₂ hR₀ hR₂ hle x hx _ => ?_
          have hxw : SmallAt w x := fun _ => (univ_isTGUniverse hw0).transitive (hsmall.1 τ₁ τ₀ hR₀ hw0) hx
          exact hacc₀.transfer hR₀ hR₂ hle hxw hx
        have hstepRest : ∀ i, i < nF' → ∃ nf nfa,
            restNfs[i]? = some nf ∧ nfAsRest[i]? = some nfa ∧
            denoteMeta m.acval env φ (ctx.hi + (l + 1) + i) nf = some nfa ∧
            Rules.Frame (ctx.hi + (l + 1) + i) nf := by
          intro i hi
          obtain ⟨nf, nfa, h1, h2, h3, h4⟩ := hstep (i + 1) (by omega)
          refine ⟨nf, nfa, by simpa using h1, by simpa using h2, ?_, ?_⟩
          · rwa [show ctx.hi + (l + 1) + i = ctx.hi + l + (i + 1) by omega]
          · rwa [show ctx.hi + (l + 1) + i = ctx.hi + l + (i + 1) by omega]
        obtain ⟨ihMono, ihNb⟩ := posTeleD_spineFit_mono hJ hcov hrest hfrOpen hCOpen hCPOpen hba'
          hgBody hAg' (hSymm.underBoth dnfa) hdom' hrich' (by simpa using hlenN) hsmall.2 hstepRest
          (by rwa [show ctx.hi + (l + 1) + nF' = ctx.hi + l + (nF' + 1) by omega])
          (by rwa [show ctx.hi + (l + 1) + nF' = ctx.hi + l + (nF' + 1) by omega])
        refine ⟨fun τ₁ τ₂ hR hle fs hfs => ?_, ?_⟩
        · cases fs with
          | nil => exact hfs.elim
          | cons x xs =>
            obtain ⟨hx, hxs⟩ := hfs
            have hxw : SmallAt w x := fun hw0 =>
              (univ_isTGUniverse hw0).transitive (hsmall.1 τ₁ τ₂ hR hw0) hx
            have hx₂ : x ∈ˢ interp V τ₂ dnfa := hacc₀.transfer hR hR hle hxw hx
            have hle' : HoldsLe (ctx.holeQ (ctx.hi + (l + 1))) (cons x τ₁) (cons x τ₂) := by
              rw [show ctx.hi + (l + 1) = ctx.hi + l + 1 by omega, ← PosCtx.shiftQ_holeQ (by omega)]
              rintro ⟨j, vs, y⟩ hQj hy
              cases j with
              | zero => exact hQj.elim
              | succ j => exact hle (j, vs, y) hQj hy
            exact ⟨hx₂, ihMono (cons x τ₁) (cons x τ₂) ⟨x, τ₁, τ₂, rfl, rfl, hR, hx, hx₂⟩ hle' xs hxs⟩
        · rwa [show ctx.hi + l + (nF' + 1) = ctx.hi + (l + 1) + nF' by omega]

/-- `holeFam` equality from equality of positive-bit `mkPisAV … (.sort w)` sets. -/
private theorem holeFam_eq_of_mkPisAV_sort_eq :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {w : Nat} {ρ₁ ρ₂ : Nat → V} {g : List V → V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      interp V ρ₁ (mkPisAV ab (.sort w)) = interp V ρ₂ (mkPisAV ab (.sort w)) →
      holeFam ρ₁ (ab.map (·.2.2)) g = holeFam ρ₂ (ab.map (·.2.2)) g
  | [], _, _, _, _, _, _ => rfl
  | (_, v, A) :: rest, w, ρ₁, ρ₂, g, hpos, heq => by
    have hv : v ≠ 0 := hpos _ (.head _)
    simp only [mkPisAV, interp_pi, piR_pos hv] at heq
    have hne : ∃ f, f ∈ˢ piSet (interp V ρ₁ A) (fun x => interp V (cons x ρ₁) (mkPisAV rest (.sort w))) := by
      simpa [mkPisAV, interp_pi, piR_pos hv] using
        mkPisAV_sort_inhabited ((0, v, A) :: rest) w ρ₁ (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hv
          · exact hpos d (.tail _ hd'))
    obtain ⟨hA, hB⟩ := piSet_eq_inv heq hne
    simp only [List.map_cons, holeFam, hA]
    exact lamR_congr fun x hx =>
      holeFam_eq_of_mkPisAV_sort_eq (fun d hd => hpos d (.tail _ hd)) (hB x (hA.symm ▸ hx))

/-- `Term.bvarsBelow` on arguments of `AnnotTerm.mkAppN`. -/
private theorem bvarsBelow_mkAppN_args :
    ∀ {k : Nat} {f : AnnotTerm} {args : List AnnotTerm},
      Term.bvarsBelow k (AnnotTerm.mkAppN f args).erase →
      ∀ a ∈ args, Term.bvarsBelow k a.erase
  | _, _, [], _, _, h => nomatch h
  | k, f, a :: args, hbv, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · have go : ∀ {g : AnnotTerm} {ys : List AnnotTerm},
          Term.bvarsBelow k (AnnotTerm.mkAppN g ys).erase → Term.bvarsBelow k g.erase := by
        intro g ys
        induction ys generalizing g with
        | nil => intro h; exact h
        | cons y ys ih =>
          intro h
          have h1 := ih h
          exact (by simpa only [AnnotTerm.erase, Term.bvarsBelow] using h1 :
            Term.bvarsBelow k g.erase ∧ Term.bvarsBelow k y.erase).1
      have h0 : Term.bvarsBelow k (AnnotTerm.app f x).erase := go hbv
      exact (by simpa only [AnnotTerm.erase, Term.bvarsBelow] using h0 :
        Term.bvarsBelow k f.erase ∧ Term.bvarsBelow k x.erase).2
    · exact bvarsBelow_mkAppN_args (f := .app f a) hbv x hx'

/-- Tail-frame invariance of `LfpDatum` (`params`, `idx`, `holeVal`, `carrier`, and `HFits`)
when the parameter value list `ps` is fixed. -/
private theorem lfp_tail_frame_invar {env : Env md} (m : EnvModel V env)
    {D : LfpDatum V md}
    (hReads : LfpReads m.acval env D)
    (hCtorReads : LfpCtorReads m.acval env D)
    (hClause : LfpClause m.acval D)
    (hDlen : D.names.length = D.k)
    (hDwid : D.N = D.k)
    (hkPos : 0 < D.k)
    (ψ : LevelParam → Nat)
    {σ₁ σ₂ : Nat → V} {ps : List V}
    (hFit₁ : SpineFit σ₁ (D.params ψ) ps) :
    SpineFit σ₂ (D.params ψ) ps ∧
    (∀ mc, mc < D.k →
      D.idx ψ (consList ps σ₁) mc = D.idx ψ (consList ps σ₂) mc ∧
      (∀ X, D.holeVal ψ (consList ps σ₁) X mc = D.holeVal ψ (consList ps σ₂) X mc) ∧
      D.carrier ψ (consList ps σ₁) mc = D.carrier ψ (consList ps σ₂) mc) ∧
    (∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ (consList ps σ₁)) X →
      ∀ mc, mc < D.k → ∀ t j fs,
        D.HFits ψ (consList ps σ₁) X t mc j fs ↔
          D.HFits ψ (consList ps σ₂) X t mc j fs) := by
  have hFit₂ : SpineFit σ₂ (D.params ψ) ps :=
    ((lfp_closed_params_ids m hReads hClause hkPos ψ).1 σ₁ σ₂ ps).mp hFit₁
  have hPerMem : ∀ mc, mc < D.k →
      D.idx ψ (consList ps σ₁) mc = D.idx ψ (consList ps σ₂) mc ∧
      (∀ X, D.holeVal ψ (consList ps σ₁) X mc = D.holeVal ψ (consList ps σ₂) X mc) ∧
      D.carrier ψ (consList ps σ₁) mc = D.carrier ψ (consList ps σ₂) mc := by
    intro mc hmc
    have hIdsIff : ∀ is : List V,
        SpineFit (consList ps σ₁) (D.ids mc ψ) is ↔ SpineFit (consList ps σ₂) (D.ids mc ψ) is :=
      (lfp_closed_params_ids m hReads hClause hmc ψ).2 σ₁ σ₂ ps hFit₁
    have hIdxEq : D.idx ψ (consList ps σ₁) mc = D.idx ψ (consList ps σ₂) mc := by
      refine ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
      · obtain ⟨is, his, rfl⟩ := mem_idxSet_elim ht
        exact tupW_mem ((hIdsIff is).mp his)
      · obtain ⟨is, his, rfl⟩ := mem_idxSet_elim ht
        exact tupW_mem ((hIdsIff is).mpr his)
    obtain ⟨cv, caps, hfm, hψ⟩ := hReads mc hmc
    obtain ⟨ta, ab, hta, htaEq, habMap, habPos, _⟩ := hψ ψ
    have hwf := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfm)
    have hcl : Term.Closed ta.erase :=
      denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hwf.1) hwf.2.2.2.1 hta
    have habLen : ab.length = (D.params ψ).length + (D.ids mc ψ).length := by
      have h1 := congrArg List.length habMap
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
    have hFitPars₁ : SpineFit σ₁ ((ab.take (D.params ψ).length).map (·.2.2)) ps := by
      rw [hTakeMap]
      have hsat : Sat V (D.pars mc ψ).reverse (consList ps σ₁) :=
        hClause.parsSat mc hmc ψ _ (sat_reverse_of_spineFit hFit₁)
      exact spineFit_of_sat_reverse (by rw [hFit₁.length_eq, hClause.parsLen mc hmc ψ]) hsat
    have hDropEq : interp V (consList ps σ₁) (mkPisAV (ab.drop (D.params ψ).length) (.sort (D.w ψ))) =
        interp V (consList ps σ₂) (mkPisAV (ab.drop (D.params ψ).length) (.sort (D.w ψ))) := by
      have hEqTop : interp V σ₁ (mkPisAV ab (.sort (D.w ψ))) = interp V σ₂ (mkPisAV ab (.sort (D.w ψ))) := by
        rw [← htaEq σ₁, ← htaEq σ₂]; exact interp_eq_of_closed hcl σ₁ σ₂
      exact (mkPisAV_sort_eq_inv_take_frames (n := (D.params ψ).length) (by omega) (by omega)
        habPos habPos hEqTop).2 ps hFitPars₁
    have hHoleEq : ∀ X, D.holeVal ψ (consList ps σ₁) X mc = D.holeVal ψ (consList ps σ₂) X mc := by
      intro X
      unfold LfpDatum.holeVal
      rw [← hDropMap]
      exact holeFam_eq_of_mkPisAV_sort_eq (fun d hd => habPos d (List.mem_of_mem_drop hd)) hDropEq
    have hCarEq : D.carrier ψ (consList ps σ₁) mc = D.carrier ψ (consList ps σ₂) mc := by
      have hmN : mc < D.N := hDwid.symm ▸ hmc
      refine famSpace_ext (lfpTuple_mem _ _ _ _ mc hmN)
        (hIdxEq.symm ▸ lfpTuple_mem _ _ _ _ mc hmN) fun t ht => ?_
      obtain ⟨is, his₁, rfl⟩ := mem_idxSet_elim ht
      have his₂ : SpineFit (consList ps σ₂) (D.ids mc ψ) is := (hIdsIff is).mp his₁
      rw [← hClause.leaf mc hmc ψ σ₁ ps is hFit₁ his₁,
          ← hClause.leaf mc hmc ψ σ₂ ps is hFit₂ his₂,
          interp_eq_of_closed (m.cval_closed (D.member mc) ψ) σ₁ σ₂]
    exact ⟨hIdxEq, hHoleEq, hCarEq⟩
  refine ⟨hFit₂, hPerMem, fun X hX₁ mc hmc t j fs => ?_⟩
  have hX₂ : InTupleSpace (D.w ψ) D.N (D.idx ψ (consList ps σ₂)) X := fun m' hm' => by
    rw [← (hPerMem m' (hDwid ▸ hm')).1]; exact hX₁ m' hm'
  have hOne : ∀ hj : j < D.nctors mc,
      (SpineFit (D.frame ψ (consList ps σ₁) X) (D.fields ψ mc j) fs ∧
       ∀ l, l < (D.ids mc ψ).length → ∃ e, (D.resIdx ψ mc j)[l]? = some e ∧
         interp V (consList fs (D.frame ψ (consList ps σ₁) X)) e = projS l t) ↔
      (SpineFit (D.frame ψ (consList ps σ₂) X) (D.fields ψ mc j) fs ∧
       ∀ l, l < (D.ids mc ψ).length → ∃ e, (D.resIdx ψ mc j)[l]? = some e ∧
         interp V (consList fs (D.frame ψ (consList ps σ₂) X)) e = projS l t) := by
    intro hj
    obtain ⟨cv', nPc', nF', hfcj', hcvNf, _, _, A_cj, hA_cj, _, hAψ⟩ := hCtorReads.2 mc hmc j hj
    obtain ⟨hpLenD, _, ab, Tys, hAden, habLen, hTysLen, hTysMem, hFeqOn⟩ := hAψ ψ
    have hwfCj := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfcj')
    -- `A_cj` is `WScoped (nPc' + D.k)` and `looseBVarsBounded 0 = true`
    have hA_ws_lb : Expr.WScoped (nPc' + D.k) A_cj ∧ A_cj.looseBVarsBounded 0 = true := by
      simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
      obtain ⟨e0, he0, rfl⟩ := hA_cj
      have he0Ws : Expr.WScoped (nPc' + D.k) e0 :=
        uInstPisWith_wscoped (fun a ha => by
            simp only [uNestPhs, List.mem_map, List.mem_range] at ha
            obtain ⟨i, hi, rfl⟩ := ha
            simp only [Expr.WScoped]; exact ⟨by omega, trivial⟩)
          (Expr.WScoped.of_not_hasFvar hcvNf) he0
      have he0Lb : e0.looseBVarsBounded 0 = true :=
        uInstPisWith_looseBVarsBounded (uNestPhs nPc') (fun a ha => by
            simp only [uNestPhs, List.mem_map] at ha
            obtain ⟨_, _, rfl⟩ := ha; rfl) hwfCj.2.2.2.1 he0
      refine ⟨uReplaceApps_wscoped (fun _ _ r hsub => ?_) he0Ws,
        uReplaceApps_looseBVarsBounded (fun _ _ r hsub => ?_) he0Lb⟩
      · simp only [uNestCanonSub] at hsub
        split at hsub
        · simp only [Option.map_eq_some_iff] at hsub
          obtain ⟨m', hm', rfl⟩ := hsub
          have hmLt := (findIdx?_eq_some_getElem hm').1
          simp only [Expr.WScoped]; exact ⟨by omega, trivial⟩
        · exact nomatch hsub
      · simp only [uNestCanonSub] at hsub
        split at hsub
        · simp only [Option.map_eq_some_iff] at hsub
          obtain ⟨_, _, rfl⟩ := hsub; rfl
        · exact nomatch hsub
    have hBvAll : Term.bvarsBelow (nPc' + D.k)
        (mkPisAV ab (AnnotTerm.mkAppN (.bvar (nF' + (D.k - 1 - mc))) (D.resIdx ψ mc j))).erase :=
      denoteMeta_bvarsBelow m hA_ws_lb.1 hA_ws_lb.2 hAden
    obtain ⟨hbvAb, hbvResApp⟩ := bvarsBelow_mkPisAV hBvAll
    have hSatD : ∀ σ, SpineFit σ (D.params ψ) ps →
        InTupleSpace (D.w ψ) D.N (D.idx ψ (consList ps σ)) X →
        Sat V (D.params ψ ++ Tys).reverse (D.frame ψ (consList ps σ) X) := by
      intro σ hFitσ hXσ
      have hSatP : Sat V (D.params ψ).reverse (consList ps σ) := sat_reverse_of_spineFit hFitσ
      have go : ∀ m', m' ≤ D.k →
          Sat V ((Tys.take m').reverse ++ (D.params ψ).reverse)
            (consList ((List.range m').map (D.holeVal ψ (consList ps σ) X)) (consList ps σ)) := by
        intro m'; induction m' with
        | zero => intro _; simpa [consList] using hSatP
        | succ m' ih =>
          intro hle
          have hprev := ih (by omega)
          have htake : Tys.take (m' + 1) = Tys.take m' ++ [Tys.getD m' default] := by
            rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
            simp [List.getD_eq_getElem?_getD, show m' < Tys.length by omega]
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
          simp only [consList]
          obtain ⟨_, _, _, _, hmem⟩ := hTysMem m' (by omega)
          exact Sat_cons V hprev (hmem (consList ps σ) X hSatP hXσ)
      have hfull := go D.k (Nat.le_refl _)
      rw [List.take_of_length_le (by omega : Tys.length ≤ D.k)] at hfull
      simpa [List.reverse_append, LfpDatum.frame] using hfull
    let preD : List V := ps ++ (List.range D.k).map (D.holeVal ψ (consList ps σ₁) X)
    have hpreDLen : preD.length = nPc' + D.k := by
      simp [preD, hFit₁.length_eq, hpLenD]
    have hFr1 : D.frame ψ (consList ps σ₁) X = consList preD σ₁ := by
      unfold LfpDatum.frame; simp [preD, consList_append]
    have hFr2 : D.frame ψ (consList ps σ₂) X = consList preD σ₂ := by
      unfold LfpDatum.frame
      have hmap : (List.range D.k).map (D.holeVal ψ (consList ps σ₂) X) =
          (List.range D.k).map (D.holeVal ψ (consList ps σ₁) X) :=
        List.map_congr_left fun m' hm' => ((hPerMem m' (List.mem_range.mp hm')).2.1 X).symm
      rw [hmap]; simp [preD, consList_append]
    have hSpAb : SpineFit (D.frame ψ (consList ps σ₁) X) (ab.map (·.2.2)) fs ↔
        SpineFit (D.frame ψ (consList ps σ₂) X) (ab.map (·.2.2)) fs := by
      rw [hFr1, hFr2]
      refine spineFit_congr_bvarsBelow fun i F hF => ?_
      rw [List.getElem?_map, Option.map_eq_some_iff] at hF
      obtain ⟨p, hp, rfl⟩ := hF
      rw [hpreDLen]
      exact hbvAb i p hp
    have hSpFields : SpineFit (D.frame ψ (consList ps σ₁) X) (D.fields ψ mc j) fs ↔
        SpineFit (D.frame ψ (consList ps σ₂) X) (D.fields ψ mc j) fs :=
      (FieldsEqOn.spineFit_iff hFeqOn (hSatD σ₁ hFit₁ hX₁) fs).symm.trans
        (hSpAb.trans (FieldsEqOn.spineFit_iff hFeqOn (hSatD σ₂ hFit₂ hX₂) fs))
    refine ⟨fun ⟨hsp, hres⟩ => ⟨hSpFields.mp hsp, fun l hl => ?_⟩,
            fun ⟨hsp, hres⟩ => ⟨hSpFields.mpr hsp, fun l hl => ?_⟩⟩
    · obtain ⟨e, he, heq⟩ := hres l hl
      have hfsLen : fs.length = nF' := by
        have := SpineFit.length_eq (hSpAb.mp ((FieldsEqOn.spineFit_iff hFeqOn (hSatD σ₁ hFit₁ hX₁) fs).mpr hsp))
        simpa [habLen] using this
      have hbvE : Term.bvarsBelow (preD ++ fs).length e.erase := by
        have h1 := bvarsBelow_mkAppN_args hbvResApp e (List.mem_of_getElem? he)
        simpa only [List.length_append, hpreDLen, habLen, hfsLen] using h1
      refine ⟨e, he, ?_⟩
      rw [← heq, hFr1, hFr2, ← consList_append, ← consList_append]
      exact (interp_congr_bvarsBelow (pre := preD ++ fs) hbvE).symm
    · obtain ⟨e, he, heq⟩ := hres l hl
      have hfsLen : fs.length = nF' := by
        have := SpineFit.length_eq (hSpAb.mpr ((FieldsEqOn.spineFit_iff hFeqOn (hSatD σ₂ hFit₂ hX₂) fs).mpr hsp))
        simpa [habLen] using this
      have hbvE : Term.bvarsBelow (preD ++ fs).length e.erase := by
        have h1 := bvarsBelow_mkAppN_args hbvResApp e (List.mem_of_getElem? he)
        simpa only [List.length_append, hpreDLen, habLen, hfsLen] using h1
      refine ⟨e, he, ?_⟩
      rw [← heq, hFr1, hFr2, ← consList_append, ← consList_append]
      exact interp_congr_bvarsBelow (pre := preD ++ fs) hbvE
  constructor
  · intro ⟨hj, hrest⟩; exact ⟨hj, (hOne hj).mp hrest⟩
  · intro ⟨hj, hrest⟩; exact ⟨hj, (hOne hj).mpr hrest⟩

/-- Any member of a positive-bit `mkPisAV ab (.sort w)` agreeing with `g` on all fitting
argument spines equals `holeFam σ (ab.map (·.2.2)) g`. -/
private theorem eq_holeFam_of_mem_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {w : Nat} {σ : Nat → V} {f : V} {g : List V → V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      f ∈ˢ interp V σ (mkPisAV ab (.sort w)) →
      (∀ is : List V, SpineFit σ (ab.map (·.2.2)) is → appList f is = g is) →
      f = holeFam σ (ab.map (·.2.2)) g
  | [], _, _, _, _, _, _, hg => by simpa [holeFam] using hg [] trivial
  | (_, v, A) :: rest, w, σ, f, g, hpos, hf, hg => by
    have hv : v ≠ 0 := hpos _ (.head _)
    have hfPi : f ∈ˢ piSet (interp V σ A) (fun a => interp V (cons a σ) (mkPisAV rest (.sort w))) := by
      simpa only [mkPisAV, interp_pi, piR_pos hv] using hf
    rw [← eq_graph_app_of_mem_piSet hfPi]
    simp only [List.map_cons, holeFam, lamR_pos Nat.one_ne_zero]
    exact graph_congr fun a ha =>
      eq_holeFam_of_mem_mkPisAV (fun d hd => hpos d (.tail _ hd)) (app_mem_of_mem_piSet hfPi ha)
        fun is his => by simpa [appList_cons] using hg (a :: is) ⟨ha, his⟩


/-- Shared ambient root data for nested-block induction at a fixed parameter spine `pVals`. -/
structure NestAmb {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (ρ : Nat → V) (pVals : List V) (hpFit : SpineFit ρ rb.paramAs pVals) where
  holes0 : List (Expr md)
  hHolesLen : holes0.length = spec.members.length
  hHolesOk : ∀ m, m < spec.members.length → ∃ synM instM,
    w.memberSynTys[m]? = some synM ∧
    uInstPisWith w.g.params synM = some instM ∧
    holes0[m]? = some (.fvar (spec.nP + m) instM)
  rpf : RootPosFrame u h φ rb holes0

/-- Construct the canonical `NestAmb` from any `hNest : spec.members.length < w.g.cls.length`. -/
private theorem nestAmb_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (hNest : spec.members.length < w.g.cls.length)
    (ρ : Nat → V) (pVals : List V) (hpFit : SpineFit ρ rb.paramAs pVals) :
    Nonempty (NestAmb u h φ rb pr ρ pVals hpFit) := by
  obtain ⟨_, _, _, holes0, _, _, _, _, _, _, _, _, _, _, _, _, hHolesLen, hHolesOk, _⟩ :=
    h.aux_seeds spec.members.length (Nat.le_refl _) hNest
  exact ⟨⟨holes0, hHolesLen, hHolesOk, Classical.choice (rootPosFrame_exists u h φ rb hHolesLen hHolesOk)⟩⟩

/-- Any `holes0'` matching `w.memberSynTys` equals the canonical `A.holes0`. -/
private theorem holes0_eq_canon {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) {holes0' : List (Expr md)}
    (hLen : holes0'.length = spec.members.length)
    (hOk : ∀ m, m < spec.members.length → ∃ synM instM,
      w.memberSynTys[m]? = some synM ∧
      uInstPisWith w.g.params synM = some instM ∧
      holes0'[m]? = some (.fvar (spec.nP + m) instM)) :
    holes0' = A.holes0 := by
  refine List.ext_getElem (hLen.trans A.hHolesLen.symm) fun m hm1 hm2 => ?_
  have hmk : m < spec.members.length := hLen ▸ hm1
  obtain ⟨syn1, inst1, hs1, hi1, hg1⟩ := hOk m hmk
  obtain ⟨syn2, inst2, hs2, hi2, hg2⟩ := A.hHolesOk m hmk
  obtain rfl := Option.some.inj (hs1.symm.trans hs2)
  obtain rfl := Option.some.inj (hi1.symm.trans hi2)
  have h1 : holes0'[m] = .fvar (spec.nP + m) inst1 :=
    Option.some.inj ((List.getElem?_eq_getElem hm1).symm.trans hg1)
  have h2 : A.holes0[m] = .fvar (spec.nP + m) inst1 :=
    Option.some.inj ((List.getElem?_eq_getElem hm2).symm.trans hg2)
  exact h1.trans h2.symm

/-- Self-contained positivity frame at depth `ctx.hi`, either the root block (`spec.posCtx`) or
the extended context `ctxBase.pushCont cIdxs` of any container node. -/
structure PosFrame {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) where
  ctx : PosCtx md
  targets : List (Expr md)
  holeCls : Nat → Nat → Prop
  Δ : List AnnotTerm
  R : FrameRel V
  frExt : Nat → V
  hCtxNP : ctx.nP = spec.nP
  hCtxNames : ctx.names = spec.memberNames
  hCtxNIdxs : ctx.nIdxs = spec.posCtx.nIdxs
  hCtxSort : ctx.sort = some spec.resSort
  hHiGe : spec.posCtx.hi ≤ ctx.hi
  hΔLen : Δ.length = ctx.hi
  hΔDropRoot : Δ.drop (ctx.hi - spec.posCtx.hi) = A.rpf.Δ_root
  hHoleArCls : ∀ r t_cls, r < ctx.totalHoles → holeCls r t_cls →
    ∃ hc : t_cls < w.g.cls.length, ctx.holeAr r = (pr.cdOf t_cls hc).ci.nIdx
  hRSymm : R.Symm
  hRRefl : ∀ σ σ', R σ σ' → R σ σ
  hRAg : R.AgreesOff (ctx.isHolePos ctx.hi)
  hRRich : spec.resSort.eval φ ≠ 0 → RichOn (ctx.holeQ ctx.hi) R
  hRDom : ∀ σ σ', R σ σ' → Sat V Δ σ ∧ Sat V Δ σ'
  hFrR : R frExt frExt
  hFrLow : ∀ j, j < spec.nP → frExt (ctx.hi - 1 - j) = (consList pVals ρ) (spec.nP - 1 - j)
  hTargetsLen : targets.length = ctx.totalHoles
  hTargets : ∀ r, r < ctx.totalHoles → ∃ targ targA,
    targets[r]? = some targ ∧
    (∃ I us targs, targ = Expr.mkAppN (.const I us) targs ∧
      ∀ t_cls, holeCls r t_cls → ∃ hc : t_cls < w.g.cls.length, targs.length = (pr.cdOf t_cls hc).ci.nPc) ∧
    Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ spec.nP targ = some targA ∧
    WellDenotedV V (consList pVals ρ) targA ∧
    interp V (consList pVals ρ) targA = frExt (ctx.hi - 1 - (spec.nP + r))

/-- The root `PosFrame` at `spec.posCtx`. -/
private noncomputable def rootPosFrame {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) : PosFrame A where
  ctx := spec.posCtx
  targets := rootMemberTargets spec w.g
  holeCls := rootHoleCls spec.members.length
  Δ := A.rpf.Δ_root
  R := holeRel rb.D₀ φ (consList pVals ρ)
  frExt := rb.D₀.frame φ (consList pVals ρ) (rb.D₀.carrier φ (consList pVals ρ))
  hCtxNP := rfl
  hCtxNames := rfl
  hCtxNIdxs := rfl
  hCtxSort := rfl
  hHiGe := Nat.le_refl _
  hΔLen := A.rpf.hΔLen
  hΔDropRoot := by simp
  hHoleArCls := fun r t_cls hr ht => by
    obtain ⟨hrk, rfl⟩ := ht
    have hct : t_cls < w.g.cls.length := Nat.lt_of_lt_of_le hrk h.g_cls_ge
    obtain ⟨mem, _, ci0, hmem, _, hci0, _, _, _, _, _, hnIdx0, _, _⟩ := h.member_classes t_cls hrk
    have hciEq : ci0 = (pr.cdOf t_cls hct).ci := Option.some.inj (hci0.symm.trans (pr.cdOf t_cls hct).hci)
    refine ⟨hct, ?_⟩
    have hltK : t_cls < spec.posCtx.k := by simpa [UniformBlockSpec.posCtx, PosCtx.k, UniformBlockSpec.memberNames] using hrk
    change (if t_cls < spec.posCtx.k then spec.posCtx.nIdxs.getD t_cls 0 else _) = _
    simp only [hltK, ↓reduceIte]
    simp only [UniformBlockSpec.posCtx, UniformBlockSpec.memberNIdxs,
      List.getD_eq_getElem?_getD, List.getElem?_map, hmem, Option.map_some, Option.getD_some,
      ← hciEq, hnIdx0]
  hRSymm := holeRel_symm rb.D₀ φ (consList pVals ρ)
  hRRefl := by rintro _ _ ⟨X, _, hX, _, rfl, rfl⟩; exact ⟨X, X, hX, hX, rfl, rfl⟩
  hRAg := holeRel_agreesOff rb.D₀ φ (consList pVals ρ) (by
    simp [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames, rb.hK])
  hRRich := holeRel_richOn_root u h φ rb hpFit
  hRDom := by
    rintro _ _ ⟨X, X', hX, hX', rfl, rfl⟩
    exact ⟨A.rpf.hSatOf ρ pVals hpFit X hX, A.rpf.hSatOf ρ pVals hpFit X' hX'⟩
  hFrR := ⟨_, _, lfpTuple_mem _ _ _ _, lfpTuple_mem _ _ _ _, rfl, rfl⟩
  hFrLow := fun j hj => by
    have hposHi : spec.posCtx.hi = spec.nP + rb.D₀.k := by
      simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
        UniformBlockSpec.memberNames, rb.hK]
    unfold LfpDatum.frame
    rw [hposHi, consList_get_ge _ _ _ (by simp; omega)]
    simp only [List.length_map, List.length_range]
    congr 1; omega
  hTargetsLen := by
    simp [rootMemberTargets, UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames]
  hTargets := fun r hr => by
    have hrk : r < spec.members.length := by
      simpa [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames] using hr
    have hget : (rootMemberTargets spec w.g)[r]? = some ((rootMemberTargets spec w.g).getD r default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [rootMemberTargets]; exact hrk)]; rfl
    obtain ⟨hws, hlb, hden, hsem⟩ := A.rpf.hBackTargets r hrk
    obtain ⟨hwd, heq⟩ := hsem ρ pVals hpFit
    have hShape : ∃ I us targs, (rootMemberTargets spec w.g).getD r default = Expr.mkAppN (.const I us) targs ∧
        ∀ t_cls, rootHoleCls spec.members.length r t_cls →
          ∃ hc : t_cls < w.g.cls.length, targs.length = (pr.cdOf t_cls hc).ci.nPc := by
      refine ⟨spec.memberNames.getD r default, spec.lps.map .param, w.g.params,
        by simp [rootMemberTargets, List.getD_eq_getElem?_getD, hrk], fun t_cls ht => ?_⟩
      obtain ⟨hr', rfl⟩ := ht
      have hct : t_cls < w.g.cls.length := Nat.lt_of_lt_of_le hr' h.g_cls_ge
      obtain ⟨_, _, ci0, _, _, hci0, _, _, _, _, hnPc0, _, _, _⟩ := h.member_classes t_cls hr'
      have hciEq : ci0 = (pr.cdOf t_cls hct).ci := Option.some.inj (hci0.symm.trans (pr.cdOf t_cls hct).hci)
      exact ⟨hct, by rw [h.g_params_len, ← hciEq, hnPc0]⟩
    refine ⟨(rootMemberTargets spec w.g).getD r default, _, hget, hShape, hws, hlb, hden, hwd, ?_⟩
    have hposHi : spec.posCtx.hi - 1 - (spec.nP + r) = rb.D₀.k - 1 - r := by
      simp only [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
        UniformBlockSpec.memberNames, List.length_map, List.length_nil, Nat.add_zero]
      have := rb.hK; omega
    rw [hposHi]
    unfold LfpDatum.frame
    rw [consList_range_map_get _ _ rb.D₀.k r (rb.hK.symm ▸ hrk)]
    exact heq

/-- Complete semantic bundle for a mutual container group pushed onto `pfBase : PosFrame A`. -/
private structure ContGroupData {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} (pfBase : PosFrame A) where
  lpsC : List LevelParam
  nPc : Nat
  us : List Level
  pArgs : List (Expr md)
  grpNames : List (Key md)
  cIdxs : List Nat
  instTys : List (Expr md)
  grpClsRel : Nat → Nat → Prop
  D : LfpDatum V md
  hDCanon : u.lfpBlocks.find? (fun D' => D'.names == D.names) = some D
  hDin : D ∈ u.lfpBlocks
  hClause : LfpClause u.mp.base2.acval D
  hStored : LfpStored env D
  hReads : LfpReads u.mp.base2.acval env D
  hCtorReads : LfpCtorReads u.mp.base2.acval env D
  hOwn : LfpOwn env D
  hDnd : D.names.Nodup
  hDlen : D.names.length = D.k
  hDwid : D.N = D.k
  hkPos : 0 < D.k
  hGrpNodup : grpNames.Nodup
  hGrpIffD : ∀ x, x ∈ grpNames ↔ x ∈ D.names
  hGrpLen : grpNames.length = D.k
  hCIdxsLen : cIdxs.length = grpNames.length
  hInstTysLen : instTys.length = grpNames.length
  hUsLen : us.length = lpsC.length
  hPLen : pArgs.length = nPc
  hParamsLen : (D.params (Level.substFn φ lpsC us)).length = nPc
  hDw : D.w (Level.substFn φ lpsC us) = spec.resSort.eval φ
  idxInD : Nat → Nat
  idxInGrp : Nat → Nat
  hIdxInD : ∀ cL, cL < grpNames.length → idxInD cL < D.k ∧ D.member (idxInD cL) = grpNames.getD cL default
  hIdxInGrp : ∀ cD, cD < D.k → idxInGrp cD < grpNames.length ∧ grpNames.getD (idxInGrp cD) default = D.member cD
  hIdxInvL : ∀ cL, cL < grpNames.length → idxInGrp (idxInD cL) = cL
  hIdxInvR : ∀ cD, cD < D.k → idxInD (idxInGrp cD) = cD
  hCIdxsEq : ∀ cL, cL < grpNames.length → cIdxs.getD cL 0 = (D.ids (idxInD cL) (Level.substFn φ lpsC us)).length
  pAsBase : List AnnotTerm
  hpSpBase : DenoteMetaSpine u.mp.base2.acval env φ pfBase.ctx.hi pArgs pAsBase
  hpFrBase : ∀ a ∈ pArgs, Rules.Frame pfBase.ctx.hi a
  hpCPBase : ∀ a ∈ pArgs, CtxOkPrefix u.mp.base2 φ pfBase.ctx.hi pfBase.Δ a
  hBaseSat : ∀ σ : Nat → V, Sat V pfBase.Δ σ →
    (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
    Sat V (D.params (Level.substFn φ lpsC us)).reverse (consList (pAsBase.map (interp V σ)) σ)
  instTysAs : List AnnotTerm
  hInstAsLen : instTysAs.length = grpNames.length
  hInstFr : ∀ cL, cL < grpNames.length → Rules.Frame pfBase.ctx.hi (instTys.getD cL default)
  hInstCP : ∀ cL, cL < grpNames.length → CtxOkPrefix u.mp.base2 φ pfBase.ctx.hi pfBase.Δ (instTys.getD cL default)
  hInstAs : ∀ cL, cL < grpNames.length →
    denoteMeta u.mp.base2.acval env φ pfBase.ctx.hi (instTys.getD cL default) = some (instTysAs.getD cL default) ∧
    (∀ σ : Nat → V, Sat V pfBase.Δ σ → WellDenotedV V σ (instTysAs.getD cL default)) ∧
    (∀ σ : Nat → V, Sat V pfBase.Δ σ →
      ∀ Y, InTupleSpace (D.w (Level.substFn φ lpsC us)) D.N
          (D.idx (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V σ)) σ)) Y →
        D.holeVal (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V σ)) σ) Y (idxInD cL) ∈ˢ
          interp V σ (instTysAs.getD cL default))
  hTeleEq : ∀ σ σ', pfBase.R σ σ' → ∀ cD, cD < D.N →
    Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ)) σ) (D.ids cD (Level.substFn φ lpsC us)) =
    Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ')) σ') (D.ids cD (Level.substFn φ lpsC us))
  pfExt : PosFrame A
  hPfExtCtx : pfExt.ctx = pfBase.ctx.pushCont cIdxs
  hPfExtTargets : pfExt.targets = recContTargets spec.nP pfBase.ctx.hi pfBase.targets us pArgs grpNames
  hPfExtHoleCls : pfExt.holeCls = pushHoleCls pfBase.ctx.totalHoles pfBase.holeCls grpClsRel
  hPfExtΔ : pfExt.Δ = ((List.range grpNames.length).map fun g => (instTysAs.getD g default).liftN g 0).reverse ++ pfBase.Δ
  hPfExtR : pfExt.R = contExtRel D (Level.substFn φ lpsC us) pAsBase grpNames.length idxInD pfBase.R
  hPfExtFr : pfExt.frExt = contExtFrame D (Level.substFn φ lpsC us) pAsBase grpNames.length idxInD pfBase.frExt
    (D.carrier (Level.substFn φ lpsC us) (consList (pAsBase.map (interp V pfBase.frExt)) pfBase.frExt))
  hClassEq : ∀ cL c_cls, cL < grpNames.length → grpClsRel cL c_cls →
    ∃ hc : c_cls < w.g.cls.length,
      let cd := pr.cdOf c_cls hc
      cd.D = D ∧
      cd.mc = idxInD cL ∧
      Level.substFn φ cd.cvC.levelParams cd.ci.lvls = Level.substFn φ lpsC us ∧
      cd.dsAs.map (interp V (consList pVals ρ)) = pAsBase.map (interp V pfBase.frExt)

/-- Build `ContGroupData` from any container group witness (`RecPosFieldD.cont` or `h.aux_seeds`)
over `pfBase : PosFrame A`. -/
private theorem contGroupData_exists {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} (pfBase : PosFrame A)
    {C : Key md} {cvC : ConstantVal md} {capsC : IndCaps md}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {grpClsRel : Nat → Nat → Prop}
    (hfC : env.find? C = some (.indInfo cvC capsC))
    (hneQ : C ≠ Ix.Kernel.quotName)
    (hNotMem : spec.memberNames.contains C = false)
    (hneAll : capsC.all ≠ [])
    (_hlpsC : cvC.levelParams = lpsC)
    (hnPcEq : capsC.nparams = nPc)
    (husLen : us.length = lpsC.length)
    (hpLen : pArgs.length = nPc)
    (hpFrBase : ∀ a ∈ pArgs, Rules.Frame pfBase.ctx.hi a)
    (hpCPBase : ∀ a ∈ pArgs, CtxOkPrefix u.mp.base2 φ pfBase.ctx.hi pfBase.Δ a)
    (hnd : grpNames.Nodup)
    (hgrpEq : ∀ x, x ∈ grpNames ↔ x ∈ capsC.all)
    (hcIdxsLen : cIdxs.length = grpNames.length)
    (hinstLen : instTys.length = grpNames.length)
    (hinfFrame : ∃ tyF, (rulesJW (md := md)).infer env pfBase.ctx.hi
      (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF)
    (hMemStep : ∀ cL, cL < grpNames.length → ∃ cvCm capsCm ibs sM,
      env.find? (grpNames.getD cL default) = some (.indInfo cvCm capsCm) ∧
      cvCm.levelParams = lpsC ∧
      uInstPisWith pArgs (cvCm.type.instantiateLevelParams lpsC us) = some (instTys.getD cL default) ∧
      (instTys.getD cL default).stripPis (cIdxs.getD cL 0) = some (ibs, .sort sM) ∧
      (∀ φ' : LevelParam → Nat, Level.eval φ' sM = Level.eval φ' spec.resSort) ∧
      (∀ b ∈ ibs, exprNoFvarIn spec.nP pfBase.ctx.hi b.1 = true) ∧
      (∀ c_cls, grpClsRel cL c_cls →
        c_cls < w.g.cls.length ∧ ∃ ci', w.g.cls[c_cls]? = some ci' ∧
          ci'.ind = grpNames.getD cL default ∧
          RecClassMatchJ (rulesJW (md := md)) env spec w.memberSynTys w.g.params ci'.lvls ci'.ds us
            (pArgs.map (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []))))) :
    ∃ cg : ContGroupData pfBase,
      cg.lpsC = lpsC ∧ cg.nPc = nPc ∧ cg.us = us ∧ cg.pArgs = pArgs ∧
      cg.grpNames = grpNames ∧ cg.cIdxs = cIdxs ∧ cg.instTys = instTys ∧
      cg.grpClsRel = grpClsRel := by
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  let σB := consList pVals ρ
  let ψC := Level.substFn φ lpsC us
  obtain ⟨D, mmC, hDCanon0, hDin, hDNames, hmmC, hmemC⟩ := findLfpFor_exists u hfC hneQ
  have hDCanon : u.lfpBlocks.find? (fun D' => D'.names == D.names) = some D := hDNames.symm ▸ hDCanon0
  obtain ⟨hClause, hStored, hReads, hCtorReads⟩ := u.lfp_ok D hDin
  have hDnd : D.names.Nodup := u.lfpCover.nodup D hDin
  have hDlen : D.names.length = D.k := u.lfpCover.len D hDin
  have hOwn : LfpOwn env D := u.lfpCover.own D hDin
  have hDwid : D.N = D.k := u.lfpCover.wid D hDin
  have hGrpIffD : ∀ x, x ∈ grpNames ↔ x ∈ D.names := fun x => (hgrpEq x).trans (hDNames ▸ Iff.rfl)
  have hGrpLen : grpNames.length = D.k := (nodup_length_eq_of_iff hnd hDnd hGrpIffD).trans hDlen
  have h0Grp : 0 < grpNames.length := by
    cases hgn : grpNames with
    | nil =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil capsC.all hneAll
      have := (hgrpEq x).mpr hx; rw [hgn] at this; exact nomatch this
    | cons _ _ => simp
  have hkPos : 0 < D.k := hGrpLen ▸ h0Grp
  let idxInD : Nat → Nat := fun c => (D.names.findIdx? (· == grpNames.getD c default)).getD 0
  let idxInGrp : Nat → Nat := fun cD => (grpNames.findIdx? (· == D.member cD)).getD 0
  have hIdxInD : ∀ c, c < grpNames.length → idxInD c < D.k ∧ D.member (idxInD c) = grpNames.getD c default := by
    intro c hc
    have hmemG : grpNames.getD c default ∈ D.names := (hGrpIffD _).mp (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
      exact List.getElem_mem hc)
    obtain ⟨j, hjFind, hjLt, hjEq⟩ := findIdx?_eq_some_of_mem hmemG
    refine ⟨hDlen ▸ (by simp only [idxInD, hjFind, Option.getD_some]; exact hjLt), ?_⟩
    unfold idxInD LfpDatum.member
    rw [hjFind, Option.getD_some, List.getD_eq_getElem?_getD, hjEq, Option.getD_some]
  have hIdxInGrp : ∀ cD, cD < D.k → idxInGrp cD < grpNames.length ∧
      grpNames.getD (idxInGrp cD) default = D.member cD := by
    intro cD hcD
    have hmemD : D.member cD ∈ grpNames := (hGrpIffD _).mpr (by
      simp only [LfpDatum.member, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hDlen.symm ▸ hcD), Option.getD_some]
      exact List.getElem_mem (hDlen.symm ▸ hcD))
    obtain ⟨g, hgFind, hgLt, hgEq⟩ := findIdx?_eq_some_of_mem hmemD
    refine ⟨by simp only [idxInGrp, hgFind, Option.getD_some]; exact hgLt, ?_⟩
    unfold idxInGrp
    rw [hgFind, Option.getD_some, List.getD_eq_getElem?_getD, hgEq, Option.getD_some]
  have hIdxInvL : ∀ c, c < grpNames.length → idxInGrp (idxInD c) = c := by
    intro c hc
    obtain ⟨_, hEq⟩ := hIdxInD c hc
    have hfind := findIdx?_nodup_getElem hnd (List.getElem?_eq_getElem hc)
    have hEq' : D.member (idxInD c) = grpNames[c] := by
      rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
    simp only [idxInGrp, hEq', hfind, Option.getD_some]
  have hIdxInvR : ∀ cD, cD < D.k → idxInD (idxInGrp cD) = cD := by
    intro cD hcD
    obtain ⟨_, hEq⟩ := hIdxInGrp cD hcD
    have hcD' : cD < D.names.length := hDlen.symm ▸ hcD
    have hfind := findIdx?_nodup_getElem hDnd (List.getElem?_eq_getElem hcD')
    have hEq' : grpNames.getD (idxInGrp cD) default = D.names[cD] := by
      rw [hEq]; simp [LfpDatum.member, hcD']
    simp only [idxInD, hEq', hfind, Option.getD_some]
  -- Denote `pArgs` at `pfBase.ctx.hi` from `hinfFrame`
  obtain ⟨tyF, hinfF⟩ := hinfFrame
  have hfrF : Rules.Frame pfBase.ctx.hi (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) := by
    have go : ∀ {f : Expr md} {xs : List (Expr md)},
        Rules.Frame pfBase.ctx.hi f → (∀ x ∈ xs, Rules.Frame pfBase.ctx.hi x) →
        Rules.Frame pfBase.ctx.hi (Expr.mkAppN f xs) := by
      intro f xs hf hxs
      induction xs generalizing f with
      | nil => exact hf
      | cons x xs ih =>
        refine ih ⟨by simp [Expr.WScoped, hf.1, (hxs x (.head _)).1],
          by simp [Expr.looseBVarsBounded, hf.2.1, (hxs x (.head _)).2.1],
          fun l hl => by
            simp only [Expr.fvarLeaves, List.mem_append] at hl
            exact hl.elim (hf.2.2 l) ((hxs x (.head _)).2.2 l)⟩ fun y hy => hxs y (.tail _ hy)
    exact go ⟨by simp [Expr.WScoped], rfl, fun _ h0 => by simp [Expr.fvarLeaves] at h0⟩ hpFrBase
  have hpCBase : ∀ a ∈ pArgs, CtxOk m φ pfBase.ctx.hi pfBase.Δ a := fun a ha => (hpCPBase a ha).toCtxOk
  have hCF : CtxOk m φ pfBase.ctx.hi pfBase.Δ (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) := by
    have go : ∀ {f : Expr md} {xs : List (Expr md)},
        CtxOk m φ pfBase.ctx.hi pfBase.Δ f → (∀ x ∈ xs, CtxOk m φ pfBase.ctx.hi pfBase.Δ x) →
        CtxOk m φ pfBase.ctx.hi pfBase.Δ (Expr.mkAppN f xs) := by
      intro f xs hf hxs
      induction xs generalizing f with
      | nil => exact hf
      | cons x xs ih => exact ih (CtxOk.app hf (hxs x (.head _))) fun y hy => hxs y (.tail _ hy)
    exact go (CtxOk.of_fvarLeaves_nil pfBase.hΔLen (by simp [Expr.fvarLeaves])) hpCBase
  obtain ⟨appA, hdenApp⟩ := hJ.accepted φ hinfF hfrF.1 hfrF.2.1 hfrF.2.2
  obtain ⟨headA, pAsBase, hdenHead0, hpSpBase, rfl⟩ := denoteMeta_mkAppN_inv hdenApp
  obtain ⟨taF, htaF⟩ := hJ.reads φ hinfF hfrF.1 hfrF.2.1 hfrF.2.2 hCF hdenApp
  have hWdF := (hJ.infer φ hinfF hfrF.1 hfrF.2.1 hfrF.2.2 hCF hdenApp htaF).1
  -- Extract `hBaseSat` from `hWdF`
  have hBaseSat : ∀ σ : Nat → V, Sat V pfBase.Δ σ →
      (∀ a ∈ pAsBase, WellDenotedV V σ a) ∧
      Sat V (D.params ψC).reverse (consList (pAsBase.map (interp V σ)) σ) := by
    obtain ⟨hcD0, hEqD0⟩ := hIdxInD 0 h0Grp
    obtain ⟨cv0, caps0, hf0, hR0⟩ := hReads (idxInD 0) hcD0
    have hf0' : env.find? (grpNames.getD 0 default) = some (.indInfo cv0 caps0) := by rwa [← hEqD0]
    obtain ⟨cv0', caps0', _, _, hf0'', hlps0', _⟩ := hMemStep 0 h0Grp
    rw [hf0'] at hf0''; cases hf0''
    have hHeadEq : headA = m.acval (grpNames.getD 0 default) ψC := by
      simp only [denoteMeta, hf0', ConstantInfo.toConstantVal, hlps0', husLen, ↓reduceIte,
        Option.some.injEq] at hdenHead0
      exact hdenHead0.symm
    obtain ⟨ta0, ab0, hta0, hta0Eq, hab0Map, hab0Pos, _⟩ := hR0 ψC
    have hpLenPar0 : pAsBase.length = (D.pars (idxInD 0) ψC).length := by
      rw [← denoteMetaSpine_length_eq hpSpBase, hpLen, ← hnPcEq, hClause.parsLen (idxInD 0) hcD0 ψC,
        (hOwn.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC]
    have hab0Split : mkPisAV ab0 (.sort (D.w ψC)) =
        mkPisAV (ab0.take pAsBase.length) (mkPisAV (ab0.drop pAsBase.length) (.sort (D.w ψC))) := by
      have go : ∀ (xs ys : List (Nat × Nat × AnnotTerm)) (r : AnnotTerm),
          mkPisAV (xs ++ ys) r = mkPisAV xs (mkPisAV ys r) := by
        intro xs ys r; induction xs with | nil => rfl | cons d xs ih => simp [mkPisAV, ih]
      rw [← go, List.take_append_drop]
    have hlenTake : pAsBase.length = (ab0.take pAsBase.length).length := by
      have h1 := congrArg List.length hab0Map
      simp only [List.length_map, List.length_append] at h1
      rw [List.length_take]; omega
    have hmapTake : (ab0.take pAsBase.length).map (·.2.2) = D.pars (idxInD 0) ψC := by
      rw [List.map_take, hab0Map, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    intro σ hσ
    have hWdσ : WellDenotedV V σ (AnnotTerm.mkAppN (m.acval (grpNames.getD 0 default) ψC) pAsBase) := by
      rw [← hHeadEq]; exact hWdF σ hσ
    have hacMem0 : interp V σ (m.acval (grpNames.getD 0 default) ψC) ∈ˢ
        interp V σ (mkPisAV (ab0.take pAsBase.length) (mkPisAV (ab0.drop pAsBase.length) (.sort (D.w ψC)))) := by
      have hnm0 : (ConstantInfo.indInfo cv0 caps0).name = grpNames.getD 0 default := by
        unfold Env.find? at hf0'
        have hBeq : ((ConstantInfo.indInfo cv0 caps0).name == grpNames.getD 0 default) = true :=
          List.find?_some (p := fun x : ConstantInfo md => x.name == grpNames.getD 0 default) hf0'
        exact eq_of_beq hBeq
      rw [← hab0Split, ← hta0Eq σ, ← hnm0]
      exact u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hf0') ψC ta0 hta0 σ
    have hFitPars0 : SpineFit σ (D.pars (idxInD 0) ψC) (pAsBase.map (interp V σ)) := by
      rw [← hmapTake]
      exact spineFit_of_wellDenoted_mkAppN_pi hlenTake
        (fun d hd => hab0Pos d (List.mem_of_mem_take hd)) hWdσ.1 hacMem0
    exact ⟨(wellDenotedV_mkAppN_inv hWdσ).2,
      hClause.parsSatInv (idxInD 0) hcD0 ψC _ (sat_reverse_of_spineFit hFitPars0)⟩
  -- Per-member facts (`hDw`, `hcIdxsEq`, `instTysAs`, `hTeleEq`)
  have hMemFacts : ∀ cL, cL < grpNames.length →
      D.w ψC = spec.resSort.eval φ ∧ cIdxs.getD cL 0 = (D.ids (idxInD cL) ψC).length ∧
      Rules.Frame pfBase.ctx.hi (instTys.getD cL default) ∧
      CtxOkPrefix m φ pfBase.ctx.hi pfBase.Δ (instTys.getD cL default) ∧
      ∃ instTyA abI,
        denoteMeta m.acval env φ pfBase.ctx.hi (instTys.getD cL default) = some instTyA ∧
        abI.map (·.2.2) = D.ids (idxInD cL) ψC ∧
        instTyA = Ix.Kernel.Model.AnnotTerm.instSeq pAsBase (pAsBase.length - 1)
          (mkPisAV abI (.sort (D.w ψC))) ∧
        (∀ σ₁ σ₂, AgreeOff (pfBase.ctx.isHolePos pfBase.ctx.hi) σ₁ σ₂ →
          Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ₁)) σ₁) (D.ids (idxInD cL) ψC) =
          Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ₂)) σ₂) (D.ids (idxInD cL) ψC)) ∧
        (∀ σ : Nat → V, Sat V pfBase.Δ σ →
          WellDenotedV V σ instTyA ∧
          ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (pAsBase.map (interp V σ)) σ)) Y →
            D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD cL) ∈ˢ interp V σ instTyA) := by
    intro cL hcL
    obtain ⟨cvCm, capsCm, ibs, sM, hfm, hlpsM, hinst, hstrip, hsM, hibs, _⟩ := hMemStep cL hcL
    obtain ⟨hcD, hEqD⟩ := hIdxInD cL hcL
    have hfm' : env.find? (D.member (idxInD cL)) = some (.indInfo cvCm capsCm) := by rwa [hEqD]
    have hpLenM : pArgs.length = capsCm.nparams := by
      have h1 := (hOwn.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC
      have h2 := (hOwn.capsCtors (idxInD cL) hcD cvCm capsCm hfm').2.2 ψC
      omega
    obtain ⟨_, hfsEval⟩ := hOwn.formerSort (idxInD cL) hcD cvCm capsCm hfm'
      lpsC us pArgs (instTys.getD cL default) (cIdxs.getD cL 0) ibs sM
      hlpsM.symm husLen hpLenM hinst hstrip
    have hDw : D.w ψC = spec.resSort.eval φ := by
      have h1 := (hfsEval φ).1; rw [hsM φ] at h1; exact h1.symm
    have hcIdxEq : cIdxs.getD cL 0 = (D.ids (idxInD cL) ψC).length := (hfsEval φ).2
    have hTypeWd : ∀ ta, denoteMeta m.acval env ψC 0 cvCm.type = some ta → ∀ σ : Nat → V, WellDenotedV V σ ta :=
      fun ta hta => u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfm') ψC ta hta
    obtain ⟨hfrI, _, instTyA, abI, hdenI, hdropI, hinstAEq, hmemI⟩ :=
      denoteMeta_uInstPisWith_former hfm' hcD hlpsM husLen hpLenM hinst hstrip
        hOwn hReads hClause hTypeWd pfBase.hΔLen hpFrBase hpCBase hpSpBase
    have hCPI : CtxOkPrefix m φ pfBase.ctx.hi pfBase.Δ (instTys.getD cL default) := by
      have hwfM := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfm')
      have hnfInst : (cvCm.type.instantiateLevelParams lpsC us).fvarLeaves = [] :=
        fvarLeaves_instantiateLevelParams_eq_nil hwfM.1
      refine ⟨pfBase.hΔLen, fun l hl => ?_⟩
      rcases uInstPisWith_fvarLeaves pArgs hinst l hl with h0 | ⟨a, ha, hlA⟩
      · rw [hnfInst] at h0; exact nomatch h0
      · exact (hpCPBase a ha).2 l hlA
    refine ⟨hDw, hcIdxEq, hfrI, hCPI, instTyA, abI, hdenI, hdropI, hinstAEq, ?_,
      fun σ hσ => hmemI σ (hBaseSat σ hσ).1 (hBaseSat σ hσ).2⟩
    intro σ₁ σ₂ hag
    have hnfI : exprNoFvarIn spec.nP pfBase.ctx.hi (instTys.getD cL default) = true :=
      exprNoFvarIn_of_stripPis_sort hstrip hibs
    have hnbI : NoBVar (pfBase.ctx.isHolePos pfBase.ctx.hi) instTyA := by
      have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (Nat.le_refl pfBase.ctx.hi) hdenI hfrI.1 hnfI
      show NoBVar (fun i => pfBase.ctx.hi - pfBase.ctx.hi ≤ i ∧ i < pfBase.ctx.hi - pfBase.ctx.nP) instTyA
      rwa [pfBase.hCtxNP]
    rw [hinstAEq] at hnbI
    rw [← hdropI]
    exact teleOfFields_eq_of_instSeq_noBVar (wC := D.w ψC) (vs := [])
      (by simpa using hnbI) (by simpa [consList] using hag)
  have hDw : D.w ψC = spec.resSort.eval φ := (hMemFacts 0 h0Grp).1
  -- Collect `instTysAs`
  let instTysAs : List AnnotTerm := (List.range grpNames.length).map fun cL =>
    if hcL : cL < grpNames.length then (hMemFacts cL hcL).2.2.2.2.choose else default
  have hInstAsLen : instTysAs.length = grpNames.length := by simp [instTysAs]
  have hInstAs : ∀ cL, cL < grpNames.length →
      denoteMeta m.acval env φ pfBase.ctx.hi (instTys.getD cL default) = some (instTysAs.getD cL default) ∧
      (∀ σ : Nat → V, Sat V pfBase.Δ σ → WellDenotedV V σ (instTysAs.getD cL default)) ∧
      (∀ σ : Nat → V, Sat V pfBase.Δ σ →
        ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (pAsBase.map (interp V σ)) σ)) Y →
          D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD cL) ∈ˢ
            interp V σ (instTysAs.getD cL default)) := by
    intro cL hcL
    have hget : instTysAs.getD cL default = (hMemFacts cL hcL).2.2.2.2.choose := by
      simp [instTysAs, List.getD_eq_getElem?_getD, List.getElem?_range hcL, dif_pos hcL]
    rw [hget]
    obtain ⟨hdenI, _, _, _, hmemI⟩ := (hMemFacts cL hcL).2.2.2.2.choose_spec.choose_spec
    exact ⟨hdenI, fun σ hσ => (hmemI σ hσ).1, fun σ hσ => (hmemI σ hσ).2⟩
  have hTeleEq : ∀ σ σ', pfBase.R σ σ' → ∀ cD, cD < D.N →
      Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ)) σ) (D.ids cD ψC) =
      Ix.Kernel.Semantics.teleOfFields (consList (pAsBase.map (interp V σ')) σ') (D.ids cD ψC) := by
    intro σ σ' hR cD hcD
    have hcDk : cD < D.k := hDwid ▸ hcD
    obtain ⟨hc, _⟩ := hIdxInGrp cD hcDk
    have h1 := (hMemFacts (idxInGrp cD) hc).2.2.2.2.choose_spec.choose_spec.2.2.2.1 σ σ' (pfBase.hRAg σ σ' hR)
    rwa [hIdxInvR cD hcDk] at h1
  -- Back-substitute `pArgs` down to `spec.nP` at `pfBase.frExt`!
  let pArgsBack := pArgs.map (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []))
  let raBack : Nat → AnnotTerm := fun i =>
    if h1 : i < spec.nP then .bvar (spec.nP - 1 - i)
    else if h2 : i < pfBase.ctx.hi then
      (pfBase.hTargets (i - spec.nP) (by
        have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at h2; omega)).choose_spec.choose
    else default
  have hBackPArg : ∀ (a : Expr md) (aA : AnnotTerm),
      Rules.Frame pfBase.ctx.hi a →
      denoteMeta m.acval env φ pfBase.ctx.hi a = some aA →
      WellDenotedV V pfBase.frExt aA →
      Expr.WScoped spec.nP (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []) a) ∧
      (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []) a).looseBVarsBounded 0 = true ∧
      ∃ bA : AnnotTerm,
        denoteMeta m.acval env φ spec.nP
          (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []) a) = some bA ∧
        WellDenotedV V σB bA ∧
        interp V σB bA = interp V pfBase.frExt aA := by
    intro a aA hfrA hdenA hwdA
    have hfallLb : ∀ i r, recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets [] i = some r →
        r.looseBVarsBounded 0 = true := by
      intro i r hfi
      simp only [recNfBackMap] at hfi
      split at hfi
      · exact nomatch hfi
      · split at hfi
        · rename_i h1 h2
          have hr : i - spec.nP < pfBase.ctx.totalHoles := by
            have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at h2; omega
          have hSpec := (pfBase.hTargets (i - spec.nP) hr).choose_spec.choose_spec
          obtain rfl := Option.some.inj (hfi.symm.trans hSpec.1)
          exact hSpec.2.2.2.1
        · simp at hfi
    have hfallWs : ∀ i r, recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets [] i = some r →
        Expr.WScoped spec.nP r := by
      intro i r hfi
      simp only [recNfBackMap] at hfi
      split at hfi
      · exact nomatch hfi
      · split at hfi
        · rename_i h1 h2
          have hr : i - spec.nP < pfBase.ctx.totalHoles := by
            have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at h2; omega
          have hSpec := (pfBase.hTargets (i - spec.nP) hr).choose_spec.choose_spec
          obtain rfl := Option.some.inj (hfi.symm.trans hSpec.1)
          exact hSpec.2.2.1
        · simp at hfi
    have hwsB : Expr.WScoped spec.nP (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []) a) :=
      uReplaceFVars_wscoped hfallWs (fun i ty hm hnone => by
        have hilt := fvarLeaves_lt_of_wscoped hfrA.1 i ty hm
        by_cases h1 : i < spec.nP
        · exact ⟨h1, fvarLeaves_snd_wscoped hfrA.1 (i, ty) hm⟩
        · have hr : i - spec.nP < pfBase.ctx.totalHoles := by
            have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at hilt; omega
          have hSpec := (pfBase.hTargets (i - spec.nP) hr).choose_spec.choose_spec
          have hsome : recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets [] i =
              some (pfBase.hTargets (i - spec.nP) hr).choose := by
            dsimp only [recNfBackMap]; simp only [h1, hilt, ↓reduceIte]; exact hSpec.1
          rw [hnone] at hsome; exact nomatch hsome)
    have hlbB : (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []) a).looseBVarsBounded 0 = true :=
      uReplaceFVars_looseBVarsBounded hfallLb hfrA.2.1
    have hdenA' : denoteMeta m.acval env (Level.substFn φ [] []) pfBase.ctx.hi a = some aA := by
      simpa [Level.substFn] using hdenA
    obtain ⟨bA, hbDen, hbSem⟩ := denoteMeta_uReplaceFVars_wd_interp u.mp (lps := []) (us := [])
      a pfBase.ctx.hi spec.nP (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []) raBack aA
      (fvarLeaves_lt_of_wscoped hfrA.1)
      (fun i hi => by
        by_cases h1 : i < spec.nP
        · left; exact ⟨by simp [recNfBackMap, h1], h1, by simp [raBack, h1]⟩
        · right
          have hr : i - spec.nP < pfBase.ctx.totalHoles := by
            have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at hi; omega
          have hSpec := (pfBase.hTargets (i - spec.nP) hr).choose_spec.choose_spec
          refine ⟨(pfBase.hTargets (i - spec.nP) hr).choose, ?_, hSpec.2.2.1, hSpec.2.2.2.1, ?_⟩
          · dsimp only [recNfBackMap]; simp only [h1, hi, ↓reduceIte]; exact hSpec.1
          · simp only [raBack, h1, hi, ↓reduceDIte]; exact hSpec.2.2.2.2.1)
      hfallLb hdenA'
    rw [Ix.Kernel.exprInstLevelParams_nil] at hbDen
    have hSem := hbSem pfBase.frExt σB (fun i hi => by
      by_cases h1 : i < spec.nP
      · simp only [raBack, h1, ↓reduceDIte, interp_bvar]
        exact ⟨⟨trivial, trivial⟩, pfBase.hFrLow i h1⟩
      · have hr : i - spec.nP < pfBase.ctx.totalHoles := by
          have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at hi; omega
        have hSpec := (pfBase.hTargets (i - spec.nP) hr).choose_spec.choose_spec
        simp only [raBack, h1, hi, ↓reduceDIte]
        have hidxEq : spec.nP + (i - spec.nP) = i := by omega
        exact ⟨hSpec.2.2.2.2.2.1, by rw [hSpec.2.2.2.2.2.2, hidxEq]⟩)
    exact ⟨hwsB, hlbB, bA, hbDen, hSem.1.mpr hwdA, hSem.2⟩
  -- Build `pBackAs` spine corresponding to `pArgsBack`
  have hpBackSpEx : ∃ pBackAs : List AnnotTerm,
      (∀ d ∈ pArgsBack, Expr.WScoped spec.nP d ∧ d.looseBVarsBounded 0 = true) ∧
      DenoteMetaSpine m.acval env φ spec.nP pArgsBack pBackAs ∧
      (∀ b ∈ pBackAs, WellDenotedV V σB b) ∧
      pBackAs.map (interp V σB) = pAsBase.map (interp V pfBase.frExt) := by
    have hfrSat : Sat V pfBase.Δ pfBase.frExt := (pfBase.hRDom _ _ pfBase.hFrR).1
    have hpWdFr := (hBaseSat pfBase.frExt hfrSat).1
    have go : ∀ {xs : List (Expr md)} {xAs : List AnnotTerm},
        DenoteMetaSpine m.acval env φ pfBase.ctx.hi xs xAs →
        (∀ x ∈ xs, Rules.Frame pfBase.ctx.hi x) →
        (∀ a ∈ xAs, WellDenotedV V pfBase.frExt a) →
        ∃ yAs : List AnnotTerm,
          (∀ d ∈ xs.map (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets [])),
            Expr.WScoped spec.nP d ∧ d.looseBVarsBounded 0 = true) ∧
          DenoteMetaSpine m.acval env φ spec.nP
            (xs.map (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets []))) yAs ∧
          (∀ b ∈ yAs, WellDenotedV V σB b) ∧
          yAs.map (interp V σB) = xAs.map (interp V pfBase.frExt) := by
      intro xs xAs hsp
      induction hsp with
      | nil =>
        intro _ _
        simp only [List.map_nil]
        exact ⟨[], (fun _ h0 => nomatch h0), DenoteMetaSpine.nil, (fun _ h0 => nomatch h0), rfl⟩
      | cons hx _ ih =>
        intro hfrXs hwdXs
        simp only [List.map_cons]
        obtain ⟨hwsB, hlbB, bA, hbDen, hbWd, hbEq⟩ :=
          hBackPArg _ _ (hfrXs _ (.head _)) hx (hwdXs _ (.head _))
        obtain ⟨yAs, hwsYs, hySp, hyWd, hyEq⟩ :=
          ih (fun x hx' => hfrXs x (.tail _ hx')) (fun a ha => hwdXs a (.tail _ ha))
        refine ⟨bA :: yAs, fun d hd => ?_, DenoteMetaSpine.cons hbDen hySp, fun b hb => ?_, by simp [hbEq, hyEq]⟩
        · rcases List.mem_cons.mp hd with rfl | hd'; exact ⟨hwsB, hlbB⟩; exact hwsYs d hd'
        · rcases List.mem_cons.mp hb with rfl | hb'; exact hbWd; exact hyWd b hb'
    exact go hpSpBase hpFrBase hpWdFr
  obtain ⟨pBackAs, hpBackWsLb, hpBackSp, hpBackWd, hpBackEval⟩ := hpBackSpEx
  -- Build `pfExt : PosFrame A`
  let nG := grpNames.length
  let instTysLifted : List AnnotTerm := (List.range nG).map fun g => (instTysAs.getD g default).liftN g 0
  let ΔExt : List AnnotTerm := instTysLifted.reverse ++ pfBase.Δ
  let RExt : FrameRel V := contExtRel D ψC pAsBase nG idxInD pfBase.R
  let psTrue := pAsBase.map (interp V pfBase.frExt)
  let frExt : Nat → V := contExtFrame D ψC pAsBase nG idxInD pfBase.frExt
    (D.carrier ψC (consList psTrue pfBase.frExt))
  have hSatExt : ∀ σ : Nat → V, Sat V pfBase.Δ σ →
      ∀ Y, InTupleSpace (D.w ψC) D.N (D.idx ψC (consList (pAsBase.map (interp V σ)) σ)) Y →
        Sat V ΔExt (contExtFrame D ψC pAsBase nG idxInD σ Y) := by
    intro σ hσ Y hY
    have go : ∀ m', m' ≤ nG →
        Sat V ((instTysLifted.take m').reverse ++ pfBase.Δ)
          (consList ((List.range m').map fun c' =>
            D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c')) σ) := by
      intro m'; induction m' with
      | zero => intro _; simpa [consList] using hσ
      | succ m' ih =>
        intro hle
        have hprev := ih (by omega)
        have htake : instTysLifted.take (m' + 1) =
            instTysLifted.take m' ++ [(instTysAs.getD m' default).liftN m' 0] := by
          rw [List.take_succ]; simp [instTysLifted, show m' < nG by omega]
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
        simp only [consList]
        refine Sat_cons V hprev ?_
        have hsh : shiftE m' 0 (consList ((List.range m').map fun c' =>
            D.holeVal ψC (consList (pAsBase.map (interp V σ)) σ) Y (idxInD c')) σ) = σ := by
          funext idx; simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]
          rw [consList_get_ge _ σ (idx + m') (by simp)]; simp [Nat.add_sub_cancel]
        rw [interp_liftN, hsh]
        exact (hInstAs m' (by omega)).2.2 σ hσ Y hY
    have hfull := go nG (Nat.le_refl nG)
    rwa [List.take_of_length_le (by simp [instTysLifted])] at hfull
  have hTargetsExt : ∀ r, r < (pfBase.ctx.pushCont cIdxs).totalHoles → ∃ targ targA,
      (recContTargets spec.nP pfBase.ctx.hi pfBase.targets us pArgs grpNames)[r]? = some targ ∧
      (∃ I us' targs, targ = Expr.mkAppN (.const I us') targs ∧
        ∀ t_cls, pushHoleCls pfBase.ctx.totalHoles pfBase.holeCls grpClsRel r t_cls →
          ∃ hc : t_cls < w.g.cls.length, targs.length = (pr.cdOf t_cls hc).ci.nPc) ∧
      Expr.WScoped spec.nP targ ∧ targ.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ spec.nP targ = some targA ∧
      WellDenotedV V σB targA ∧
      interp V σB targA = frExt ((pfBase.ctx.pushCont cIdxs).hi - 1 - (spec.nP + r)) := by
    intro r hr
    rw [PosCtx.totalHoles_pushCont, hcIdxsLen] at hr
    by_cases hrBase : r < pfBase.ctx.totalHoles
    · obtain ⟨targ, targA, hget, ⟨I, us', targs, hShape, hTlen⟩, hws, hlb, hden, hwd, heq⟩ := pfBase.hTargets r hrBase
      refine ⟨targ, targA, ?_, ⟨I, us', targs, hShape, fun t_cls ht => by
        simp only [pushHoleCls, hrBase, ↓reduceIte] at ht; exact hTlen t_cls ht⟩, hws, hlb, hden, hwd, ?_⟩
      · unfold recContTargets
        rw [List.getElem?_append_left (by rw [pfBase.hTargetsLen]; exact hrBase)]
        exact hget
      · have hpos : (pfBase.ctx.pushCont cIdxs).hi - 1 - (spec.nP + r) =
            (pfBase.ctx.hi - 1 - (spec.nP + r)) + nG := by
          rw [PosCtx.hi_pushCont, hcIdxsLen]; have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at *; omega
        rw [hpos]
        unfold frExt contExtFrame
        rw [consList_get_ge _ pfBase.frExt _ (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        exact heq
    · let c' := r - pfBase.ctx.totalHoles
      have hc' : c' < nG := by omega
      obtain ⟨hcD', hEqD'⟩ := hIdxInD c' hc'
      obtain ⟨cvC', capsC', ibs', sM', hfm', hlps', hinst', hstrip', _, _, _⟩ := hMemStep c' hc'
      have hfmD' : env.find? (D.member (idxInD c')) = some (.indInfo cvC' capsC') := by rwa [hEqD']
      let targ := Expr.mkAppN (.const (grpNames.getD c' default) us) pArgsBack
      let targA := AnnotTerm.mkAppN (m.acval (grpNames.getD c' default) ψC) pBackAs
      have hgetTarg : (recContTargets spec.nP pfBase.ctx.hi pfBase.targets us pArgs grpNames)[r]? = some targ := by
        unfold recContTargets
        rw [List.getElem?_append_right (by rw [pfBase.hTargetsLen]; omega), pfBase.hTargetsLen,
          List.getElem?_map, List.getElem?_eq_getElem (show r - pfBase.ctx.totalHoles < grpNames.length from hc')]
        simp only [Option.map_some, targ, pArgsBack, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hc', Option.getD_some, c']
      have hwsTarg : Expr.WScoped spec.nP targ := by
        have go : ∀ {f : Expr md} {xs : List (Expr md)}, Expr.WScoped spec.nP f →
            (∀ x ∈ xs, Expr.WScoped spec.nP x) → Expr.WScoped spec.nP (Expr.mkAppN f xs) := by
          intro f xs hf hxs
          induction xs generalizing f with
          | nil => exact hf
          | cons x xs ih => exact ih (by simp [Expr.WScoped, hf, hxs x (.head _)]) fun y hy => hxs y (.tail _ hy)
        exact go (by simp [Expr.WScoped]) fun d hd => (hpBackWsLb d hd).1
      have hlbTarg : targ.looseBVarsBounded 0 = true := by
        have go : ∀ {f : Expr md} {xs : List (Expr md)}, f.looseBVarsBounded 0 = true →
            (∀ x ∈ xs, x.looseBVarsBounded 0 = true) → (Expr.mkAppN f xs).looseBVarsBounded 0 = true := by
          intro f xs hf hxs
          induction xs generalizing f with
          | nil => exact hf
          | cons x xs ih => exact ih (by simp [Expr.looseBVarsBounded, hf, hxs x (.head _)]) fun y hy => hxs y (.tail _ hy)
        exact go rfl fun d hd => (hpBackWsLb d hd).2
      have hdenTarg : denoteMeta m.acval env φ spec.nP targ = some targA := by
        have hhead : denoteMeta m.acval env φ spec.nP (.const (grpNames.getD c' default) us) =
            some (m.acval (grpNames.getD c' default) ψC) := by
          simp only [denoteMeta, hfm', ConstantInfo.toConstantVal, hlps', husLen, ↓reduceIte, ψC]
        have go : ∀ {f : Expr md} {fa : AnnotTerm} {xs : List (Expr md)} {ys : List AnnotTerm},
            denoteMeta m.acval env φ spec.nP f = some fa → DenoteMetaSpine m.acval env φ spec.nP xs ys →
            denoteMeta m.acval env φ spec.nP (Expr.mkAppN f xs) = some (AnnotTerm.mkAppN fa ys) := by
          intro f fa xs ys hf hsp
          induction hsp generalizing f fa with
          | nil => exact hf
          | cons hx _ ih => exact ih (by rw [denoteMeta_app, hf, hx]; rfl)
        exact go hhead hpBackSp
      -- `WellDenotedV` and value equality with `D.holeVal`
      obtain ⟨cvR, capsR, hfR, hRψ⟩ := hReads (idxInD c') hcD'
      rw [hfmD'] at hfR; cases hfR
      obtain ⟨taR, abR, htaR, htaREq, habRMap, habRPos, habRSyn⟩ := hRψ ψC
      have hpLenC' : pArgs.length = capsC'.nparams := by
        have h1 := (hOwn.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC
        have h2 := (hOwn.capsCtors (idxInD c') hcD' cvC' capsC' hfmD').2.2 ψC
        omega
      obtain ⟨⟨bs0, s0, hsp0⟩, _⟩ := hOwn.formerSort (idxInD c') hcD' cvC' capsC' hfmD'
        lpsC us pArgs (instTys.getD c' default) (cIdxs.getD c' 0) ibs' sM'
        hlps'.symm husLen hpLenC' hinst' hstrip'
      have htaREqMk : taR = mkPisAV abR (.sort (D.w ψC)) := habRSyn _ bs0 s0 hsp0
      have hTaWd : WellDenotedV V σB (mkPisAV abR (.sort (D.w ψC))) :=
        htaREqMk ▸ u.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfmD') ψC taR htaR σB
      have hAcMem : interp V σB (m.acval (grpNames.getD c' default) ψC) ∈ˢ
          interp V σB (mkPisAV abR (.sort (D.w ψC))) := by
        have hnm : (ConstantInfo.indInfo cvC' capsC').name = grpNames.getD c' default := by
          unfold Env.find? at hfm'
          have hBeq : ((ConstantInfo.indInfo cvC' capsC').name == grpNames.getD c' default) = true :=
            List.find?_some (p := fun x : ConstantInfo md => x.name == grpNames.getD c' default) hfm'
          exact eq_of_beq hBeq
        rw [← htaREq σB, ← hnm]
        exact u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfmD') ψC taR htaR σB
      have hFrSat : Sat V pfBase.Δ pfBase.frExt := (pfBase.hRDom _ _ pfBase.hFrR).1
      have hpFitFr : SpineFit pfBase.frExt (D.params ψC) psTrue :=
        spineFit_of_sat_reverse (by
          rw [List.length_map, ← denoteMetaSpine_length_eq hpSpBase, hpLen, ← hnPcEq,
            (hOwn.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC])
          (hBaseSat pfBase.frExt hFrSat).2
      have hInvar := lfp_tail_frame_invar m hReads hCtorReads hClause hDlen hDwid hkPos ψC
        (σ₂ := σB) hpFitFr
      have hpFitSig : SpineFit σB (D.params ψC) psTrue := hInvar.1
      have hpFitPars : SpineFit σB (D.pars (idxInD c') ψC) psTrue :=
        spineFit_of_sat_reverse (by rw [hpFitSig.length_eq, hClause.parsLen (idxInD c') hcD' ψC])
          (hClause.parsSat (idxInD c') hcD' ψC _ (sat_reverse_of_spineFit hpFitSig))
      have habRLen : abR.length = (D.params ψC).length + (D.ids (idxInD c') ψC).length := by
        have h1 := congrArg List.length habRMap
        simp only [List.length_map, List.length_append, hClause.parsLen (idxInD c') hcD' ψC] at h1
        exact h1
      have hpBackLen : pBackAs.length = (D.params ψC).length := by
        have h1 := congrArg List.length hpBackEval
        simp only [List.length_map] at h1
        exact h1.trans (by simpa [psTrue] using hpFitSig.length_eq)
      have hTakeR : (abR.take pBackAs.length).map (·.2.2) = D.pars (idxInD c') ψC := by
        rw [List.map_take, habRMap,
          List.take_append_of_le_length (by rw [hpBackLen, hClause.parsLen (idxInD c') hcD' ψC]; exact Nat.le_refl _),
          List.take_of_length_le (by rw [hpBackLen, hClause.parsLen (idxInD c') hcD' ψC]; exact Nat.le_refl _)]
      have hDropR : (abR.drop pBackAs.length).map (·.2.2) = D.ids (idxInD c') ψC := by
        rw [List.map_drop, habRMap,
          List.drop_append_of_le_length (by rw [hpBackLen, hClause.parsLen (idxInD c') hcD' ψC]; exact Nat.le_refl _)]
        simp [hpBackLen, hClause.parsLen (idxInD c') hcD' ψC]
      have habRSplit : mkPisAV abR (.sort (D.w ψC)) =
          mkPisAV (abR.take pBackAs.length) (mkPisAV (abR.drop pBackAs.length) (.sort (D.w ψC))) := by
        have go : ∀ (xs ys : List (Nat × Nat × AnnotTerm)) (r : AnnotTerm),
            mkPisAV (xs ++ ys) r = mkPisAV xs (mkPisAV ys r) := by
          intro xs ys r; induction xs with | nil => rfl | cons d xs ih => simp [mkPisAV, ih]
        rw [← go, List.take_append_drop]
      have hTargWdMem := wellDenotedV_mkAppN_of_mkPisAV_gen
        (f := m.acval (grpNames.getD c' default) ψC) (args := pBackAs)
        (ab := abR.take pBackAs.length) (B := mkPisAV (abR.drop pBackAs.length) (.sort (D.w ψC)))
        (by rw [List.length_take]; omega)
        (habRSplit ▸ hTaWd)
        ⟨m.acval_wellDenoted _ _ _, u.mp.acval_validV _ _ _⟩
        (by rw [← habRSplit]; exact hAcMem)
        hpBackWd
        (by rw [hTakeR, hpBackEval]; exact hpFitPars)
      refine ⟨targ, targA, hgetTarg, ⟨grpNames.getD c' default, us, pArgsBack, rfl, fun t_cls ht => ?_⟩,
        hwsTarg, hlbTarg, hdenTarg, hTargWdMem.1, ?_⟩
      · simp only [pushHoleCls, hrBase, ↓reduceIte] at ht
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hCls⟩ := hMemStep c' hc'
        obtain ⟨hcT, ci', hci', hind', _⟩ := hCls t_cls ht
        let cdT := pr.cdOf t_cls hcT
        have hciEq : ci' = cdT.ci := Option.some.inj (hci'.symm.trans cdT.hci)
        have hFindEq : env.find? (D.member (idxInD c')) = some (.indInfo cdT.cvC cdT.capsC) := by
          rw [hEqD', ← hind', hciEq]; exact cdT.hFind
        have hpEq1 := (hOwn.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC
        have hpEq2 := (hOwn.capsCtors (idxInD c') hcD' cdT.cvC cdT.capsC hFindEq).2.2 ψC
        exact ⟨hcT, by simp only [pArgsBack, List.length_map, hpLen, ← hnPcEq]; rw [cdT.hNParams]; omega⟩
      have hpos : (pfBase.ctx.pushCont cIdxs).hi - 1 - (spec.nP + r) = nG - 1 - c' := by
        rw [PosCtx.hi_pushCont, hcIdxsLen]; have := pfBase.hCtxNP; dsimp only [PosCtx.hi] at *; omega
      rw [hpos]
      unfold frExt contExtFrame
      rw [consList_range_map_get _ pfBase.frExt nG c' hc']
      have hMemDrop : interp V σB targA ∈ˢ
          interp V (consList psTrue σB) (mkPisAV (abR.drop pBackAs.length) (.sort (D.w ψC))) := by
        have h1 := hTargWdMem.2
        rwa [hpBackEval] at h1
      have hEqHoleSig : interp V σB targA =
          D.holeVal ψC (consList psTrue σB) (D.carrier ψC (consList psTrue σB)) (idxInD c') := by
        unfold LfpDatum.holeVal
        rw [← hDropR]
        refine eq_holeFam_of_mem_mkPisAV (fun d hd => habRPos d (List.mem_of_mem_drop hd)) hMemDrop
          fun is his => ?_
        rw [hDropR] at his
        show is.foldl app (interp V σB targA) = _
        rw [interp_mkAppN_foldl, hpBackEval, ← List.foldl_append, ← hEqD']
        exact hClause.leaf (idxInD c') hcD' ψC σB psTrue is hpFitSig his
      rw [hEqHoleSig, ← (hInvar.2.1 (idxInD c') hcD').2.1]
      unfold LfpDatum.holeVal
      rw [← (hInvar.2.1 (idxInD c') hcD').2.2]
  -- Class alignment `hClassEq` via canonical `LfpDatum` + `recClassMatchJ_interp_eq`!
  have hClassEq : ∀ cL c_cls, cL < grpNames.length → grpClsRel cL c_cls →
      ∃ hc : c_cls < w.g.cls.length,
        let cd := pr.cdOf c_cls hc
        cd.D = D ∧
        cd.mc = idxInD cL ∧
        Level.substFn φ cd.cvC.levelParams cd.ci.lvls = ψC ∧
        cd.dsAs.map (interp V σB) = pAsBase.map (interp V pfBase.frExt) := by
    intro cL c_cls hcL hrel
    obtain ⟨cvCm, capsCm, _, _, hfm, hlpsM, _, _, _, _, hCls⟩ := hMemStep cL hcL
    obtain ⟨hc, ci', hci', hind', hmatch⟩ := hCls c_cls hrel
    let cd := pr.cdOf c_cls hc
    have hciEq : ci' = cd.ci := Option.some.inj (hci'.symm.trans cd.hci)
    subst hciEq
    obtain ⟨hcD, hEqD⟩ := hIdxInD cL hcL
    have hFindEq : env.find? (D.member (idxInD cL)) = some (.indInfo cd.cvC cd.capsC) := by
      rw [hEqD, ← hind']; exact cd.hFind
    have hAllEq : cd.capsC.all = D.names := u.lfpCover.all D hDin (idxInD cL) hcD cd.cvC cd.capsC hFindEq
    have hDeq : cd.D = D := by
      have hC1 := cd.hDCanon; rw [hAllEq] at hC1
      exact Option.some.inj (hC1.symm.trans hDCanon)
    have hmcEq : cd.mc = idxInD cL := by
      have h1 : D.member cd.mc = D.member (idxInD cL) :=
        calc D.member cd.mc = cd.D.member cd.mc := by rw [hDeq]
          _ = cd.ci.ind := cd.hInd
          _ = grpNames.getD cL default := hind'
          _ = D.member (idxInD cL) := hEqD.symm
      have h2 : D.names[cd.mc]'(hDlen.symm ▸ (hDeq ▸ cd.hmc)) = D.names[idxInD cL]'(hDlen.symm ▸ hcD) := by
        simpa [LfpDatum.member, hDlen.symm ▸ (hDeq ▸ cd.hmc), hDlen.symm ▸ hcD] using h1
      exact nodup_getElem_inj hDnd _ _ h2
    have hcvEq : cd.cvC = cvCm := by
      have h1 : env.find? (grpNames.getD cL default) = some (.indInfo cd.cvC cd.capsC) := by
        rw [← hind']; exact cd.hFind
      rw [hfm] at h1; cases h1; rfl
    obtain ⟨hlvlsEv, hdsEv⟩ := recClassMatchJ_interp_eq u h φ rb hmatch hpFit cd.hDsSp hpBackSp
      (cd.hDsFit ρ pVals hpFit).1 hpBackWd
    have hψEq : Level.substFn φ cd.cvC.levelParams cd.ci.lvls = ψC := by
      rw [hcvEq, hlpsM]
      exact level_substFn_eq_of_map_eval φ lpsC hlvlsEv
    exact ⟨hc, hDeq, hmcEq, hψEq, hdsEv.trans hpBackEval⟩
  let pfExt : PosFrame A := {
    ctx := pfBase.ctx.pushCont cIdxs
    targets := recContTargets spec.nP pfBase.ctx.hi pfBase.targets us pArgs grpNames
    holeCls := pushHoleCls pfBase.ctx.totalHoles pfBase.holeCls grpClsRel
    Δ := ΔExt
    R := RExt
    frExt := frExt
    hCtxNP := pfBase.hCtxNP
    hCtxNames := pfBase.hCtxNames
    hCtxNIdxs := pfBase.hCtxNIdxs
    hCtxSort := pfBase.hCtxSort
    hHiGe := by rw [PosCtx.hi_pushCont]; have := pfBase.hHiGe; omega
    hΔLen := by simp [ΔExt, instTysLifted, pfBase.hΔLen, PosCtx.hi_pushCont, hcIdxsLen, nG]; omega
    hΔDropRoot := by
      have hdiff : (pfBase.ctx.pushCont cIdxs).hi - spec.posCtx.hi = nG + (pfBase.ctx.hi - spec.posCtx.hi) := by
        rw [PosCtx.hi_pushCont, hcIdxsLen]; have := pfBase.hHiGe; omega
      rw [hdiff]
      unfold ΔExt
      rw [List.drop_append, List.drop_of_length_le (by simp [instTysLifted])]
      simp only [instTysLifted, List.nil_append, List.length_reverse, List.length_map,
        List.length_range, Nat.add_sub_cancel_left]
      exact pfBase.hΔDropRoot
    hHoleArCls := fun r t_cls hr ht => by
      rw [PosCtx.totalHoles_pushCont, hcIdxsLen] at hr
      by_cases hrBase : r < pfBase.ctx.totalHoles
      · simp only [pushHoleCls, hrBase, ↓reduceIte] at ht
        obtain ⟨hc, har⟩ := pfBase.hHoleArCls r t_cls hrBase ht
        exact ⟨hc, by rw [PosCtx.holeAr_pushCont_lt pfBase.ctx cIdxs hrBase]; exact har⟩
      · simp only [pushHoleCls, hrBase, ↓reduceIte] at ht
        let c' := r - pfBase.ctx.totalHoles
        have hc' : c' < nG := by omega
        obtain ⟨hcT, hDeq, hmcEq, hψEq, _⟩ := hClassEq c' t_cls hc' ht
        have hGe : spec.members.length ≤ t_cls := Classical.byContradiction fun hlt => by
          have htk : t_cls < spec.members.length := Nat.lt_of_not_ge hlt
          have hRootD : (pr.cdOf t_cls hcT).D = rb.D₀ := ((pr.cdOf t_cls hcT).hRoot htk).1
          have hD0 : D = rb.D₀ := hDeq.symm.trans hRootD
          have hCin : C ∈ spec.memberNames := by
            rw [← rb.hNames, ← hD0, ← hmemC]
            unfold LfpDatum.member
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hDlen.symm ▸ hmmC), Option.getD_some]
            exact List.getElem_mem (hDlen.symm ▸ hmmC)
          have hCont : spec.memberNames.contains C = true := List.contains_iff_mem.mpr hCin
          rw [hNotMem] at hCont; exact nomatch hCont
        have hAuxIdx := ((pr.cdOf t_cls hcT).hAux hGe).1
        refine ⟨hcT, ?_⟩
        rw [show r = pfBase.ctx.totalHoles + c' by omega, PosCtx.holeAr_pushCont_add,
          (hMemFacts c' hc').2.1, hAuxIdx, hDeq, hmcEq, hψEq]
    hRSymm := contExtRel_symm pfBase.hRSymm
    hRRefl := by
      rintro _ _ ⟨σ, σ', Y, _, hR, hY, _, rfl, rfl⟩
      exact ⟨σ, σ, Y, Y, pfBase.hRRefl σ σ' hR, hY, hY, rfl, rfl⟩
    hRAg := by
      simpa only [RExt, nG, ← hcIdxsLen] using contExtRel_agreesOff (ctxBase := pfBase.ctx) (cIdxs := cIdxs) pfBase.hRAg
    hRRich := fun hw₀ => by
      simpa only [RExt, nG, ← hcIdxsLen] using contExtRel_richOn (ctxBase := pfBase.ctx) (cIdxs := cIdxs)
        (hDw.symm ▸ hw₀) pfBase.hRRefl hTeleEq (pfBase.hRRich hw₀) fun c' hc' =>
          ⟨hDwid.symm ▸ (hIdxInD c' (hcIdxsLen ▸ hc')).1, (hMemFacts c' (hcIdxsLen ▸ hc')).2.1⟩
    hRDom := by
      rintro _ _ ⟨σ, σ', Y, Y', hR, hY, hY', rfl, rfl⟩
      exact ⟨hSatExt σ (pfBase.hRDom σ σ' hR).1 Y hY, hSatExt σ' (pfBase.hRDom σ σ' hR).2 Y' hY'⟩
    hFrR := ⟨pfBase.frExt, pfBase.frExt, _, _, pfBase.hFrR, lfpTuple_mem _ _ _ _, lfpTuple_mem _ _ _ _, rfl, rfl⟩
    hFrLow := fun j hj => by
      have hpos : (pfBase.ctx.pushCont cIdxs).hi - 1 - j = (pfBase.ctx.hi - 1 - j) + nG := by
        rw [PosCtx.hi_pushCont, hcIdxsLen]; have := pfBase.hHiGe
        have hposHi : spec.posCtx.hi = spec.nP + spec.members.length := by
          simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames]
        omega
      rw [hpos]
      unfold frExt contExtFrame
      rw [consList_get_ge _ pfBase.frExt _ (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
      exact pfBase.hFrLow j hj
    hTargetsLen := by
      simp [recContTargets, pfBase.hTargetsLen, PosCtx.totalHoles_pushCont, hcIdxsLen]
    hTargets := hTargetsExt
  }
  exact ⟨{
    lpsC := lpsC, nPc := nPc, us := us, pArgs := pArgs, grpNames := grpNames,
    cIdxs := cIdxs, instTys := instTys, grpClsRel := grpClsRel,
    D := D, hDCanon := hDCanon, hDin := hDin, hClause := hClause, hStored := hStored,
    hReads := hReads, hCtorReads := hCtorReads, hOwn := hOwn, hDnd := hDnd, hDlen := hDlen,
    hDwid := hDwid, hkPos := hkPos, hGrpNodup := hnd, hGrpIffD := hGrpIffD,
    hGrpLen := hGrpLen, hCIdxsLen := hcIdxsLen, hInstTysLen := hinstLen, hUsLen := husLen,
    hPLen := hpLen, hParamsLen := ((hOwn.capsCtors mmC hmmC cvC capsC (hmemC.symm ▸ hfC)).2.2 ψC).trans hnPcEq,
    hDw := hDw, idxInD := idxInD, idxInGrp := idxInGrp, hIdxInD := hIdxInD,
    hIdxInGrp := hIdxInGrp, hIdxInvL := hIdxInvL, hIdxInvR := hIdxInvR,
    hCIdxsEq := fun cL hcL => (hMemFacts cL hcL).2.1,
    pAsBase := pAsBase, hpSpBase := hpSpBase, hpFrBase := hpFrBase, hpCPBase := hpCPBase,
    hBaseSat := hBaseSat, instTysAs := instTysAs, hInstAsLen := hInstAsLen,
    hInstFr := fun cL hcL => (hMemFacts cL hcL).2.2.1,
    hInstCP := fun cL hcL => (hMemFacts cL hcL).2.2.2.1,
    hInstAs := hInstAs, hTeleEq := hTeleEq, pfExt := pfExt,
    hPfExtCtx := rfl, hPfExtTargets := rfl, hPfExtHoleCls := rfl,
    hPfExtΔ := rfl, hPfExtR := rfl, hPfExtFr := rfl, hClassEq := hClassEq
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 5.2B.3: Resolved per-field call specs and `RecFieldK53J` / `ExprEqPW` alignment -/

/-- Resolved call target for one field `i` of a positivity-walked constructor. -/
private inductive FieldCall where
  | none : FieldCall
  | hole (hIdx : Nat) (tl : Nat) (xBs : List (Nat × Nat × AnnotTerm)) (iAs : List AnnotTerm) : FieldCall
  | cont (childId : Nat) (cC : Nat) (tl : Nat) (xBs : List (Nat × Nat × AnnotTerm))
      (pAs iAs : List AnnotTerm) : FieldCall

/-- Helper: peeling `tl` Π-binders via `openPisAtFvars` matches `denoteMeta` `mkPisAV` and
`NoBVar` on hole-free binder domains and index arguments. -/
private theorem openPisAtFvars_back_rfs_match {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {pf : PosFrame A}
    {c j : Nat} (cd : ClassDatum u h φ rb c) (ctd : CtorDatum u h φ rb cd j)
    {i t_cls tl : Nat} (hi : i < ctd.x.nF)
    (cdT : ClassDatum u h φ rb t_cls) (rfs : RecFieldSem u h φ rb cd ctd i t_cls tl cdT)
    {nf : Expr md} {xBs : List (Nat × Nat × AnnotTerm)} {iArgs : List (Expr md)}
    {iAs : List AnnotTerm} {xsNf : List (Expr md)} {leafNf : Expr md}
    (hwsNf : Expr.WScoped (pf.ctx.hi + i) nf)
    (hopNf : openPisAtFvars tl nf (pf.ctx.hi + i) = some (xsNf, leafNf))
    (hxBsLen : xBs.length = tl)
    (hxDomDen : ∀ q fv p, xsNf[q]? = some fv → xBs[q]? = some p →
      denoteMeta u.mp.base2.acval env φ (pf.ctx.hi + i + q) fv.fvarTypeD = some p.2.2)
    (hiArgsSp : DenoteMetaSpine u.mp.base2.acval env φ (pf.ctx.hi + i + tl) iArgs iAs)
    (hiArgsWs : ∀ a ∈ iArgs, Expr.WScoped (pf.ctx.hi + i + tl) a)
    (hiArgsLen : iArgs.length = cdT.ci.nIdx)
    -- Either `nfBack` is `ExprEqPW` to `ctd.ws.getD i default` (root), OR `RecFieldK53J` holds (container)
    (hLeafHead : (∃ hIdx hty, hIdx < pf.ctx.totalHoles ∧ leafNf = Expr.mkAppN (.fvar (spec.nP + hIdx) hty) iArgs ∧
        (pf.targets.getD hIdx default).getAppArgs.length = cdT.ci.nPc ∧
        ∀ f a, (pf.targets.getD hIdx default).getAppFn ≠ .app f a) ∨
      (∃ C us pArgs, leafNf = Expr.mkAppN (.const C us) (pArgs ++ iArgs) ∧ pArgs.length = cdT.ci.nPc))
    (hMatch : let nfBack := uReplaceFVars (recNfBackMap spec.nP pf.ctx.hi pf.targets ctd.dfvs) nf
      ExprEqPW nfBack (ctd.ws.getD i default) ∨
      RecFieldK53J (rulesJW (md := md)) env spec w.memberSynTys w.g.params cdT.ci tl
        (ctd.ws.getD i default) nfBack)
    {fs : List V} (hfsLen : fs.length = ctd.x.nF) :
    (∀ xs : List V,
      SpineFit (consList (fs.take i) pf.frExt) (xBs.map (·.2.2)) xs ↔
        SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) ∧
    (∀ xs : List V, xs.length = tl →
      iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt))) =
        rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ))))) := by
  let m := u.mp.base2
  let σB := consList pVals ρ
  have hHiGeP : spec.nP ≤ pf.ctx.hi := by
    have h1 := pf.hHiGe
    have h2 : spec.nP ≤ spec.posCtx.hi := by simp [UniformBlockSpec.posCtx, PosCtx.hi]
    omega
  have hxsNfLen : xsNf.length = tl := openPisAtFvars_length hopNf
  have hxs0Len : rfs.xs0.length = tl := rfs.hXsLen
  have hdfvsLen : ctd.dfvs.length = ctd.x.nF := openPisAtFvars_length ctd.hopD
  -- Rewrite `recNfBackMap ... ctd.dfvs` to `ctd.dfvs.take i` on `nf` (since `WScoped (pf.ctx.hi + i) nf`)
  let fBase := recNfBackMap spec.nP pf.ctx.hi pf.targets (ctd.dfvs.take i)
  have hfBaseEq : uReplaceFVars fBase nf =
      uReplaceFVars (recNfBackMap spec.nP pf.ctx.hi pf.targets ctd.dfvs) nf := by
    refine uReplaceFVars_eq_of_eq_on (M := pf.ctx.hi + i) (fun idx hidx => ?_) (fvarLeaves_lt_of_wscoped hwsNf)
    by_cases h1 : idx < spec.nP
    · simp [fBase, recNfBackMap, h1]
    · by_cases h2 : idx < pf.ctx.hi
      · simp [fBase, recNfBackMap, h1, h2]
      · simp only [fBase, recNfBackMap, h1, h2, ↓reduceIte]
        exact List.getElem?_take_of_lt (by omega)
  have hfBaseProp : ∀ idx r, fBase idx = some r → r.looseBVarsBounded 0 = true ∧
      ∀ dom body bm, r ≠ .forallE dom body bm := by
    intro idx r hfi
    simp only [fBase, recNfBackMap] at hfi
    split at hfi
    · exact nomatch hfi
    · split at hfi
      · rename_i h1 h2
        have hr : idx - spec.nP < pf.ctx.totalHoles := by
          have := pf.hCtxNP; dsimp only [PosCtx.hi] at h2; omega
        have hSpec := (pf.hTargets (idx - spec.nP) hr).choose_spec.choose_spec
        obtain rfl := Option.some.inj (hfi.symm.trans hSpec.1)
        obtain ⟨I, us', targs, hShape, _⟩ := hSpec.2.1
        refine ⟨hSpec.2.2.2.1, fun dom body bm heq => ?_⟩
        have hne : ∀ (hd : Expr md) (xs : List (Expr md)), (∀ d b m0, hd ≠ .forallE d b m0) →
            Expr.mkAppN hd xs ≠ .forallE dom body bm := by
          intro hd xs; induction xs generalizing hd with
          | nil => intro h0; exact h0 dom body bm
          | cons _ xs ih => intro _; exact ih _ (fun _ _ _ h0 => nomatch h0)
        exact hne (.const I us') targs (fun _ _ _ h0 => nomatch h0) (hShape.symm.trans heq)
      · rename_i h1 h2
        have hget : ctd.dfvs[idx - pf.ctx.hi]? = some r := by
          have hlt := (List.getElem?_eq_some_iff.mp hfi).1
          rw [List.length_take] at hlt
          rwa [List.getElem?_take_of_lt (by omega)] at hfi
        obtain ⟨dom, rfl⟩ := openPisAtFvars_getElem? ctd.hopD hget
        exact ⟨rfl, fun _ _ _ h0 => nomatch h0⟩
  -- Both `ExprEqPW` (root) and `RecFieldK53J` (container) yield `ExprEqPW` on every binder domain
  -- `q < tl` and every index arg `q < cdT.ci.nIdx`!
  let fAt : Nat → Nat → Option (Expr md) := fun q idx =>
    if idx < pf.ctx.hi + i then fBase idx else (rfs.xs0.take q)[idx - (pf.ctx.hi + i)]?
  have hBothEq :
      (∀ q, q < tl →
        ExprEqPW (uReplaceFVars (fAt q) (xsNf.getD q default).fvarTypeD)
          (rfs.xs0.getD q default).fvarTypeD) ∧
      (∀ q, q < cdT.ci.nIdx →
        ExprEqPW (uReplaceFVars (fAt tl) (iArgs.getD q default))
          (rfs.leaf0.getAppArgs.getD (cdT.ci.nPc + q) default)) := by
    have hLeafArgs : ∀ (g : Nat → Option (Expr md)),
        (∀ idx, idx < pf.ctx.hi → g idx = fBase idx) →
        (uReplaceFVars g leafNf).getAppArgs.length = cdT.ci.nPc + cdT.ci.nIdx ∧
        ∀ q, q < cdT.ci.nIdx →
          (uReplaceFVars g leafNf).getAppArgs.getD (cdT.ci.nPc + q) default =
            uReplaceFVars g (iArgs.getD q default) := by
      intro g hgBase
      rcases hLeafHead with ⟨hIdx, hty, hhLt, rfl, hTargLen, hTargNeApp⟩ | ⟨C, us', pArgs', rfl, hpLen'⟩
      · have hhiLt : spec.nP + hIdx < pf.ctx.hi := by
          have := pf.hCtxNP; dsimp only [PosCtx.hi] at *; omega
        have hgHole : g (spec.nP + hIdx) = some (pf.targets.getD hIdx default) := by
          rw [hgBase _ hhiLt]
          obtain ⟨targ, _, hget, _⟩ := pf.hTargets hIdx hhLt
          have hgetD : pf.targets.getD hIdx default = targ := by
            rw [List.getD_eq_getElem?_getD, hget]; rfl
          rw [hgetD]; unfold fBase recNfBackMap
          simp only [hhiLt, show ¬ spec.nP + hIdx < spec.nP by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, hget]
        rw [uReplaceFVars_mkAppN]
        have hHeadEq : uReplaceFVars g (.fvar (spec.nP + hIdx) hty) = pf.targets.getD hIdx default := by
          simp [uReplaceFVars, hgHole]
        rw [hHeadEq]
        have hTargSplit := expr_eq_mkAppN_getAppFn_getAppArgs (pf.targets.getD hIdx default)
        have hCombine : Expr.mkAppN (pf.targets.getD hIdx default) (iArgs.map (uReplaceFVars g)) =
            Expr.mkAppN (pf.targets.getD hIdx default).getAppFn
              ((pf.targets.getD hIdx default).getAppArgs ++ iArgs.map (uReplaceFVars g)) := by
          have go : ∀ (fn : Expr md) (as bs : List (Expr md)),
              Expr.mkAppN (Expr.mkAppN fn as) bs = Expr.mkAppN fn (as ++ bs) := by
            intro fn as bs; induction as generalizing fn with
            | nil => rfl
            | cons a as ih => exact ih (.app fn a)
          rw [← go, ← hTargSplit]
        rw [hCombine, getAppArgs_mkAppN_of_ne_app hTargNeApp]
        refine ⟨by rw [List.length_append, List.length_map, hTargLen, hiArgsLen], fun q hq => ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hTargLen,
          Nat.add_sub_cancel_left, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : q < iArgs.length)]
        simp [List.getD_eq_getElem?_getD, show q < iArgs.length by omega]
      · rw [uReplaceFVars_mkAppN]
        have hHeadEq : uReplaceFVars g (.const C us') = .const C us' := rfl
        rw [hHeadEq, getAppArgs_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]
        refine ⟨by simp [hpLen', hiArgsLen], fun q hq => ?_⟩
        rw [List.map_append, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [hpLen']), List.length_map, hpLen',
          Nat.add_sub_cancel_left, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : q < iArgs.length)]
        simp [List.getD_eq_getElem?_getD, show q < iArgs.length by omega]
    rcases hMatch with hEqPW | hK53
    · rw [← hfBaseEq] at hEqPW
      obtain ⟨xsNf', leafNf', hopNf', _, hLeafEq, hDomsEq⟩ :=
        openPisAtFvars_uReplaceFVars_exprEqPW tl hfBaseProp hwsNf hEqPW rfs.hOpen
      have hpair := Option.some.inj (hopNf.symm.trans hopNf')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hLeafArgsEq : ∀ q, q < cdT.ci.nIdx →
          ExprEqPW ((uReplaceFVars (fAt tl) leafNf).getAppArgs.getD (cdT.ci.nPc + q) default)
            (rfs.leaf0.getAppArgs.getD (cdT.ci.nPc + q) default) := by
        have hftEq : (fun idx => if idx < pf.ctx.hi + i then fBase idx else rfs.xs0[idx - (pf.ctx.hi + i)]?) = fAt tl := by
          funext idx; dsimp only [fAt]; rw [List.take_of_length_le (by omega : rfs.xs0.length ≤ tl)]
        rw [hftEq] at hLeafEq
        have hAllArgs := hLeafEq.getAppFn_getAppArgs.2
        have hLenW := (hLeafArgs (fAt tl) (fun idx hidx => by simp [fAt, show idx < pf.ctx.hi + i by omega])).1
        intro q hq
        have hgetW : (uReplaceFVars (fAt tl) leafNf).getAppArgs[cdT.ci.nPc + q]? =
            some ((uReplaceFVars (fAt tl) leafNf).getAppArgs.getD (cdT.ci.nPc + q) default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hget0 : rfs.leaf0.getAppArgs[cdT.ci.nPc + q]? =
            some (rfs.leaf0.getAppArgs.getD (cdT.ci.nPc + q) default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : cdT.ci.nPc + q < rfs.leaf0.getAppArgs.length)]; rfl
        exact hAllArgs.2 (cdT.ci.nPc + q) _ _ hgetW hget0
      refine ⟨hDomsEq, fun q hq => ?_⟩
      rw [← (hLeafArgs (fAt tl) (fun idx hidx => by simp [fAt, show idx < pf.ctx.hi + i by omega])).2 q hq]
      exact hLeafArgsEq q hq
    · obtain ⟨_, teleRef, leafRef, teleW, leafW, _, _, hstRef, hstW, _, hTeleEq, _, _, _, _, hIdxEq, _⟩ := hK53
      rw [← hfBaseEq] at hstW
      obtain ⟨xsW, leafWOp, hopW⟩ := openPisAtFvars_exists_of_stripPis (d := spec.nP + i) hstW
      have hxsWLen : xsW.length = tl := openPisAtFvars_length hopW
      obtain ⟨hWdoms, hWbody⟩ := openPisAtFvars_stripPis_instList hstW hopW
      obtain ⟨hRdoms, hRbody⟩ := openPisAtFvars_stripPis_instList hstRef rfs.hOpen
      obtain ⟨xsNf', leafNf', hopNf', _, hLeafNfEq, hDomNfEq⟩ :=
        openPisAtFvars_uReplaceFVars_exprEqPW tl hfBaseProp hwsNf (ExprEqPW.refl _) hopW
      have hpair := Option.some.inj (hopNf.symm.trans hopNf')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hXsW_R_eq : ∀ q, q < tl → ExprEqPW (xsW.getD q default) (rfs.xs0.getD q default) := by
        intro q hq
        have h1 : xsW[q]? = some (xsW.getD q default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have h2 : rfs.xs0[q]? = some (rfs.xs0.getD q default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        obtain ⟨d1, hd1⟩ := openPisAtFvars_getElem? hopW h1
        obtain ⟨d2, hd2⟩ := openPisAtFvars_getElem? rfs.hOpen h2
        rw [hd1, hd2]; exact rfl
      have hteleRefLen : teleRef.length = tl := by
        have h1 : ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {res : Expr md},
            e.stripPis n = some (bs, res) → bs.length = n := by
          intro n; induction n with
          | zero => intro e bs res hs; simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, _⟩ := hs; rfl
          | succ n ih =>
            intro e bs res hs
            cases e with
            | forallE _ _ _ =>
              simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
              obtain ⟨⟨bs0, res0⟩, hs0, heq⟩ := hs
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              simp [ih hs0]
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              simp [Ix.Kernel.Expr.stripPis] at hs
        exact h1 hstRef
      have hteleWLen : teleW.length = tl := by
        have h1 : ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {res : Expr md},
            e.stripPis n = some (bs, res) → bs.length = n := by
          intro n; induction n with
          | zero => intro e bs res hs; simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, _⟩ := hs; rfl
          | succ n ih =>
            intro e bs res hs
            cases e with
            | forallE _ _ _ =>
              simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
              obtain ⟨⟨bs0, res0⟩, hs0, heq⟩ := hs
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              simp [ih hs0]
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              simp [Ix.Kernel.Expr.stripPis] at hs
        exact h1 hstW
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · have hwsQ := openPisAtFvars_typeWScoped tl hopNf hwsNf q (xsNf.getD q default) (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hxsNfLen.symm ▸ hq)]; rfl)
        have hfSwap : ExprEqPW (uReplaceFVars (fAt q) (xsNf.getD q default).fvarTypeD)
            (uReplaceFVars (fun idx => if idx < pf.ctx.hi + i then fBase idx else (xsW.take q)[idx - (pf.ctx.hi + i)]?)
              (xsNf.getD q default).fvarTypeD) := by
          refine uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hwsQ) fun idx hidx => ?_
          by_cases h1 : idx < pf.ctx.hi + i
          · simp [fAt, h1]; exact ExprEqPW.refl _
          · simp only [fAt, h1, ↓reduceIte,
              List.getElem?_take_of_lt (by omega : idx - (pf.ctx.hi + i) < q),
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < rfs.xs0.length),
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < xsW.length),
              Option.getD_some]
            have h0 := (hXsW_R_eq (idx - (pf.ctx.hi + i)) (by omega)).symm
            simpa only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < rfs.xs0.length),
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < xsW.length),
              Option.getD_some] using h0
        have hStep1 := hfSwap.trans (hDomNfEq q hq)
        have hWty : (xsW.getD q default).fvarTypeD = instList (xsW.take q) (teleW.getD q default).1 := by
          have h1 := hWdoms q (xsW.getD q default) (teleW.getD q default)
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < teleW.length)]; rfl)
          exact h1
        have hRty : (rfs.xs0.getD q default).fvarTypeD = instList (rfs.xs0.take q) (teleRef.getD q default).1 := by
          have h1 := hRdoms q (rfs.xs0.getD q default) (teleRef.getD q default)
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < teleRef.length)]; rfl)
          exact h1
        rw [hWty] at hStep1; rw [hRty]
        refine hStep1.trans (instList_exprEqPW (by simp [hxsWLen, hxs0Len]) (fun s v₁ v₂ hv₁ hv₂ => ?_) (hTeleEq q (by omega)).1)
        have hsLt : s < q := by
          have := (List.getElem?_eq_some_iff.mp hv₁).1
          rw [List.length_take] at this; omega
        rw [List.getElem?_take_of_lt hsLt] at hv₁ hv₂
        have h1 : v₁ = xsW.getD s default := by rw [List.getD_eq_getElem?_getD, hv₁]; rfl
        have h2 : v₂ = rfs.xs0.getD s default := by rw [List.getD_eq_getElem?_getD, hv₂]; rfl
        rw [h1, h2]; exact hXsW_R_eq s (by omega)
      · have hwsLeaf := (openPisAtFvars_WScoped hopNf hwsNf).2
        have hfSwap : ExprEqPW (uReplaceFVars (fAt tl) leafNf)
            (uReplaceFVars (fun idx => if idx < pf.ctx.hi + i then fBase idx else xsW[idx - (pf.ctx.hi + i)]?) leafNf) := by
          refine uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hwsLeaf) fun idx hidx => ?_
          by_cases h1 : idx < pf.ctx.hi + i
          · simp [fAt, h1]; exact ExprEqPW.refl _
          · simp only [fAt, h1, ↓reduceIte,
              List.getElem?_take_of_lt (by omega : idx - (pf.ctx.hi + i) < tl),
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < rfs.xs0.length),
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < xsW.length),
              Option.getD_some]
            have h0 := (hXsW_R_eq (idx - (pf.ctx.hi + i)) (by omega)).symm
            simpa only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < rfs.xs0.length),
              List.getElem?_eq_getElem (by omega : idx - (pf.ctx.hi + i) < xsW.length),
              Option.getD_some] using h0
        have hLeafAll : ExprEqPW (uReplaceFVars (fAt tl) leafNf) leafWOp := hfSwap.trans hLeafNfEq
        have hArgsW := hLeafAll.getAppFn_getAppArgs.2
        have hLenL := (hLeafArgs (fAt tl) (fun idx hidx => by simp [fAt, show idx < pf.ctx.hi + i by omega])).1
        have hWargEq : ExprEqPW (uReplaceFVars (fAt tl) (iArgs.getD q default))
            (leafWOp.getAppArgs.getD (cdT.ci.nPc + q) default) := by
          rw [← (hLeafArgs (fAt tl) (fun idx hidx => by simp [fAt, show idx < pf.ctx.hi + i by omega])).2 q hq]
          exact hArgsW.2 (cdT.ci.nPc + q) _ _
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
            (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : cdT.ci.nPc + q < leafWOp.getAppArgs.length)]; rfl)
        have hWOpArgs : leafWOp.getAppArgs = leafW.getAppArgs.map (instList xsW) := by
          have hfnNe : ∀ f a, (instList xsW leafW.getAppFn) ≠ .app f a := by
            cases hlf : leafW.getAppFn with
            | app _ _ => exact absurd hlf (getAppFn_ne_app leafW _ _)
            | const _ _ => intro _ _ h0; rw [instList_const] at h0; exact nomatch h0
            | bvar k =>
              rcases instList_fvar_of_fvars (fun v hv => by
                obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hv
                obtain ⟨dom, hdom⟩ := openPisAtFvars_getElem? hopW (List.getElem?_eq_getElem hs)
                exact ⟨_, dom, hdom⟩) k with ⟨_, _, h1⟩ | ⟨_, h1⟩
              · rw [h1]; intro _ _ h0; exact nomatch h0
              · rw [h1]; intro _ _ h0; exact nomatch h0
            | fvar _ _ => rw [instList_of_lb0 _ rfl]; intro _ _ h0; exact nomatch h0
            | sort _ => rw [instList_of_lb0 _ rfl]; intro _ _ h0; exact nomatch h0
            | lit _ => rw [instList_of_lb0 _ rfl]; intro _ _ h0; exact nomatch h0
            | lam _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) t b m0, ∃ t' b', instList vs (.lam t b m0) = .lam t' b' m0 := by
                intro vs; induction vs with
                | nil => intro t b m0; exact ⟨t, b, rfl⟩
                | cons v vs ih => intro t b m0; simpa [instList, Expr.instantiate1] using ih _ _ m0
              obtain ⟨_, _, h1⟩ := this xsW _ _ _; rw [h1] at h0; exact nomatch h0
            | forallE _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) t b m0, ∃ t' b', instList vs (.forallE t b m0) = .forallE t' b' m0 := by
                intro vs; induction vs with
                | nil => intro t b m0; exact ⟨t, b, rfl⟩
                | cons v vs ih => intro t b m0; simpa [instList, Expr.instantiate1] using ih _ _ m0
              obtain ⟨_, _, h1⟩ := this xsW _ _ _; rw [h1] at h0; exact nomatch h0
            | letE _ _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) t v0 b m0, ∃ t' v' b', instList vs (.letE t v0 b m0) = .letE t' v' b' m0 := by
                intro vs; induction vs with
                | nil => intro t v0 b m0; exact ⟨t, v0, b, rfl⟩
                | cons v vs ih => intro t v0 b m0; simpa [instList, Expr.instantiate1] using ih _ _ _ m0
              obtain ⟨_, _, _, h1⟩ := this xsW _ _ _ _; rw [h1] at h0; exact nomatch h0
            | proj _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) s k0 e0, ∃ e', instList vs (.proj s k0 e0) = .proj s k0 e' := by
                intro vs; induction vs with
                | nil => intro s k0 e0; exact ⟨e0, rfl⟩
                | cons v vs ih => intro s k0 e0; simpa [instList, Expr.instantiate1] using ih _ _ _
              obtain ⟨_, h1⟩ := this xsW _ _ _; rw [h1] at h0; exact nomatch h0
          have h1 : leafWOp = Expr.mkAppN (instList xsW leafW.getAppFn) (leafW.getAppArgs.map (instList xsW)) := by
            rw [hWbody, ← instList_mkAppN, ← expr_eq_mkAppN_getAppFn_getAppArgs leafW]
          rw [h1, getAppArgs_mkAppN_of_ne_app hfnNe]
        have hROpArgs : rfs.leaf0.getAppArgs = leafRef.getAppArgs.map (instList rfs.xs0) := by
          have hfnNe : ∀ f a, (instList rfs.xs0 leafRef.getAppFn) ≠ .app f a := by
            cases hlf : leafRef.getAppFn with
            | app _ _ => exact absurd hlf (getAppFn_ne_app leafRef _ _)
            | const _ _ => intro _ _ h0; rw [instList_const] at h0; exact nomatch h0
            | bvar k =>
              rcases instList_fvar_of_fvars (fun v hv => by
                obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hv
                obtain ⟨dom, hdom⟩ := openPisAtFvars_getElem? rfs.hOpen (List.getElem?_eq_getElem hs)
                exact ⟨_, dom, hdom⟩) k with ⟨_, _, h1⟩ | ⟨_, h1⟩
              · rw [h1]; intro _ _ h0; exact nomatch h0
              · rw [h1]; intro _ _ h0; exact nomatch h0
            | fvar _ _ => rw [instList_of_lb0 _ rfl]; intro _ _ h0; exact nomatch h0
            | sort _ => rw [instList_of_lb0 _ rfl]; intro _ _ h0; exact nomatch h0
            | lit _ => rw [instList_of_lb0 _ rfl]; intro _ _ h0; exact nomatch h0
            | lam _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) t b m0, ∃ t' b', instList vs (.lam t b m0) = .lam t' b' m0 := by
                intro vs; induction vs with
                | nil => intro t b m0; exact ⟨t, b, rfl⟩
                | cons v vs ih => intro t b m0; simpa [instList, Expr.instantiate1] using ih _ _ m0
              obtain ⟨_, _, h1⟩ := this rfs.xs0 _ _ _; rw [h1] at h0; exact nomatch h0
            | forallE _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) t b m0, ∃ t' b', instList vs (.forallE t b m0) = .forallE t' b' m0 := by
                intro vs; induction vs with
                | nil => intro t b m0; exact ⟨t, b, rfl⟩
                | cons v vs ih => intro t b m0; simpa [instList, Expr.instantiate1] using ih _ _ m0
              obtain ⟨_, _, h1⟩ := this rfs.xs0 _ _ _; rw [h1] at h0; exact nomatch h0
            | letE _ _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) t v0 b m0, ∃ t' v' b', instList vs (.letE t v0 b m0) = .letE t' v' b' m0 := by
                intro vs; induction vs with
                | nil => intro t v0 b m0; exact ⟨t, v0, b, rfl⟩
                | cons v vs ih => intro t v0 b m0; simpa [instList, Expr.instantiate1] using ih _ _ _ m0
              obtain ⟨_, _, _, h1⟩ := this rfs.xs0 _ _ _ _; rw [h1] at h0; exact nomatch h0
            | proj _ _ _ =>
              intro _ _ h0
              have : ∀ (vs : List (Expr md)) s k0 e0, ∃ e', instList vs (.proj s k0 e0) = .proj s k0 e' := by
                intro vs; induction vs with
                | nil => intro s k0 e0; exact ⟨e0, rfl⟩
                | cons v vs ih => intro s k0 e0; simpa [instList, Expr.instantiate1] using ih _ _ _
              obtain ⟨_, h1⟩ := this rfs.xs0 _ _ _; rw [h1] at h0; exact nomatch h0
          have h1 : rfs.leaf0 = Expr.mkAppN (instList rfs.xs0 leafRef.getAppFn) (leafRef.getAppArgs.map (instList rfs.xs0)) := by
            rw [hRbody, ← instList_mkAppN, ← expr_eq_mkAppN_getAppFn_getAppArgs leafRef]
          rw [h1, getAppArgs_mkAppN_of_ne_app hfnNe]
        have hWGet : leafWOp.getAppArgs.getD (cdT.ci.nPc + q) default =
            instList xsW (leafW.getAppArgs.getD (cdT.ci.nPc + q) default) := by
          rw [hWOpArgs, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : cdT.ci.nPc + q < leafW.getAppArgs.length)]
          simp [List.getD_eq_getElem?_getD, show cdT.ci.nPc + q < leafW.getAppArgs.length by omega]
        have hRGet : rfs.leaf0.getAppArgs.getD (cdT.ci.nPc + q) default =
            instList rfs.xs0 (leafRef.getAppArgs.getD (cdT.ci.nPc + q) default) := by
          rw [hROpArgs, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : cdT.ci.nPc + q < leafRef.getAppArgs.length)]
          simp [List.getD_eq_getElem?_getD, show cdT.ci.nPc + q < leafRef.getAppArgs.length by omega]
        rw [hWGet] at hWargEq; rw [hRGet]
        refine hWargEq.trans (instList_exprEqPW (by omega) (fun s v₁ v₂ hv₁ hv₂ => ?_) (hIdxEq q hq))
        have hsLt : s < tl := by have := (List.getElem?_eq_some_iff.mp hv₁).1; omega
        have h1 : v₁ = xsW.getD s default := by rw [List.getD_eq_getElem?_getD, hv₁]; rfl
        have h2 : v₂ = rfs.xs0.getD s default := by rw [List.getD_eq_getElem?_getD, hv₂]; rfl
        rw [h1, h2]; exact hXsW_R_eq s hsLt
  -- Now transfer every binder domain and index arg via `denoteMeta_uReplaceFVars_back_interp`!
  let fAtClean : Nat → Nat → Option (Expr md) := fun q idx =>
    if idx < pf.ctx.hi then fBase idx
    else if idx < pf.ctx.hi + i + q then some (.fvar (spec.nP + (idx - pf.ctx.hi)) (.sort .zero))
    else none
  have hfCleanEq : ∀ (q : Nat), q ≤ tl → ∀ (e : Expr md), Expr.WScoped (pf.ctx.hi + (i + q)) e →
      ExprEqPW (uReplaceFVars (fAtClean q) e) (uReplaceFVars (fAt q) e) := by
    intro q hq e hwsE
    refine uReplaceFVars_exprEqPW_of_getD (fvarLeaves_lt_of_wscoped hwsE) fun idx hidx => ?_
    by_cases h1 : idx < pf.ctx.hi
    · simp only [fAtClean, fAt, h1, show idx < pf.ctx.hi + i by omega, ↓reduceIte]
      exact ExprEqPW.refl _
    · by_cases h2 : idx < pf.ctx.hi + i
      · have hri : idx - pf.ctx.hi < i := by omega
        have hget : ctd.dfvs[idx - pf.ctx.hi]? = some (ctd.dfvs.getD (idx - pf.ctx.hi) default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        obtain ⟨dom, hdom⟩ := openPisAtFvars_getElem? ctd.hopD hget
        rw [hdom] at hget
        simp only [fAtClean, fAt, h1, h2, show idx < pf.ctx.hi + i + q by omega, ↓reduceIte,
          fBase, recNfBackMap, show ¬ idx < spec.nP by omega, List.getElem?_take_of_lt hri, hget,
          Option.getD_some]
        exact rfl
      · have hsq : idx - (pf.ctx.hi + i) < q := by omega
        have hget : rfs.xs0[idx - (pf.ctx.hi + i)]? = some (rfs.xs0.getD (idx - (pf.ctx.hi + i)) default) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        obtain ⟨dom, hdom⟩ := openPisAtFvars_getElem? rfs.hOpen hget
        rw [hdom] at hget
        simp only [fAtClean, fAt, h1, h2, show idx < pf.ctx.hi + i + q by omega, ↓reduceIte,
          List.getElem?_take_of_lt hsq, hget, Option.getD_some]
        change spec.nP + (idx - pf.ctx.hi) = spec.nP + i + (idx - (pf.ctx.hi + i))
        omega
  have hfCleanBack : ∀ (q : Nat), q ≤ tl → ∀ {e : Expr md} {eA eB : AnnotTerm} {pre : List V},
      pre.length = i + q →
      Expr.WScoped (pf.ctx.hi + (i + q)) e →
      denoteMeta m.acval env φ (pf.ctx.hi + (i + q)) e = some eA →
      denoteMeta m.acval env φ (spec.nP + (i + q)) (uReplaceFVars (fAt q) e) = some eB →
      interp V (consList pre pf.frExt) eA = interp V (consList pre σB) eB := by
    intro q hq e eA eB pre hpreLen hwsE hdenA hdenB
    have hdenClean : denoteMeta m.acval env φ (spec.nP + (i + q)) (uReplaceFVars (fAtClean q) e) = some eB :=
      (denoteMeta_of_exprEqPW (hfCleanEq q hq e hwsE)).trans hdenB
    exact denoteMeta_uReplaceFVars_back_interp m φ hHiGeP (targets := pf.targets) (f := fAtClean q)
      hpreLen pf.hFrLow
      (fun idx hidx => by simp [fAtClean, show idx < pf.ctx.hi by omega, fBase, recNfBackMap, hidx])
      (fun r hr => by
        simp [fAtClean, show spec.nP + r < pf.ctx.hi by omega, fBase, recNfBackMap,
          show ¬ spec.nP + r < spec.nP by omega])
      (fun r hr => ⟨.sort .zero, by
        simp [fAtClean, show ¬ pf.ctx.hi + r < pf.ctx.hi by omega, show pf.ctx.hi + r < pf.ctx.hi + i + q by omega],
        by simp [Expr.WScoped]⟩)
      (fun r hr => by
        have hrTot : r < pf.ctx.totalHoles := by
          have := pf.hCtxNP; dsimp only [PosCtx.hi] at hr; omega
        obtain ⟨targ, targA, h1, _, h2, h3, h4, _, h6⟩ := pf.hTargets r hrTot
        exact ⟨targ, targA, h1, h2, h3, h4, h6⟩)
      hwsE hdenA hdenClean
  have hfsTakeLen : (fs.take i).length = i := by rw [List.length_take, hfsLen]; omega
  refine ⟨fun xs => ?_, fun xs hxsLen => ?_⟩
  · refine spineFit_congr_all (by simp [hxBsLen, rfs.hxBsLen]) (fun q pre hqLen hpreLen => ?_) xs
    have hq : q < tl := by simpa [hxBsLen] using hqLen
    have hgetNf : xsNf[q]? = some (xsNf.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hgetX : xBs[q]? = some (xBs.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hgetR0 : rfs.xs0[q]? = some (rfs.xs0.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hgetRB : rfs.xBs0[q]? = some (rfs.xBs0.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hxBsLen]; exact hq)]; rfl
    have hwsQ : Expr.WScoped (pf.ctx.hi + (i + q)) (xsNf.getD q default).fvarTypeD := by
      rw [← Nat.add_assoc]
      exact openPisAtFvars_typeWScoped tl hopNf hwsNf q _ hgetNf
    have hdenA : denoteMeta m.acval env φ (pf.ctx.hi + (i + q)) (xsNf.getD q default).fvarTypeD =
        some (xBs.getD q default).2.2 := by
      rw [← Nat.add_assoc]; exact hxDomDen q _ _ hgetNf hgetX
    have hdenB0 : denoteMeta m.acval env φ (spec.nP + (i + q)) (rfs.xs0.getD q default).fvarTypeD =
        some (rfs.xBs0.getD q default).2.2 := by
      rw [← Nat.add_assoc]; exact (rfs.hxBsDen q _ _ hgetR0 hgetRB).2
    have hdenB : denoteMeta m.acval env φ (spec.nP + (i + q))
        (uReplaceFVars (fAt q) (xsNf.getD q default).fvarTypeD) = some (rfs.xBs0.getD q default).2.2 :=
      (denoteMeta_of_exprEqPW (hBothEq.1 q hq)).trans hdenB0
    have hEq := hfCleanBack q (Nat.le_of_lt hq) (pre := fs.take i ++ pre)
      (by simp [hfsTakeLen, hpreLen]) hwsQ hdenA hdenB
    rw [consList_append, consList_append] at hEq
    have hL : (xBs.map (·.2.2)).getD q default = (xBs.getD q default).2.2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < xBs.length)]
    have hR : (rfs.xBs0.map (·.2.2)).getD q default = (rfs.xBs0.getD q default).2.2 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rfs.hxBsLen]; exact hq)]
    rw [hL, hR]; exact hEq
  · have hiAsLen : iAs.length = cdT.ci.nIdx := by rw [← denoteMetaSpine_length_eq hiArgsSp, hiArgsLen]
    refine List.ext_getElem (by simp [hiAsLen, rfs.hidxAsLen]) fun q hq1 hq2 => ?_
    have hq : q < cdT.ci.nIdx := by simp [hiAsLen] at hq1; exact hq1
    have hgetA : iArgs[q]? = some (iArgs.getD q default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨aA, haAGet, haADen⟩ := denoteMetaSpine_getElem? hiArgsSp q _ hgetA
    have haAEq : iAs[q]'(by omega) = aA :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans haAGet)
    have hgetR : (rfs.leaf0.getAppArgs.drop cdT.ci.nPc)[q]? =
        some (rfs.leaf0.getAppArgs.getD (cdT.ci.nPc + q) default) := by
      rw [List.getElem?_drop, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [rfs.hLeafArgsLen]; omega)]; rfl
    have hgetR0 : rfs.idxAs0[q]? = some (rfs.idxAs0[q]'(by rw [rfs.hidxAsLen]; exact hq)) :=
      List.getElem?_eq_getElem (by rw [rfs.hidxAsLen]; exact hq)
    have hdenB0 : denoteMeta m.acval env φ (spec.nP + (i + tl))
        (rfs.leaf0.getAppArgs.getD (cdT.ci.nPc + q) default) = some (rfs.idxAs0[q]'(by rw [rfs.hidxAsLen]; exact hq)) := by
      rw [← Nat.add_assoc]; exact (rfs.hidxAsDen q _ _ hgetR hgetR0).2
    have hdenB : denoteMeta m.acval env φ (spec.nP + (i + tl))
        (uReplaceFVars (fAt tl) (iArgs.getD q default)) = some (rfs.idxAs0[q]'(by rw [rfs.hidxAsLen]; exact hq)) :=
      (denoteMeta_of_exprEqPW (hBothEq.2 q hq)).trans hdenB0
    have hwsArg : Expr.WScoped (pf.ctx.hi + (i + tl)) (iArgs.getD q default) := by
      rw [← Nat.add_assoc]; exact hiArgsWs _ (List.mem_of_getElem? hgetA)
    have hdenA : denoteMeta m.acval env φ (pf.ctx.hi + (i + tl)) (iArgs.getD q default) = some aA := by
      rw [← Nat.add_assoc]; exact haADen
    have hEq := hfCleanBack tl (Nat.le_refl tl) (pre := fs.take i ++ xs)
      (by simp [hfsTakeLen, hxsLen]) hwsArg hdenA hdenB
    rw [consList_append, consList_append] at hEq
    simp only [List.getElem_map, haAEq]
    exact hEq

/-! ### 5.2B.4: Container leaf semantics, extracted node types, and slice invariants -/

private def FieldCall.xBs : FieldCall → List (Nat × Nat × AnnotTerm)
  | .none => []
  | .hole _ _ xBs _ => xBs
  | .cont _ _ _ xBs _ _ => xBs

private def FieldCall.iAs : FieldCall → List AnnotTerm
  | .none => []
  | .hole _ _ _ iAs => iAs
  | .cont _ _ _ _ _ iAs => iAs

/-- `D.holeVal ψ ρp Y mc` inhabits `mkPisAV ((D.ids mc ψ).map (0, 1, ·)) (.sort (D.w ψ))`. -/
private theorem holeVal_mem_mkPisAV (D : LfpDatum V md) (ψ : LevelParam → Nat)
    (ρp Y : Nat → V) {mc : Nat} (hmc : mc < D.N)
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) Y) :
    D.holeVal ψ ρp Y mc ∈ˢ interp V ρp
      (mkPisAV ((D.ids mc ψ).map fun A => (0, 1, A)) (.sort (D.w ψ))) := by
  have go : ∀ (Ids : List AnnotTerm) (ρ : Nat → V) (g : List V → V),
      (∀ is, SpineFit ρ Ids is → g is ∈ˢ (univ (D.w ψ) : V)) →
      holeFam ρ Ids g ∈ˢ interp V ρ (mkPisAV (Ids.map fun A => (0, 1, A)) (.sort (D.w ψ))) := by
    intro Ids
    induction Ids with
    | nil => intro ρ g hg; simpa [holeFam, mkPisAV] using hg [] trivial
    | cons A rest ih =>
      intro ρ g hg
      simp only [List.map_cons, mkPisAV, holeFam, interp_pi]
      exact lamR_mem fun a ha =>
        ih (cons a ρ) (fun is => g (a :: is)) fun is his => hg (a :: is) ⟨ha, his⟩
  exact go (D.ids mc ψ) ρp (fun is => app (Y mc) (tupW (D.u mc ψ) is)) fun is his =>
    famSpace_app (hY mc hmc) (tupW_mem his)

/-- Applying `holeFam ρ Ids g` along a fitting spine `is` evaluates to `g is`. -/
private theorem appList_holeFam : ∀ {Ids : List AnnotTerm} {ρ : Nat → V} {g : List V → V} {is : List V},
    SpineFit ρ Ids is → appList (holeFam ρ Ids g) is = g is
  | [], _, _, [], _ => rfl
  | [], _, _, _ :: _, h => h.elim
  | _ :: _, _, _, [], h => h.elim
  | _ :: _, _, _, _ :: _, ⟨ha, his⟩ => by
    simp only [holeFam, appList_cons, app_lamR_pos Nat.one_ne_zero ha]
    exact appList_holeFam his

/-- **Container leaf decoding (`cont_leaf_mem_carrier`)**: a `WellDenotedV` application of a
container former `m.acval C ψC` to lifted parameter args `pAs` and index args `iAs` lands in
`app (cg.D.carrier ψC ρp cD) (tupW ... is')` with fitting indices `is'`. -/
private theorem cont_leaf_mem_carrier {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {pfBase : PosFrame A}
    (cg : ContGroupData pfBase) {cC : Nat} (hcC : cC < cg.grpNames.length)
    {τ_leaf : Nat → V} {kShift : Nat} {pAs iAs : List AnnotTerm}
    (hpAsEq : pAs = cg.pAsBase.map (·.liftN kShift 0))
    (hiAsLen : iAs.length = (cg.D.ids (cg.idxInD cC) (Level.substFn φ cg.lpsC cg.us)).length)
    (hWd : WellDenotedV V τ_leaf (AnnotTerm.mkAppN
      (u.mp.base2.acval (cg.grpNames.getD cC default) (Level.substFn φ cg.lpsC cg.us)) (pAs ++ iAs))) :
    let ψC := Level.substFn φ cg.lpsC cg.us
    let σ := shiftFrame kShift τ_leaf
    let ρp := consList (cg.pAsBase.map (interp V σ)) σ
    let cD := cg.idxInD cC
    SpineFit ρp (cg.D.ids cD ψC) (iAs.map (interp V τ_leaf)) ∧
    tupW (cg.D.u cD ψC) (iAs.map (interp V τ_leaf)) ∈ˢ cg.D.idx ψC ρp cD ∧
    interp V τ_leaf (AnnotTerm.mkAppN (u.mp.base2.acval (cg.grpNames.getD cC default) ψC) (pAs ++ iAs)) =
      app (cg.D.carrier ψC ρp cD) (tupW (cg.D.u cD ψC) (iAs.map (interp V τ_leaf))) := by
  let m := u.mp.base2
  let ψC := Level.substFn φ cg.lpsC cg.us
  let σ := shiftFrame kShift τ_leaf
  let cD := cg.idxInD cC
  obtain ⟨hcD, hEqD⟩ := cg.hIdxInD cC hcC
  obtain ⟨cvR, capsR, hfR, hRψ⟩ := cg.hReads cD hcD
  obtain ⟨ta, ab, hta, htaEq, habMap, habPos, _⟩ := hRψ ψC
  have hpMapEq : pAs.map (interp V τ_leaf) = cg.pAsBase.map (interp V σ) := by
    rw [hpAsEq, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, interp_liftN]
    have hsh : shiftE kShift 0 τ_leaf = σ := by funext j; simp [shiftE, shiftFrame, σ]
    rw [hsh]
  have hpLenPar : (cg.pAsBase.map (interp V σ)).length = (cg.D.pars cD ψC).length := by
    rw [List.length_map, ← denoteMetaSpine_length_eq cg.hpSpBase, cg.hPLen,
      cg.hClause.parsLen cD hcD ψC, cg.hParamsLen]
  have hlenApp : (pAs ++ iAs).length = ab.length := by
    have h1 := congrArg List.length habMap
    simp only [List.length_map, List.length_append] at h1
    have h2 : pAs.length = (cg.D.pars cD ψC).length := by
      have := congrArg List.length hpMapEq; simp only [List.length_map] at this
      have hpL : cg.pAsBase.length = (cg.D.pars cD ψC).length := by simpa using hpLenPar
      omega
    have h3 : iAs.length = (cg.D.ids cD ψC).length := hiAsLen
    simp only [List.length_append]; omega
  have hAcMem : interp V τ_leaf (m.acval (cg.grpNames.getD cC default) ψC) ∈ˢ
      interp V σ (mkPisAV ab (.sort (cg.D.w ψC))) := by
    have hnm : (ConstantInfo.indInfo cvR capsR).name = cg.D.member cD := by
      unfold Env.find? at hfR
      have h1 := List.find?_some (p := fun x : ConstantInfo md => x.name == cg.D.member cD) hfR
      exact eq_of_beq h1
    rw [← hEqD, interp_eq_of_closed (m.cval_closed _ ψC) τ_leaf σ, ← htaEq σ, ← hnm]
    exact u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfR) ψC ta hta σ
  have hFitAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := σ) (ab := ab) (ret := .sort (cg.D.w ψC))
    hlenApp habPos hWd.1 hAcMem
  rw [habMap, List.map_append, hpMapEq] at hFitAll
  obtain ⟨hFitPars, hFitIds⟩ := spineFit_append_inv hpLenPar hFitAll
  have hSatParams : Sat V (cg.D.params ψC).reverse (consList (cg.pAsBase.map (interp V σ)) σ) :=
    cg.hClause.parsSatInv cD hcD ψC _ (sat_reverse_of_spineFit hFitPars)
  have hFitParams : SpineFit σ (cg.D.params ψC) (cg.pAsBase.map (interp V σ)) :=
    spineFit_of_sat_reverse (by rw [hpLenPar, cg.hClause.parsLen cD hcD ψC]) hSatParams
  refine ⟨hFitIds, tupW_mem hFitIds, ?_⟩
  rw [interp_mkAppN_foldl, List.map_append, hpMapEq,
    interp_eq_of_closed (m.cval_closed _ ψC) τ_leaf σ, ← hEqD]
  exact cg.hClause.leaf cD hcD ψC σ (cg.pAsBase.map (interp V σ)) (iAs.map (interp V τ_leaf))
    hFitParams hFitIds

omit [SetTheory V] in
/-- `Expr.WScoped` on arguments of `Expr.mkAppN`. -/
private theorem wscoped_mkAppN_args {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      Expr.WScoped d (Expr.mkAppN f args) → ∀ a ∈ args, Expr.WScoped d a
  | _, [], _, _, ha => nomatch ha
  | f, a :: as, h, x, hx => by
    dsimp only [Expr.mkAppN] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · have go : ∀ {g : Expr md} {ys : List (Expr md)},
          Expr.WScoped d (Expr.mkAppN g ys) → Expr.WScoped d g := by
        intro g ys
        induction ys generalizing g with
        | nil => intro h0; exact h0
        | cons y ys ih => intro h0; exact (by simpa [Expr.WScoped] using ih h0 : Expr.WScoped d g ∧ Expr.WScoped d y).1
      exact (by simpa [Expr.WScoped] using go h : Expr.WScoped d f ∧ Expr.WScoped d x).2
    · exact wscoped_mkAppN_args (f := .app f a) h x hx'

omit [SetTheory V] in
/-- `fvarLeaves` of any argument of `Expr.mkAppN` is a subset of `fvarLeaves` of the application. -/
private theorem fvarLeaves_mkAppN_arg :
    ∀ {f : Expr md} {args : List (Expr md)},
      ∀ a ∈ args, ∀ l ∈ a.fvarLeaves, l ∈ (Expr.mkAppN f args).fvarLeaves
  | _, [], _, ha, _, _ => nomatch ha
  | f, b :: bs, a, ha, l, hl => by
    dsimp only [Expr.mkAppN]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have go : ∀ {g : Expr md} {ys : List (Expr md)},
          ∀ l' ∈ g.fvarLeaves, l' ∈ (Expr.mkAppN g ys).fvarLeaves := by
        intro g ys
        induction ys generalizing g with
        | nil => intro _ h0; exact h0
        | cons y ys ih => intro l' h0; exact ih l' (by simp [Expr.fvarLeaves, h0])
      exact go l (by simp [Expr.fvarLeaves, hl])
    · exact fvarLeaves_mkAppN_arg (f := .app f b) a ha' l hl

omit [SetTheory V] in
/-- Lower `Expr.WScoped dep e` to `Expr.WScoped lo e` using `e.fvarsBelow lo`. -/
private theorem wscoped_of_fvarsBelow {dep lo : Nat} :
    ∀ {e : Expr md}, Expr.WScoped dep e → e.fvarsBelow lo → Expr.WScoped lo e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp only [Expr.WScoped]
  | fvar _ _ => intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ⟨hb, hw.2⟩
  | app _ _ ihf iha => intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ⟨ihf hw.1 hb.1, iha hw.2 hb.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ⟨iht hw.1 hb.1, ihb hw.2 hb.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ⟨iht hw.1 hb.1, ihv hw.2.1 hb.2.1, ihb hw.2.2 hb.2.2⟩
  | proj _ _ _ ih => intro hw hb; simp only [Expr.WScoped] at hw ⊢; exact ih hw hb

omit [SetTheory V] in
/-- Uniqueness of `DenoteMetaSpine`. -/
private theorem denoteMetaSpine_det {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {xs : List (Expr md)} {ys₁ ys₂ : List AnnotTerm},
      DenoteMetaSpine acval env φ d xs ys₁ → DenoteMetaSpine acval env φ d xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 r1, .cons h2 r2 => by
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    rw [denoteMetaSpine_det r1 r2]


omit [SetTheory V] in
/-- Local syntactic & `NoBVar` invariants for a single extracted `FieldCall` at offset `off`
(`dep = pf.ctx.hi + off`) in `pf : PosFrame A`. Does not depend on the global node list. -/
private def FieldCallSynOk {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (pf : PosFrame A)
    (off : Nat) (nfa : AnnotTerm) (nf : Expr md) (calleeCls : Nat → Prop) (tl : Nat) :
    FieldCall → Prop
  | .none => ∀ t, ¬ calleeCls t
  | .hole hIdx tl' xBs iAs =>
    tl' = tl ∧ hIdx < pf.ctx.totalHoles ∧ xBs.length = tl ∧ iAs.length = pf.ctx.holeAr hIdx ∧
    nfa = mkPisAV xBs (AnnotTerm.mkAppN (.bvar (pf.ctx.hi + off + tl - 1 - (spec.nP + hIdx))) iAs) ∧
    (∀ t, calleeCls t → pf.holeCls hIdx t) ∧
    (∀ q p, xBs[q]? = some p → NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + q)) p.2.2) ∧
    (∀ a ∈ iAs, NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + tl)) a) ∧
    ∃ xsNf leafNf hty iArgs,
      openPisAtFvars tl nf (pf.ctx.hi + off) = some (xsNf, leafNf) ∧
      leafNf = Expr.mkAppN (.fvar (spec.nP + hIdx) hty) iArgs ∧
      (∀ q fv p, xsNf[q]? = some fv → xBs[q]? = some p →
        denoteMeta u.mp.base2.acval env φ (pf.ctx.hi + off + q) fv.fvarTypeD = some p.2.2) ∧
      DenoteMetaSpine u.mp.base2.acval env φ (pf.ctx.hi + off + tl) iArgs iAs ∧
      (∀ a ∈ iArgs, Expr.WScoped (pf.ctx.hi + off + tl) a) ∧
      iArgs.length = pf.ctx.holeAr hIdx
  | .cont _ _ tl' xBs _ iAs =>
    tl' = tl ∧ xBs.length = tl ∧
    (∀ q p, xBs[q]? = some p → NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + q)) p.2.2) ∧
    (∀ a ∈ iAs, NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + tl)) a) ∧
    ∃ C us pArgs iArgs xsNf leafNf,
      openPisAtFvars tl nf (pf.ctx.hi + off) = some (xsNf, leafNf) ∧
      leafNf = Expr.mkAppN (.const C us) (pArgs ++ iArgs) ∧
      (∀ q fv p, xsNf[q]? = some fv → xBs[q]? = some p →
        denoteMeta u.mp.base2.acval env φ (pf.ctx.hi + off + q) fv.fvarTypeD = some p.2.2) ∧
      DenoteMetaSpine u.mp.base2.acval env φ (pf.ctx.hi + off + tl) iArgs iAs ∧
      (∀ a ∈ iArgs, Expr.WScoped (pf.ctx.hi + off + tl) a) ∧
      (∀ t, calleeCls t → ∃ hc : t < w.g.cls.length,
        pArgs.length = (pr.cdOf t hc).ci.nPc ∧ iArgs.length = (pr.cdOf t hc).ci.nIdx)

/-- Extracted semantic & positivity data for one constructor `(cL, j)` of container group `cg`.
Self-contained (does not reference the global node list). -/
private structure ContCtorNode {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) {pfBase : PosFrame A}
    (cg : ContGroupData pfBase) (cL j : Nat) where
  nFj : Nat
  domAs : List AnnotTerm
  nfAs : List AnnotTerm
  resAs : List AnnotTerm
  calls : List FieldCall
  fieldCalls : List ((Nat → Prop) × Nat)
  hDomLen : domAs.length = nFj
  hNfLen : nfAs.length = nFj
  hResLen : resAs.length = (cg.D.ids (cg.idxInD cL) (Level.substFn φ cg.lpsC cg.us)).length
  hResLenD : (cg.D.resIdx (Level.substFn φ cg.lpsC cg.us) (cg.idxInD cL) j).length = resAs.length
  hCallsLen : calls.length = nFj
  hFieldCallsLen : fieldCalls.length = nFj
  hFieldsEq : FieldsEqOn V cg.pfExt.Δ domAs nfAs
  hFieldGrad : ∀ i, i < nFj → Rules.Graded V ((domAs.take i).reverse ++ cg.pfExt.Δ) (nfAs.getD i default)
  hSpineEquiv : ∀ σ, pfBase.R σ pfBase.frExt →
    let ψC := Level.substFn φ cg.lpsC cg.us
    let ρp := consList (cg.pAsBase.map (interp V σ)) σ
    ∀ Y, InTupleSpace (cg.D.w ψC) cg.D.N (cg.D.idx ψC ρp) Y →
      ∀ fs : List V, SpineFit (cg.D.frame ψC ρp Y) (cg.D.fields ψC (cg.idxInD cL) j) fs ↔
        SpineFit (contExtFrame cg.D ψC cg.pAsBase cg.grpNames.length cg.idxInD σ Y) nfAs fs
  hResAgree : ∀ σ Y,
    let ψC := Level.substFn φ cg.lpsC cg.us
    let ρp := consList (cg.pAsBase.map (interp V σ)) σ
    ∀ fs : List V, fs.length = nFj →
      ∀ q, q < (cg.D.resIdx ψC (cg.idxInD cL) j).length →
        interp V (consList fs (cg.D.frame ψC ρp Y)) ((cg.D.resIdx ψC (cg.idxInD cL) j).getD q default) =
        interp V (consList fs (contExtFrame cg.D ψC cg.pAsBase cg.grpNames.length cg.idxInD σ Y))
          (resAs.getD q default)
  hResNb : ∀ e ∈ resAs, NoBVar (cg.pfExt.ctx.isHolePos (cg.pfExt.ctx.hi + nFj)) e
  hFitsMono : ∀ τ₁ τ₂, cg.pfExt.R τ₁ τ₂ →
    HoldsLe (cg.pfExt.ctx.holeQ cg.pfExt.ctx.hi) τ₁ τ₂ →
    ∀ fs : List V, SpineFit τ₁ nfAs fs → SpineFit τ₂ nfAs fs
  hCallsSyn : ∀ i, i < nFj →
    ∃ nf, FieldCallSynOk A cg.pfExt i (nfAs.getD i default) nf
      (fieldCalls.getD i (fun _ => False, 0)).1 (fieldCalls.getD i (fun _ => False, 0)).2
      (calls.getD i .none)
  hRecMatch : ∀ (c_cls : Nat) (hc : c_cls < w.g.cls.length),
    cg.grpClsRel cL c_cls →
    ∀ (hjG : j < (w.g.ctors.getD c_cls []).length),
    let ctd := pr.ctdOf c_cls hc j hjG
    ∀ (i t_cls tl : Nat) (hi : i < ctd.x.nF) (ht : t_cls < w.g.cls.length)
      (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t_cls tl)),
    let rfs := pr.rfsOf c_cls hc j hjG i t_cls tl hi ht hkind
    i < nFj ∧
    (fieldCalls.getD i (fun _ => False, 0)).1 t_cls ∧
    (fieldCalls.getD i (fun _ => False, 0)).2 = tl ∧
    ∀ fs : List V, fs.length = ctd.x.nF →
      (∀ xs : List V,
        SpineFit (consList (fs.take i) cg.pfExt.frExt) ((calls.getD i .none).xBs.map (·.2.2)) xs ↔
          SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) ∧
      (∀ xs : List V, xs.length = tl →
        (calls.getD i .none).iAs.map (interp V (consList xs (consList (fs.take i) cg.pfExt.frExt))) =
          rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ)))))

/-- A self-contained extracted container node (`b ≥ 1`) in the flat node table. -/
private structure ContNode {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) where
  dp : Nat
  hDpPos : 0 < dp
  baseAnc : Nat
  pfBase : PosFrame A
  cg : ContGroupData pfBase
  ctorOf : (cL : Nat) → cL < cg.grpNames.length → (j : Nat) → j < cg.D.nctors (cg.idxInD cL) →
    ContCtorNode A cg cL j

/-- Extracted semantic & positivity data for one root constructor `(c, j)` (`c < k`). -/
private structure RootCtorNode {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (c j : Nat) where
  nFj : Nat
  domAs : List AnnotTerm
  nfAs : List AnnotTerm
  calls : List FieldCall
  fieldCalls : List ((Nat → Prop) × Nat)
  hDomLen : domAs.length = nFj
  hNfLen : nfAs.length = nFj
  hCallsLen : calls.length = nFj
  hFieldCallsLen : fieldCalls.length = nFj
  hFieldsEq : FieldsEqOn V (rootPosFrame A).Δ domAs nfAs
  hFieldGrad : ∀ i, i < nFj → Rules.Graded V ((domAs.take i).reverse ++ (rootPosFrame A).Δ) (nfAs.getD i default)
  hSpineEquiv : ∀ Y, InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y →
    ∀ fs : List V, SpineFit (rb.D₀.frame φ (consList pVals ρ) Y) (rb.D₀.fields φ c j) fs ↔
      SpineFit (rb.D₀.frame φ (consList pVals ρ) Y) nfAs fs
  hCallsSyn : ∀ i, i < nFj →
    ∃ nf, FieldCallSynOk A (rootPosFrame A) i (nfAs.getD i default) nf
      (fieldCalls.getD i (fun _ => False, 0)).1 (fieldCalls.getD i (fun _ => False, 0)).2
      (calls.getD i .none)
  hRecMatch : ∀ (hc : c < w.g.cls.length) (hjG : j < (w.g.ctors.getD c []).length),
    let ctd := pr.ctdOf c hc j hjG
    ∀ (i t_cls tl : Nat) (hi : i < ctd.x.nF) (ht : t_cls < w.g.cls.length)
      (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t_cls tl)),
    let rfs := pr.rfsOf c hc j hjG i t_cls tl hi ht hkind
    i < nFj ∧
    (fieldCalls.getD i (fun _ => False, 0)).1 t_cls ∧
    (fieldCalls.getD i (fun _ => False, 0)).2 = tl ∧
    ∀ fs : List V, fs.length = ctd.x.nF →
      (∀ xs : List V,
        SpineFit (consList (fs.take i) (rootPosFrame A).frExt) ((calls.getD i .none).xBs.map (·.2.2)) xs ↔
          SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) ∧
      (∀ xs : List V, xs.length = tl →
        (calls.getD i .none).iAs.map (interp V (consList xs (consList (fs.take i) (rootPosFrame A).frExt))) =
          rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ)))))

/-- Contiguous slice embedding at 1-based node ID `baseId` inside the global node list `all`. -/
private def SliceAt {α : Type _} (all : List α) (baseId : Nat) (sub : List α) : Prop :=
  1 ≤ baseId ∧ baseId - 1 + sub.length ≤ all.length ∧
  ∀ k, k < sub.length → all[baseId - 1 + k]? = sub[k]?

private theorem SliceAt.self {α : Type _} (all : List α) : SliceAt all 1 all :=
  ⟨Nat.le_refl 1, by simp, fun k hk => by simp [hk]⟩

private theorem SliceAt.append_left {α : Type _} {all sub₁ sub₂ : List α} {baseId : Nat}
    (h : SliceAt all baseId (sub₁ ++ sub₂)) : SliceAt all baseId sub₁ := by
  obtain ⟨h1, hlen, hget⟩ := h
  refine ⟨h1, by simp at hlen; omega, fun k hk => ?_⟩
  have := hget k (by simp; omega)
  rwa [List.getElem?_append_left hk] at this

private theorem SliceAt.append_right {α : Type _} {all sub₁ sub₂ : List α} {baseId : Nat}
    (h : SliceAt all baseId (sub₁ ++ sub₂)) : SliceAt all (baseId + sub₁.length) sub₂ := by
  obtain ⟨h1, hlen, hget⟩ := h
  refine ⟨by omega, by simp at hlen; omega, fun k hk => ?_⟩
  have := hget (sub₁.length + k) (by simp; omega)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
  rwa [show baseId + sub₁.length - 1 + k = baseId - 1 + (sub₁.length + k) by omega]

private theorem SliceAt.cons_head {α : Type _} {all rest : List α} {x : α} {baseId : Nat}
    (h : SliceAt all baseId (x :: rest)) :
    1 ≤ baseId ∧ baseId ≤ all.length ∧ all[baseId - 1]? = some x := by
  obtain ⟨h1, hlen, hget⟩ := h
  refine ⟨h1, by simp at hlen; omega, ?_⟩
  simpa using hget 0 (by simp)

private theorem SliceAt.cons_tail {α : Type _} {all rest : List α} {x : α} {baseId : Nat}
    (h : SliceAt all baseId (x :: rest)) : SliceAt all (baseId + 1) rest := by
  obtain ⟨h1, hlen, hget⟩ := h
  refine ⟨by omega, by simp at hlen; omega, fun k hk => ?_⟩
  have := hget (k + 1) (by simp; omega)
  rwa [show baseId + 1 - 1 + k = baseId - 1 + (k + 1) by omega]

/-- Ambient parent frame alignment for `curId` (`0` = root, `≥ 1` = `all[curId - 1]`). -/
private def ParentAt {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A))
    (curId curDp : Nat) (pf : PosFrame A) : Prop :=
  (curId = 0 ∧ curDp = 0 ∧ pf.ctx = spec.posCtx ∧ pf.R = (rootPosFrame A).R ∧
    pf.frExt = (rootPosFrame A).frExt ∧ pf.holeCls = (rootPosFrame A).holeCls) ∨
  (1 ≤ curId ∧ curId ≤ all.length ∧ ∃ nd, all[curId - 1]? = some nd ∧
    nd.dp = curDp ∧ pf.ctx = nd.cg.pfExt.ctx ∧ pf.R = nd.cg.pfExt.R ∧
    pf.frExt = nd.cg.pfExt.frExt ∧ pf.holeCls = nd.cg.pfExt.holeCls)

/-- Edge invariants connecting a `.cont` `FieldCall` to its allocated child node in `all`. -/
private def FieldCallEdgeOk {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A))
    (curId curDp : Nat) (pf : PosFrame A) (off : Nat) (nfa : AnnotTerm)
    (calleeCls : Nat → Prop) (tl : Nat) : FieldCall → Prop
  | .none => True
  | .hole .. => True
  | .cont childId cC tl' xBs pAs iAs =>
    tl' = tl ∧ 1 ≤ childId ∧ childId ≤ all.length ∧
    ∃ nd, all[childId - 1]? = some nd ∧
      nd.dp = curDp + 1 ∧
      ((nd.baseAnc = curId ∧ nd.pfBase.ctx = pf.ctx ∧ nd.pfBase.R = pf.R ∧
        nd.pfBase.frExt = pf.frExt ∧ nd.pfBase.holeCls = pf.holeCls ∧
        pAs = nd.cg.pAsBase.map (·.liftN (off + tl) 0)) ∨
       (nd.baseAnc = 0 ∧ nd.pfBase.ctx = spec.posCtx ∧ nd.pfBase.R = (rootPosFrame A).R ∧
        nd.pfBase.frExt = (rootPosFrame A).frExt ∧ nd.pfBase.holeCls = (rootPosFrame A).holeCls ∧
        pAs = nd.cg.pAsBase.map (·.liftN (off + tl + (pf.ctx.hi - spec.posCtx.hi)) 0))) ∧
      cC < nd.cg.grpNames.length ∧
      iAs.length = (nd.cg.D.ids (nd.cg.idxInD cC) (Level.substFn φ nd.cg.lpsC nd.cg.us)).length ∧
      nfa = mkPisAV xBs (AnnotTerm.mkAppN
        (u.mp.base2.acval (nd.cg.grpNames.getD cC default) (Level.substFn φ nd.cg.lpsC nd.cg.us))
        (pAs ++ iAs)) ∧
      (∀ t, calleeCls t → nd.cg.grpClsRel cC t)

/-- Edge invariants for all fields of one container constructor `cn`. -/
private def ContCtorEdgesOk {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A))
    (thisId thisDp : Nat) {pfBase : PosFrame A} (cg : ContGroupData pfBase) (cL j : Nat)
    (cn : ContCtorNode A cg cL j) : Prop :=
  ∀ i, i < cn.nFj →
    FieldCallEdgeOk A all thisId thisDp cg.pfExt i (cn.nfAs.getD i default)
      (cn.fieldCalls.getD i (fun _ => False, 0)).1 (cn.fieldCalls.getD i (fun _ => False, 0)).2
      (cn.calls.getD i .none)

/-- Well-formedness of a single container node `nd` located at 1-based ID `b` inside `all`. -/
private def NodeEntryOk {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A))
    (b : Nat) (nd : ContNode A) : Prop :=
  nd.baseAnc < b ∧
  ((nd.baseAnc = 0 ∧ nd.pfBase.ctx = spec.posCtx ∧ nd.pfBase.R = (rootPosFrame A).R ∧
    nd.pfBase.frExt = (rootPosFrame A).frExt ∧ nd.pfBase.holeCls = (rootPosFrame A).holeCls) ∨
   (1 ≤ nd.baseAnc ∧ nd.baseAnc ≤ all.length ∧ ∃ ndP, all[nd.baseAnc - 1]? = some ndP ∧
    ndP.dp < nd.dp ∧ nd.pfBase.ctx = ndP.cg.pfExt.ctx ∧ nd.pfBase.R = ndP.cg.pfExt.R ∧
    nd.pfBase.frExt = ndP.cg.pfExt.frExt ∧ nd.pfBase.holeCls = ndP.cg.pfExt.holeCls)) ∧
  ∀ cL (hcL : cL < nd.cg.grpNames.length) j (hj : j < nd.cg.D.nctors (nd.cg.idxInD cL)),
    ContCtorEdgesOk A all b nd.dp nd.cg cL j (nd.ctorOf cL hcL j hj)

/-- Well-formedness of every node in `sub` embedded at `baseId` inside `all`. -/
private def NodeSliceOk {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A))
    (baseId : Nat) (sub : List (ContNode A)) : Prop :=
  ∀ k (hk : k < sub.length), NodeEntryOk A all (baseId + k) sub[k]

/-- Sequence node-slice extractions across `0 ..< n` without shifting node IDs. -/
private theorem seq_extract_range {α : Type _} {β : Nat → Type _}
    (n minId : Nat) (hMin : 1 ≤ minId) (OkNode : List α → Nat → List α → Prop)
    (hOkNil : ∀ all b, OkNode all b [])
    (hOkApp : ∀ all b s₁ s₂, OkNode all b s₁ → OkNode all (b + s₁.length) s₂ → OkNode all b (s₁ ++ s₂))
    (OutOk : List α → (k : Nat) → k < n → β k → Prop)
    (step : ∀ k (hk : k < n) (baseId : Nat), minId ≤ baseId →
      ∃ (added : List α) (out : β k),
        ∀ all, SliceAt all baseId added → OkNode all baseId added ∧ OutOk all k hk out) :
    ∀ (baseId : Nat), minId ≤ baseId →
      ∃ (added : List α) (outs : (k : Nat) → k < n → β k),
        ∀ all, SliceAt all baseId added →
          OkNode all baseId added ∧ ∀ k (hk : k < n), OutOk all k hk (outs k hk) := by
  have go : ∀ (m : Nat) (hle : m ≤ n), ∀ baseId, minId ≤ baseId →
      ∃ (added : List α) (outs : (k : Nat) → k < m → β k),
        ∀ all, SliceAt all baseId added →
          OkNode all baseId added ∧ ∀ k (hk : k < m), OutOk all k (Nat.lt_of_lt_of_le hk hle) (outs k hk) := by
    intro m
    induction m with
    | zero =>
      intro _ baseId _
      exact ⟨[], fun _ hk => absurd hk (Nat.not_lt_zero _),
        fun all _ => ⟨hOkNil all baseId, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩⟩
    | succ m ih =>
      intro hle baseId hbase
      obtain ⟨added₁, outs₁, h1⟩ := ih (Nat.le_of_succ_le hle) baseId hbase
      obtain ⟨added₂, out₂, h2⟩ := step m hle (baseId + added₁.length) (by omega)
      refine ⟨added₁ ++ added₂,
        fun k hk => if hkm : k < m then outs₁ k hkm else (show k = m by omega) ▸ out₂,
        fun all hsl => ?_⟩
      obtain ⟨hOk1, hOut1⟩ := h1 all hsl.append_left
      obtain ⟨hOk2, hOut2⟩ := h2 all hsl.append_right
      refine ⟨hOkApp all baseId added₁ added₂ hOk1 hOk2, fun k hk => ?_⟩
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceDIte]; exact hOut1 k hkm
      · have hkeq : k = m := by omega
        subst hkeq; simp only [Nat.lt_irrefl, ↓reduceDIte]; exact hOut2
  let _ := hMin
  exact go n (Nat.le_refl n)

/-! ### 5.2B.5: Mutual extraction over `RecPosFieldD` / `RecPosContMem` / `RecPosContCtor` / `RecPosTeleD` -/

private theorem NodeSliceOk_nil {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A)) (baseId : Nat) :
    NodeSliceOk A all baseId [] := fun _ hk => absurd hk (Nat.not_lt_zero _)

private theorem NodeSliceOk_append {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A)) (baseId : Nat)
    (s₁ s₂ : List (ContNode A))
    (h1 : NodeSliceOk A all baseId s₁) (h2 : NodeSliceOk A all (baseId + s₁.length) s₂) :
    NodeSliceOk A all baseId (s₁ ++ s₂) := by
  intro k hk
  by_cases hkl : k < s₁.length
  · rw [List.getElem_append_left hkl]; exact h1 k hkl
  · rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
    have hk2 : k - s₁.length < s₂.length := by simp at hk; omega
    have hEq : baseId + k = baseId + s₁.length + (k - s₁.length) := by omega
    rw [hEq]; exact h2 (k - s₁.length) hk2

private theorem NodeSliceOk_cons {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (all : List (ContNode A)) (baseId : Nat)
    (x : ContNode A) (rest : List (ContNode A))
    (hx : NodeEntryOk A all baseId x) (hrest : NodeSliceOk A all (baseId + 1) rest) :
    NodeSliceOk A all baseId (x :: rest) := by
  intro k hk
  cases k with
  | zero => simpa using hx
  | succ k =>
    have hk' : k < rest.length := by simpa using hk
    have hEq : baseId + (k + 1) = baseId + 1 + k := by omega
    rw [hEq]; exact hrest k hk'

/-- Prep helper for a container constructor (`RecPosContCtor.mk`): runs `posTeleD_redJ_graded`,
`denoteMeta_uReplaceFVars_tele_agree`, `TeleSmallOn.of_fieldsOkB_eq`, and `posTeleD_spineFit_mono`. -/
private theorem contCtor_tele_prep {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {pfBase : PosFrame A}
    (cg : ContGroupData pfBase) {cL j nFj : Nat} {ctorKey : Key md} {cvCj : ConstantVal md}
    {instCur ty_cj : Expr md} {s_cj : Level} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (hcL : cL < cg.grpNames.length)
    (hj : j < cg.D.nctors (cg.idxInD cL))
    (hkeyEq : ctorKey = cg.D.ctorName (cg.idxInD cL) j)
    (hMemInfo : ∃ cvCm capsCm, env.find? (cg.grpNames.getD cL default) = some (.indInfo cvCm capsCm) ∧
      cvCm.levelParams = cg.lpsC)
    (hfcj : env.find? ctorKey = some (.ctorInfo cvCj cg.nPc nFj))
    (hcrest : uNestCrest cg.grpNames cg.us cg.pArgs
      ((List.range cg.grpNames.length).map fun c' =>
        .fvar (pfBase.ctx.hi + c') (cg.instTys.getD c' default))
      (cvCj.type.instantiateLevelParams cvCj.levelParams cg.us) = some instCur)
    (hinfer : (rulesJW (md := md)).infer env (pfBase.ctx.hi + cg.grpNames.length) instCur ty_cj)
    (hsort : (rulesJW (md := md)).sort env (pfBase.ctx.hi + cg.grpNames.length) ty_cj s_cj)
    (hpt : PosTeleD (rulesJW (md := md)) env cg.pfExt.ctx (pfBase.ctx.hi + cg.grpNames.length)
      nFj 0 instCur ords nfs (pfBase.ctx.totalHoles + cL) resArgs) :
    let ψC := Level.substFn φ cg.lpsC cg.us
    let cD := cg.idxInD cL
    ∃ (cura : AnnotTerm) (domAs nfAs resAs : List AnnotTerm),
      Rules.Frame cg.pfExt.ctx.hi instCur ∧
      CtxOkPrefix u.mp.base2 φ cg.pfExt.ctx.hi cg.pfExt.Δ instCur ∧
      denoteMeta u.mp.base2.acval env φ cg.pfExt.ctx.hi instCur = some cura ∧
      Rules.Graded V cg.pfExt.Δ cura ∧
      domAs.length = nFj ∧ nfAs.length = nFj ∧
      resAs.length = (cg.D.ids cD ψC).length ∧
      (cg.D.resIdx ψC cD j).length = resAs.length ∧
      FieldsEqOn V cg.pfExt.Δ domAs nfAs ∧
      (∀ i, i < nFj → ∃ nf nfa,
        nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
        denoteMeta u.mp.base2.acval env φ (cg.pfExt.ctx.hi + i) nf = some nfa ∧
        Rules.Frame (cg.pfExt.ctx.hi + i) nf ∧
        Rules.Graded V ((domAs.take i).reverse ++ cg.pfExt.Δ) nfa) ∧
      (∀ σ, pfBase.R σ pfBase.frExt →
        let ρp := consList (cg.pAsBase.map (interp V σ)) σ
        ∀ Y, InTupleSpace (cg.D.w ψC) cg.D.N (cg.D.idx ψC ρp) Y →
          ∀ fs : List V, SpineFit (cg.D.frame ψC ρp Y) (cg.D.fields ψC cD j) fs ↔
            SpineFit (contExtFrame cg.D ψC cg.pAsBase cg.grpNames.length cg.idxInD σ Y) nfAs fs) ∧
      (∀ σ Y,
        let ρp := consList (cg.pAsBase.map (interp V σ)) σ
        ∀ fs : List V, fs.length = nFj →
          ∀ q, q < (cg.D.resIdx ψC cD j).length →
            interp V (consList fs (cg.D.frame ψC ρp Y)) ((cg.D.resIdx ψC cD j).getD q default) =
            interp V (consList fs (contExtFrame cg.D ψC cg.pAsBase cg.grpNames.length cg.idxInD σ Y))
              (resAs.getD q default)) ∧
      (∀ e ∈ resAs, NoBVar (cg.pfExt.ctx.isHolePos (cg.pfExt.ctx.hi + nFj)) e) ∧
      (∀ τ₁ τ₂, cg.pfExt.R τ₁ τ₂ →
        HoldsLe (cg.pfExt.ctx.holeQ cg.pfExt.ctx.hi) τ₁ τ₂ →
        ∀ fs : List V, SpineFit τ₁ nfAs fs → SpineFit τ₂ nfAs fs) := by
  let _ := hsort
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  let ψC := Level.substFn φ cg.lpsC cg.us
  let cD := cg.idxInD cL
  let nG := cg.grpNames.length
  obtain ⟨hcD, hEqD⟩ := cg.hIdxInD cL hcL
  obtain ⟨cvCm, capsCm, hfm', hlps⟩ := hMemInfo
  have hfmD : env.find? (cg.D.member cD) = some (.indInfo cvCm capsCm) := by rwa [hEqD]
  have hctx'Hi : cg.pfExt.ctx.hi = pfBase.ctx.hi + nG := by
    rw [cg.hPfExtCtx, PosCtx.hi_pushCont, cg.hCIdxsLen]
  -- Step 1: unpack `cg.hCtorReads` and `cg.hOwn.lvlNodup`
  obtain ⟨cv', nPc', nF', hfcj', hcvNf, hmemLps, _, A_cj, hA_cj, hOcc, hAψ⟩ :=
    cg.hCtorReads.2 cD hcD j hj
  rw [hkeyEq] at hfcj
  have hfcjEq := hfcj.symm.trans hfcj'
  obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfcjEq)
  have hcvLps : cvCj.levelParams = cg.lpsC := by
    obtain ⟨cvm, capsm, hfm2, hle⟩ := hmemLps cD hcD
    rw [hfmD] at hfm2
    obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfm2)
    exact hle.symm.trans hlps
  have hlpsNd : cg.lpsC.Nodup := by
    obtain ⟨cvm, capsm, hfm2, hnd2⟩ := cg.hOwn.lvlNodup cD hcD
    rw [hfmD] at hfm2
    obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfm2)
    rwa [← hlps]
  obtain ⟨hpLenD, hfLenD, ab, Tys, hAden, habLen, hTysLen, hTysMem, hFeqOn⟩ := hAψ ψC
  -- Step 2: link `instCur` to `A_cj` via `uNestCrest_eq_replaceFVars_canon`
  let holes : List (Expr md) :=
    (List.range nG).map fun c' => .fvar (pfBase.ctx.hi + c') (cg.instTys.getD c' default)
  let permHoles : List (Expr md) :=
    (List.range cg.D.k).map fun m' => holes.getD (cg.idxInGrp m') default
  have hperm : ∀ m' x, m' < cg.D.names.length → cg.D.names[m']? = some x →
      ∀ g, cg.grpNames.findIdx? (· == x) = some g → permHoles[m']? = holes[g]? := by
    intro m' x hm hx g hg
    have hmK : m' < cg.D.k := cg.hDlen ▸ hm
    have hmx : cg.D.member m' = x := by simp [LfpDatum.member, List.getD_eq_getElem?_getD, hx]
    obtain ⟨hgLt, hgGet⟩ := findIdx?_eq_some_getElem hg
    obtain ⟨hidxLt, hidxEq⟩ := cg.hIdxInGrp m' hmK
    have hgEq : cg.idxInGrp m' = g := by
      have h1 : cg.grpNames[cg.idxInGrp m']'hidxLt = cg.grpNames[g]'hgLt := by
        have hL : cg.grpNames.getD (cg.idxInGrp m') default = x := hidxEq.trans hmx
        have hR : cg.grpNames[g]'hgLt = x := Option.some.inj ((List.getElem?_eq_getElem hgLt).symm.trans hgGet)
        rw [hR, ← hL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt]; rfl
      exact nodup_getElem_inj cg.hGrpNodup _ _ h1
    have hholesLen : holes.length = nG := by simp [holes]
    simp only [permHoles, List.getElem?_map, List.getElem?_range hmK, Option.map_some, hgEq,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g < holes.length), Option.getD_some]
  have hA_cj' : uNestCanonCrest cg.D.names (cg.lpsC.map .param) cg.pArgs.length cvCj.type = some A_cj := by
    rwa [cg.hPLen, ← hcvLps]
  have hcrest' : uNestCrest cg.grpNames cg.us cg.pArgs holes
      (cvCj.type.instantiateLevelParams cg.lpsC cg.us) = some instCur := by
    rwa [← hcvLps]
  have hInstEq : instCur = uReplaceFVars (uNestKeyMap cg.pArgs permHoles)
      (A_cj.instantiateLevelParams cg.lpsC cg.us) :=
    uNestCrest_eq_replaceFVars_canon hlpsNd cg.hUsLen (by simp [holes, nG]) hcvNf cg.hGrpIffD
      hperm hA_cj' hOcc hcrest'
  have hwfCj := m.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfcj')
  have hA_fv_lb : (∀ idx ty, (idx, ty) ∈ A_cj.fvarLeaves → idx < cg.nPc + cg.D.k) ∧
      A_cj.looseBVarsBounded 0 = true := by
    simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
    obtain ⟨e0, he0, rfl⟩ := hA_cj
    have he0Fv : ∀ idx ty, (idx, ty) ∈ e0.fvarLeaves → idx < cg.nPc + cg.D.k := by
      intro idx ty hm
      rcases uInstPisWith_fvarLeaves (uNestPhs cg.nPc) he0 (idx, ty) hm with h1 | ⟨a, ha, h1⟩
      · rw [fvarLeaves_eq_nil_of_not_hasFvar hcvNf] at h1; exact nomatch h1
      · exact Nat.lt_of_lt_of_le (uNestPhs_fvarLeaves_lt a ha idx ty h1) (Nat.le_add_right _ _)
    have he0Lb : e0.looseBVarsBounded 0 = true :=
      uInstPisWith_looseBVarsBounded (uNestPhs cg.nPc)
        (fun a ha => by simp only [uNestPhs, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl)
        hwfCj.2.2.2.1 he0
    refine ⟨uReplaceApps_fvarLeaves_lt (fun _ _ r hsub idx ty hm => ?_) he0Fv,
      uReplaceApps_looseBVarsBounded (fun _ _ r hsub => ?_) he0Lb⟩
    · simp only [uNestCanonSub] at hsub
      split at hsub
      · simp only [Option.map_eq_some_iff] at hsub
        obtain ⟨m', hm', rfl⟩ := hsub
        simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, _⟩ := Prod.mk.inj hm
        have hlt := (findIdx?_eq_some_getElem hm').1; rw [cg.hDlen] at hlt; omega
      · exact nomatch hsub
    · simp only [uNestCanonSub] at hsub
      split at hsub
      · simp only [Option.map_eq_some_iff] at hsub; obtain ⟨_, _, rfl⟩ := hsub; rfl
      · exact nomatch hsub
  -- Step 3: `Rules.Frame`, `CtxOkPrefix`, `cura`, `hgCur`
  let instTysLifted : List AnnotTerm :=
    (List.range nG).map fun g => (cg.instTysAs.getD g default).liftN g 0
  have hΔ'Eq : cg.pfExt.Δ = instTysLifted.reverse ++ pfBase.Δ := cg.hPfExtΔ
  have hΔ'Len : cg.pfExt.Δ.length = pfBase.ctx.hi + nG := by rw [cg.pfExt.hΔLen, hctx'Hi]
  have hKeyMap : ∀ idx r, uNestKeyMap cg.pArgs permHoles idx = some r →
      Rules.Frame (pfBase.ctx.hi + nG) r ∧ CtxOkPrefix m φ (pfBase.ctx.hi + nG) cg.pfExt.Δ r := by
    intro idx r hfi
    simp only [uNestKeyMap] at hfi
    by_cases hil : idx < cg.pArgs.length
    · simp only [hil, ↓reduceIte] at hfi
      have hmemP : r ∈ cg.pArgs := List.mem_of_getElem? hfi
      have hfr := cg.hpFrBase r hmemP
      have hcp := (cg.hpCPBase r hmemP).weaken_append instTysLifted.reverse
      have hlenL : instTysLifted.reverse.length = nG := by simp [instTysLifted]
      rw [hlenL, ← hΔ'Eq] at hcp
      exact ⟨⟨hfr.1.mono (by omega), hfr.2.1, hfr.2.2⟩, hcp⟩
    · simp only [hil, ↓reduceIte] at hfi
      have hmlt : idx - cg.pArgs.length < cg.D.k := Classical.byContradiction fun hge => by
        have hnone : permHoles[idx - cg.pArgs.length]? = none :=
          List.getElem?_eq_none (by simp [permHoles]; omega)
        rw [hnone] at hfi; exact nomatch hfi
      simp only [permHoles, List.getElem?_map, List.getElem?_range hmlt, Option.map_some,
        Option.some.injEq] at hfi
      subst hfi
      let g := cg.idxInGrp (idx - cg.pArgs.length)
      have hgLt : g < nG := (cg.hIdxInGrp _ hmlt).1
      have hholeEq : holes.getD g default = .fvar (pfBase.ctx.hi + g) (cg.instTys.getD g default) := by
        simp [holes, List.getD_eq_getElem?_getD, hgLt]
      rw [hholeEq]
      have hfrI := cg.hInstFr g hgLt
      have hcpI := (cg.hInstCP g hgLt).weaken_append instTysLifted.reverse
      have hlenL : instTysLifted.reverse.length = nG := by simp [instTysLifted]
      rw [hlenL, ← hΔ'Eq] at hcpI
      refine ⟨⟨by simp only [Expr.WScoped]; exact ⟨by omega, hfrI.1.mono (by omega)⟩, rfl, ?_⟩, ?_⟩
      · intro l hl
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl; exact hfrI.2.1; exact hfrI.2.2 l hl
      · refine ⟨hΔ'Len, fun l hl => ?_⟩
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · refine ⟨by omega, hfrI.1.mono (by omega), (cg.instTysAs.getD g default).liftN g 0, ?_, ?_, ?_⟩
          · have h1 := denoteMeta_weaken_add m (φ := φ) g hfrI.1
            rw [(cg.hInstAs g hgLt).1] at h1; simpa using h1
          · rw [show pfBase.ctx.hi + nG - 1 - (pfBase.ctx.hi + g) = nG - 1 - g by omega, hΔ'Eq]
            rw [List.getElem?_append_left (by simp [instTysLifted]; omega)]
            rw [List.getElem?_reverse (by simp [instTysLifted]; omega)]
            simp [instTysLifted, show nG - 1 - (nG - 1 - g) = g by omega, hgLt]
          · intro τ hτ
            have hdrop : (cg.pfExt.Δ.drop (pfBase.ctx.hi + nG - (pfBase.ctx.hi + g))).drop g = pfBase.Δ := by
              rw [List.drop_drop, show pfBase.ctx.hi + nG - (pfBase.ctx.hi + g) + g = nG by omega, hΔ'Eq]
              simp [instTysLifted]
            have hsatB : Sat V pfBase.Δ (shiftFrame g τ) := by rw [← hdrop]; exact sat_drop hτ
            have hwd0 := (cg.hInstAs g hgLt).2.1 (shiftFrame g τ) hsatB
            have hsh : shiftE g 0 τ = shiftFrame g τ := by funext idx'; simp [shiftE, shiftFrame]
            exact ⟨by rw [WellDenoted_liftN, hsh]; exact hwd0.1,
                   by rw [AnnotValid_liftN, hsh]; exact hwd0.2⟩
        · exact hcpI.2 l hl
  have hKeyTot : ∀ idx, idx < cg.nPc + cg.D.k → (uNestKeyMap cg.pArgs permHoles idx).isSome = true := by
    intro idx hidx; simp only [uNestKeyMap]
    by_cases hil : idx < cg.pArgs.length
    · simp [hil]
    · simp only [hil, ↓reduceIte]
      have : idx - cg.pArgs.length < permHoles.length := by simp [permHoles]; have := cg.hPLen; omega
      simp [this]
  have hA_inst_fv : ∀ idx ty, (idx, ty) ∈ (A_cj.instantiateLevelParams cg.lpsC cg.us).fvarLeaves →
      idx < cg.nPc + cg.D.k := fvarLeaves_instantiateLevelParams_lt hA_fv_lb.1
  have hfrCur : Rules.Frame (pfBase.ctx.hi + nG) instCur := by
    rw [hInstEq]
    refine ⟨uReplaceFVars_wscoped (fun idx r hr => (hKeyMap idx r hr).1.1) (fun idx ty hm hnone => by
        have := hKeyTot idx (hA_inst_fv idx ty hm); rw [hnone] at this; exact nomatch this),
      uReplaceFVars_looseBVarsBounded (fun idx r hr => (hKeyMap idx r hr).1.2.1)
        (looseBVarsBounded_instantiateLevelParams hA_fv_lb.2),
      fun l hl => ?_⟩
    obtain ⟨idx, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hA_inst_fv hl
    exact (hKeyMap idx r hfi).1.2.2 l hlr
  have hCPCur : CtxOkPrefix m φ (pfBase.ctx.hi + nG) cg.pfExt.Δ instCur := by
    rw [hInstEq]
    refine ⟨hΔ'Len, fun l hl => ?_⟩
    obtain ⟨idx, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hA_inst_fv hl
    exact (hKeyMap idx r hfi).2.2 l hlr
  have hCCur : CtxOk m φ (pfBase.ctx.hi + nG) cg.pfExt.Δ instCur := hCPCur.toCtxOk
  obtain ⟨cura, hcura⟩ := hJ.accepted φ hinfer hfrCur.1 hfrCur.2.1 hfrCur.2.2
  obtain ⟨tya, htya⟩ := hJ.reads φ hinfer hfrCur.1 hfrCur.2.1 hfrCur.2.2 hCCur hcura
  have hInfCur := hJ.infer φ hinfer hfrCur.1 hfrCur.2.1 hfrCur.2.2 hCCur hcura htya
  have hgCur : Rules.Graded V cg.pfExt.Δ cura := fun τ hτ => hInfCur.1 τ hτ
  -- Step 4: `posTeleD_redJ_graded` + `posTeleD_redJ_full` (for `resArgs` WScoped)
  have hpt' : PosTeleD (rulesJW (md := md)) env cg.pfExt.ctx cg.pfExt.ctx.hi nFj 0
      instCur ords nfs (pfBase.ctx.totalHoles + cL) resArgs := by rwa [hctx'Hi]
  obtain ⟨abB, hdB, domAs, nfAs, resAs, hcuraEq, hmapB, hdomLen, hnfLen, hresLen0,
      hFeqB, hstepB, hresSpB⟩ :=
    posTeleD_redJ_graded hJ hpt' (by rwa [Nat.add_zero, hctx'Hi])
      (by rwa [Nat.add_zero, hctx'Hi]) (by rwa [Nat.add_zero, hctx'Hi]) hgCur
  obtain ⟨_, _, _, _, resAsF, _, _, _, _, _, _, _, hresSpF, hresWsB⟩ :=
    posTeleD_redJ_full hJ hpt' (by rwa [Nat.add_zero, hctx'Hi])
      (by rwa [Nat.add_zero, hctx'Hi]) (by rwa [Nat.add_zero, hctx'Hi]) hgCur
  have hresEqF : resAs = resAsF := denoteMetaSpine_det hresSpB hresSpF
  have hresLen : resAs.length = (cg.D.ids cD ψC).length := by
    rw [hresLen0, cg.hPfExtCtx, PosCtx.holeAr_pushCont_add, cg.hCIdxsEq cL hcL]
  have hresArgsLen : resArgs.length = (cg.D.ids cD ψC).length := by
    rw [denoteMetaSpine_length_eq hresSpB, hresLen]
  have hresALen : (cg.D.resIdx ψC cD j).length = resArgs.length := by
    have hpLenEq := cg.hPLen
    have hfb : ∀ idx, idx < cg.nPc + cg.D.k → nFj + (cg.D.k - 1 - cD) = nFj + (cg.nPc + cg.D.k - 1 - idx) →
        ∃ j' ty', uNestKeyMap cg.pArgs permHoles idx = some (.fvar j' ty') := by
      intro idx hidx hb
      have hiEq : idx = cg.nPc + cD := by omega
      subst hiEq
      have hnotlt : ¬ (cg.nPc + cD < cg.pArgs.length) := by omega
      have hsub : cg.nPc + cD - cg.pArgs.length = cD := by omega
      have hinv : cg.idxInGrp cD = cL := cg.hIdxInvL cL hcL
      refine ⟨pfBase.ctx.hi + cL, cg.instTys.getD cL default, ?_⟩
      simp only [uNestKeyMap, hnotlt, ↓reduceIte, hsub, permHoles, List.getElem?_map]
      rw [List.getElem?_range hcD, Option.map_some, hinv]
      simp only [holes, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (show cL < nG from hcL)]; rfl
    exact denoteMeta_uReplaceFVars_tele_resLen m (by rwa [cg.hPfExtCtx] at hpt') habLen hA_fv_lb.1
      (fun idx r hr => (hKeyMap idx r hr).1.2.1) hfb hInstEq.symm hAden
  -- Step 5: `denoteMeta_uReplaceFVars_tele_agree`
  let ra : Nat → AnnotTerm := fun idx =>
    if idx < cg.nPc then (cg.pAsBase.getD idx default).liftN nG 0
    else .bvar (nG - 1 - cg.idxInGrp (idx - cg.nPc))
  have hraSpec : ∀ idx, idx < cg.nPc + cg.D.k → ∃ r, uNestKeyMap cg.pArgs permHoles idx = some r ∧
      Expr.WScoped (cg.pfExt.ctx.hi + 0) r ∧ r.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ (cg.pfExt.ctx.hi + 0) r = some (ra idx) := by
    have hpLenEq := cg.hPLen
    intro idx hidx
    by_cases hil : idx < cg.nPc
    · have hil' : idx < cg.pArgs.length := by omega
      have hpi : cg.pArgs[idx]? = some (cg.pArgs.getD idx default) := by
        simp [List.getD_eq_getElem?_getD, hil']
      obtain ⟨y, hyGet, hyDen⟩ := denoteMetaSpine_getElem? cg.hpSpBase idx (cg.pArgs.getD idx default) hpi
      have hyEq : y = cg.pAsBase.getD idx default := by simp [List.getD_eq_getElem?_getD, hyGet]
      subst hyEq
      have hfrP := cg.hpFrBase _ (List.mem_of_getElem? hpi)
      refine ⟨cg.pArgs.getD idx default, by simp [uNestKeyMap, hil'],
        hfrP.1.mono (by omega), hfrP.2.1, ?_⟩
      rw [Nat.add_zero, hctx'Hi]
      have h1 := denoteMeta_weaken_add m (φ := φ) nG hfrP.1
      rw [hyDen] at h1; simpa [ra, hil] using h1
    · have hnotlt : ¬ (idx < cg.pArgs.length) := by omega
      have hsub : idx - cg.pArgs.length = idx - cg.nPc := by omega
      have hmK : idx - cg.nPc < cg.D.k := by omega
      let g := cg.idxInGrp (idx - cg.nPc)
      have hgLt : g < nG := (cg.hIdxInGrp _ hmK).1
      have hfrI := cg.hInstFr g hgLt
      refine ⟨.fvar (pfBase.ctx.hi + g) (cg.instTys.getD g default), ?_, ?_, rfl, ?_⟩
      · simp only [uNestKeyMap, hnotlt, ↓reduceIte, hsub, permHoles, List.getElem?_map,
          List.getElem?_range hmK, Option.map_some]
        simp [holes, g, List.getD_eq_getElem?_getD, hgLt]
      · rw [Nat.add_zero, hctx'Hi]
        simpa only [Expr.WScoped] using And.intro (by omega : pfBase.ctx.hi + g < pfBase.ctx.hi + nG)
          (hfrI.1.mono (by omega))
      · rw [Nat.add_zero, hctx'Hi, denoteMeta_fvar]
        simp only [ra, hil, ↓reduceIte, Option.some.injEq, AnnotTerm.bvar.injEq, g]; omega
  have hTeleAgree : ∀ (σ Y : Nat → V),
      let ρp := consList (cg.pAsBase.map (interp V σ)) σ
      let σA := cg.D.frame ψC ρp Y
      let σB := contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y
      (∀ fs : List V, SpineFit σA (ab.map (·.2.2)) fs ↔ SpineFit σB domAs fs) ∧
      (∀ i F_A F_B, (ab.map (·.2.2))[i]? = some F_A → domAs[i]? = some F_B →
        ∀ vs : List V, vs.length = i →
          interp V (consList vs σA) F_A = interp V (consList vs σB) F_B) ∧
      ∀ fs : List V, fs.length = nFj → ∀ q, q < (cg.D.resIdx ψC cD j).length →
        interp V (consList fs σA) ((cg.D.resIdx ψC cD j).getD q default) =
        interp V (consList fs σB) (resAs.getD q default) := by
    intro σ Y
    refine denoteMeta_uReplaceFVars_tele_agree m hpt' habLen hdomLen hmapB
      hresALen (hresLen.trans hresArgsLen.symm)
      hA_fv_lb.1 hraSpec
      (fun idx r hr => ⟨(hKeyMap idx r hr).1.1.mono (by rw [hctx'Hi]; omega), (hKeyMap idx r hr).1.2.1⟩)
      hInstEq.symm hAden (by rw [Nat.add_zero, hctx'Hi, ← hcuraEq]; exact hcura)
      fun idx hidx => ?_
    by_cases hil : idx < cg.nPc
    · simp only [ra, hil, ↓reduceIte]
      have hsh : shiftE nG 0 (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y) = σ := by
        funext j'; simp only [shiftE, Nat.not_lt_zero, ↓reduceIte, contExtFrame]
        rw [consList_get_ge _ σ (j' + nG) (by simp)]; simp [Nat.add_sub_cancel]
      rw [interp_liftN, hsh]
      have hpos : cg.nPc + cg.D.k - 1 - idx = (cg.nPc - 1 - idx) + cg.D.k := by omega
      rw [hpos]; unfold LfpDatum.frame
      rw [consList_get_ge _ _ ((cg.nPc - 1 - idx) + cg.D.k) (by simp)]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
      have hpBaseLen : cg.pAsBase.length = cg.nPc := by rw [← denoteMetaSpine_length_eq cg.hpSpBase, cg.hPLen]
      have hrange : cg.pAsBase.map (interp V σ) =
          (List.range cg.nPc).map fun j' => interp V σ (cg.pAsBase.getD j' default) := by
        apply List.ext_getElem; · simp [hpBaseLen]
        · intro j' h1 _; simp [List.getD_eq_getElem?_getD, show j' < cg.pAsBase.length by simp at h1; omega]
      rw [hrange, consList_range_map_get _ σ cg.nPc idx hil]
    · simp only [ra, hil, ↓reduceIte, interp_bvar]
      let m' := idx - cg.nPc
      have hm' : m' < cg.D.k := by omega
      let g := cg.idxInGrp m'
      have hgLt : g < nG := (cg.hIdxInGrp m' hm').1
      have hposA : cg.nPc + cg.D.k - 1 - idx = cg.D.k - 1 - m' := by omega
      rw [hposA]; unfold LfpDatum.frame contExtFrame
      rw [consList_range_map_get _ _ cg.D.k m' hm', consList_range_map_get _ σ nG g hgLt,
        cg.hIdxInvR m' hm']
  -- Step 6: `hSatDFrame`, `hSpineEquiv`, `TeleSmallOn`, and `posTeleD_spineFit_mono`!
  have hSatDFrame : ∀ σ, Sat V pfBase.Δ σ →
      let ρp := consList (cg.pAsBase.map (interp V σ)) σ
      ∀ Y, InTupleSpace (cg.D.w ψC) cg.D.N (cg.D.idx ψC ρp) Y →
        Sat V (cg.D.params ψC ++ Tys).reverse (cg.D.frame ψC ρp Y) := by
    intro σ hσ ρp Y hY
    have hSatP := (cg.hBaseSat σ hσ).2
    have go : ∀ m', m' ≤ cg.D.k →
        Sat V ((Tys.take m').reverse ++ (cg.D.params ψC).reverse)
          (consList ((List.range m').map (cg.D.holeVal ψC ρp Y)) ρp) := by
      intro m'; induction m' with
      | zero => intro _; simpa [consList] using hSatP
      | succ m' ih =>
        intro hle
        have hprev := ih (by omega)
        have htake : Tys.take (m' + 1) = Tys.take m' ++ [Tys.getD m' default] := by
          rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
          simp [List.getD_eq_getElem?_getD, show m' < Tys.length by omega]
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
        simp only [consList]
        obtain ⟨_, _, _, _, hmem⟩ := hTysMem m' (by omega)
        exact Sat_cons V hprev (hmem ρp Y hSatP hY)
    have hfull := go cg.D.k (Nat.le_refl _)
    rw [List.take_of_length_le (by omega : Tys.length ≤ cg.D.k)] at hfull
    simpa [List.reverse_append, LfpDatum.frame] using hfull
  have hSatExtOf : ∀ σ, pfBase.R σ pfBase.frExt →
      let ρp := consList (cg.pAsBase.map (interp V σ)) σ
      ∀ Y, InTupleSpace (cg.D.w ψC) cg.D.N (cg.D.idx ψC ρp) Y →
        Sat V cg.pfExt.Δ (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y) := by
    intro σ hR ρp Y hY
    have hRE : cg.pfExt.R (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y)
        (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD pfBase.frExt
          (cg.D.carrier ψC (consList (cg.pAsBase.map (interp V pfBase.frExt)) pfBase.frExt))) := by
      rw [cg.hPfExtR]
      exact ⟨σ, pfBase.frExt, Y, _, hR, hY, lfpTuple_mem _ _ _ _, rfl, rfl⟩
    exact (cg.pfExt.hRDom _ _ hRE).1
  have hSpineEquiv : ∀ σ, pfBase.R σ pfBase.frExt →
      let ρp := consList (cg.pAsBase.map (interp V σ)) σ
      ∀ Y, InTupleSpace (cg.D.w ψC) cg.D.N (cg.D.idx ψC ρp) Y →
        ∀ fs : List V, SpineFit (cg.D.frame ψC ρp Y) (cg.D.fields ψC cD j) fs ↔
          SpineFit (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y) nfAs fs := by
    intro σ hR ρp Y hY fs
    have h1 := (FieldsEqOn.spineFit_iff hFeqOn (hSatDFrame σ (pfBase.hRDom _ _ hR).1 Y hY) fs).symm
    have h2 := (hTeleAgree σ Y).1 fs
    have h3 := FieldsEqOn.spineFit_iff hFeqB (hSatExtOf σ hR Y hY) fs
    exact h1.trans (h2.trans h3)
  have hSmall : TeleSmallOn V (cg.D.w ψC) cg.pfExt.R nfAs := by
    let fExact : (Nat → V) → Nat → V := fun τ =>
      let σ := shiftFrame nG τ
      let ρp := consList (cg.pAsBase.map (interp V σ)) σ
      consList ((List.range cg.D.k).map fun m' => τ (nG - 1 - cg.idxInGrp m')) ρp
    have hfExact : ∀ σ Y,
        fExact (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y) =
        cg.D.frame ψC (consList (cg.pAsBase.map (interp V σ)) σ) Y := by
      intro σ Y
      have hsh : shiftFrame nG (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y) = σ := by
        funext j'; simp only [shiftFrame, contExtFrame]
        rw [consList_get_ge _ σ (j' + nG) (by simp)]; simp [Nat.add_sub_cancel]
      simp only [fExact, hsh, LfpDatum.frame]
      congr 1; refine List.map_congr_left fun m' hm' => ?_
      have hmK : m' < cg.D.k := List.mem_range.mp hm'
      have hgLt : cg.idxInGrp m' < nG := (cg.hIdxInGrp m' hmK).1
      simp only [contExtFrame]
      rw [consList_range_map_get _ σ nG (cg.idxInGrp m') hgLt, cg.hIdxInvR m' hmK]
    refine TeleSmallOn.of_fieldsOkB_eq fExact ?_ ?_ (hnfLen.trans hfLenD.symm)
    · intro τ₁ τ₂ hR hw'
      rw [cg.hPfExtR] at hR
      obtain ⟨σ, σ', Y, _, hRb, hY, _, rfl, rfl⟩ := hR
      rw [hfExact σ Y]
      exact cg.hClause.fieldsOk ψC _ (cg.hBaseSat σ (pfBase.hRDom σ σ' hRb).1).2 hw' Y hY cD
        (cg.hDwid.symm ▸ hcD) j hj
    · intro τ₁ τ₂ hR i F F' vs hF hF' hsp
      have hSatT1 : Sat V cg.pfExt.Δ τ₁ := (cg.pfExt.hRDom _ _ hR).1
      rw [cg.hPfExtR] at hR
      obtain ⟨σ, σ', Y, _, hRb, hY, _, rfl, rfl⟩ := hR
      rw [hfExact σ Y] at hsp ⊢
      have hiLt : i < nFj := by
        have := (List.getElem?_eq_some_iff.mp hF).1; omega
      have hDB : domAs[i]? = some (domAs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hDA : (ab.map (·.2.2))[i]? = some ((ab.map (·.2.2))[i]'(by simp [habLen]; omega)) :=
        List.getElem?_eq_getElem (by simp [habLen]; omega)
      have hvsLen : vs.length = i := by
        have hlen1 := SpineFit.length_eq hsp
        have htakeLen : ((cg.D.fields ψC cD j).take i).length = i := by rw [List.length_take]; omega
        omega
      have hspAb : SpineFit (cg.D.frame ψC (consList (cg.pAsBase.map (interp V σ)) σ) Y)
          ((ab.map (·.2.2)).take i) vs := by
        have hFeqTake : FieldsEqOn V (cg.D.params ψC ++ Tys).reverse
            ((ab.map (·.2.2)).take i) ((cg.D.fields ψC cD j).take i) := by
          have go : ∀ (k : Nat) {Δ As Bs : List AnnotTerm},
              FieldsEqOn V Δ As Bs → FieldsEqOn V Δ (As.take k) (Bs.take k) := by
            intro k; induction k with
            | zero => intro _ _ _ _; trivial
            | succ k ih =>
              intro Δ As Bs h0
              cases As with
              | nil => cases Bs with | nil => trivial | cons _ _ => exact h0.elim
              | cons _ _ => cases Bs with | nil => exact h0.elim | cons _ _ => exact ⟨h0.1, ih h0.2⟩
          exact go i hFeqOn
        exact (FieldsEqOn.spineFit_iff hFeqTake (hSatDFrame σ (pfBase.hRDom σ σ' hRb).1 Y hY) vs).mpr hsp
      have hspDom : SpineFit (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ Y) (domAs.take i) vs := by
        refine (spineFit_congr_all (by simp [habLen, hdomLen]) (fun idx as hidx has => ?_) vs).mp hspAb
        have hidxLt : idx < i := by simp [habLen] at hidx; omega
        have hgetA : ((ab.map (·.2.2)).take i).getD idx default = (ab.map (·.2.2))[idx]'(by simp [habLen]; omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidxLt,
            List.getElem?_eq_getElem (by simp [habLen]; omega : idx < (ab.map (·.2.2)).length)]
        have hgetB : (domAs.take i).getD idx default = domAs[idx]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidxLt,
            List.getElem?_eq_getElem (by omega : idx < domAs.length)]
        rw [hgetA, hgetB]
        exact (hTeleAgree σ Y).2.1 idx _ _
          (List.getElem?_eq_getElem (by simp [habLen]; omega)) (List.getElem?_eq_getElem (by omega)) as has
      have hEq1 := (FieldsEqOn.interp_eq_of_spineFit hFeqB hSatT1 i _ F vs hDB hF hspDom).symm
      have hEq2 := (hTeleAgree σ Y).2.1 i _ _ hDA hDB vs hvsLen
      have hEq3 := FieldsEqOn.interp_eq_of_spineFit hFeqOn (hSatDFrame σ (pfBase.hRDom σ σ' hRb).1 Y hY)
        i _ F' vs hDA hF' hspAb
      rw [hEq1, ← hEq2, hEq3]
  have hcov : ContCoverAt m cg.pfExt.ctx φ (spec.resSort.eval φ) :=
    ContCoverAt.ofEnvModelU u fun bs hbs => by rw [cg.pfExt.hCtxSort] at hbs; cases hbs; rfl
  obtain ⟨hFitsMono, hResNb⟩ := posTeleD_spineFit_mono hJ hcov hpt'
    (by rwa [Nat.add_zero, hctx'Hi]) (by rwa [Nat.add_zero, hctx'Hi])
    (fun _ => by rwa [Nat.add_zero, hctx'Hi]) (by rwa [Nat.add_zero, hctx'Hi]) hgCur
    (by simpa only [Nat.add_zero] using cg.pfExt.hRAg) cg.pfExt.hRSymm cg.pfExt.hRDom
    (by simpa only [Nat.add_zero] using cg.pfExt.hRRich) hnfLen (cg.hDw ▸ hSmall)
    (fun i hi => by
      obtain ⟨nf, nfa, h1, h2, h3, h4, _⟩ := hstepB i hi
      exact ⟨nf, nfa, h1, h2, h3, h4⟩)
    (by simpa only [Nat.add_zero] using hresSpB)
    (by simpa only [Nat.add_zero] using hresWsB)
  refine ⟨cura, domAs, nfAs, resAs, hctx'Hi.symm ▸ hfrCur, hctx'Hi.symm ▸ hCPCur,
    hctx'Hi.symm ▸ hcura, hgCur, hdomLen, hnfLen, hresLen, hresALen.trans (hresArgsLen.trans hresLen.symm),
    hFeqB, fun i hi => by
      obtain ⟨nf, nfa, h1, h2, h3, h4, h5⟩ := hstepB i hi
      exact ⟨nf, nfa, h1, h2, by simpa only [Nat.add_zero] using h3,
        by simpa only [Nat.add_zero] using h4, h5⟩,
    hSpineEquiv, fun σ Y => (hTeleAgree σ Y).2.2,
    by simpa only [Nat.add_zero] using hResNb,
    by simpa only [Nat.add_zero] using hFitsMono⟩

/-- Mutual induction motives for `@RecPosTeleD.rec` / `@RecPosContMem.rec`. -/
private def RecExtMotiveField {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (ctx : PosCtx md) (targets : List (Expr md)) (holeCls : Nat → Nat → Prop)
    (dep : Nat) (calleeCls : Nat → Prop) (tl : Nat) (e nf : Expr md) : Prop :=
  ∀ (pf : PosFrame A) (curId curDp off : Nat) (Δa : List AnnotTerm) (ea nfa : AnnotTerm),
    pf.ctx = ctx → pf.targets = targets → pf.holeCls = holeCls →
    dep = pf.ctx.hi + off →
    Δa.length = dep → Δa.drop off = pf.Δ →
    Rules.Frame dep e →
    CtxOkPrefix u.mp.base2 φ dep Δa e →
    denoteMeta u.mp.base2.acval env φ dep e = some ea →
    Rules.Graded V Δa ea →
    denoteMeta u.mp.base2.acval env φ dep nf = some nfa →
    ∀ baseId : Nat, 1 ≤ baseId → curId < baseId →
      ∃ (added : List (ContNode A)) (call : FieldCall),
        FieldCallSynOk A pf off nfa nf calleeCls tl call ∧
        (∀ all : List (ContNode A), SliceAt all baseId added → ParentAt A all curId curDp pf →
          NodeSliceOk A all baseId added ∧
          FieldCallEdgeOk A all curId curDp pf off nfa calleeCls tl call)

private def RecExtMotiveMem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (_ctx ctxBase : PosCtx md) (targetsBase : List (Expr md))
    (holeClsBase : Nat → Nat → Prop) (lpsC : List LevelParam) (nPc : Nat)
    (us : List Level) (pArgs : List (Expr md)) (_bs : Level)
    (grpNames : List (Key md)) (cIdxs : List Nat) (instTys : List (Expr md))
    (grpClsRel : Nat → Nat → Prop) (cL : Nat) : Prop :=
  ∀ (pfBase : PosFrame A) (cg : ContGroupData pfBase) (thisId thisDp : Nat),
    pfBase.ctx = ctxBase → pfBase.targets = targetsBase → pfBase.holeCls = holeClsBase →
    cg.lpsC = lpsC → cg.nPc = nPc → cg.us = us → cg.pArgs = pArgs →
    cg.grpNames = grpNames → cg.cIdxs = cIdxs → cg.instTys = instTys → cg.grpClsRel = grpClsRel →
    cL < cg.grpNames.length →
    ∀ baseId : Nat, 1 ≤ baseId → thisId < baseId →
      ∃ (added : List (ContNode A))
        (ctorsFor : (j : Nat) → j < cg.D.nctors (cg.idxInD cL) → ContCtorNode A cg cL j),
        ∀ all : List (ContNode A), SliceAt all baseId added → ParentAt A all thisId thisDp cg.pfExt →
          NodeSliceOk A all baseId added ∧
          ∀ j hj, ContCtorEdgesOk A all thisId thisDp cg cL j (ctorsFor j hj)

private def RecExtMotiveCtor {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (ctxBase : PosCtx md) (targetsBase : List (Expr md)) (holeClsBase : Nat → Nat → Prop)
    (nPc : Nat) (us : List Level) (pArgs : List (Expr md))
    (grpNames : List (Key md)) (cIdxs : List Nat) (instTys : List (Expr md))
    (grpClsRel : Nat → Nat → Prop) (cL j : Nat) (ctorKey : Key md)
    (_cvCj : ConstantVal md) (_nFj : Nat) : Prop :=
  ∀ (pfBase : PosFrame A) (cg : ContGroupData pfBase) (thisId thisDp : Nat),
    pfBase.ctx = ctxBase → pfBase.targets = targetsBase → pfBase.holeCls = holeClsBase →
    cg.nPc = nPc → cg.us = us → cg.pArgs = pArgs →
    cg.grpNames = grpNames → cg.cIdxs = cIdxs → cg.instTys = instTys → cg.grpClsRel = grpClsRel →
    cL < cg.grpNames.length →
    j < cg.D.nctors (cg.idxInD cL) →
    ctorKey = cg.D.ctorName (cg.idxInD cL) j →
    (∃ cvCm capsCm, env.find? (cg.grpNames.getD cL default) = some (.indInfo cvCm capsCm) ∧
      cvCm.levelParams = cg.lpsC) →
    ∀ baseId : Nat, 1 ≤ baseId → thisId < baseId →
      ∃ (added : List (ContNode A)) (cn : ContCtorNode A cg cL j),
        ∀ all : List (ContNode A), SliceAt all baseId added → ParentAt A all thisId thisDp cg.pfExt →
          NodeSliceOk A all baseId added ∧
          ContCtorEdgesOk A all thisId thisDp cg cL j cn

private def RecExtMotiveTele {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (ctx : PosCtx md) (targets : List (Expr md)) (holeCls : Nat → Nat → Prop)
    (base nF j0 : Nat) (cur : Expr md) (_ords : List Bool) (nfs : List (Expr md))
    (fieldCalls : List ((Nat → Prop) × Nat)) (_mm : Nat) (_resArgs : List (Expr md)) : Prop :=
  ∀ (pf : PosFrame A) (curId curDp : Nat) (Δa : List AnnotTerm) (cura : AnnotTerm) (nfAs : List AnnotTerm),
    pf.ctx = ctx → pf.targets = targets → pf.holeCls = holeCls →
    base = pf.ctx.hi →
    Δa.length = pf.ctx.hi + j0 → Δa.drop j0 = pf.Δ →
    Rules.Frame (pf.ctx.hi + j0) cur →
    CtxOkPrefix u.mp.base2 φ (pf.ctx.hi + j0) Δa cur →
    denoteMeta u.mp.base2.acval env φ (pf.ctx.hi + j0) cur = some cura →
    Rules.Graded V Δa cura →
    nfAs.length = nF →
    (∀ i, i < nF → ∃ nf nfa,
      nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
      denoteMeta u.mp.base2.acval env φ (pf.ctx.hi + j0 + i) nf = some nfa) →
    ∀ baseId : Nat, 1 ≤ baseId → curId < baseId →
      ∃ (added : List (ContNode A)) (calls : List FieldCall),
        calls.length = nF ∧
        fieldCalls.length = nF ∧
        (∀ i, i < nF → ∃ nf nfa fc,
          nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧ fieldCalls[i]? = some fc ∧
          FieldCallSynOk A pf (j0 + i) nfa nf fc.1 fc.2 (calls.getD i .none)) ∧
        ∀ all : List (ContNode A), SliceAt all baseId added → ParentAt A all curId curDp pf →
          NodeSliceOk A all baseId added ∧
          ∀ i, i < nF → ∃ nfa fc,
            nfAs[i]? = some nfa ∧ fieldCalls[i]? = some fc ∧
            FieldCallEdgeOk A all curId curDp pf (j0 + i) nfa fc.1 fc.2 (calls.getD i .none)

/-- Step handler for `RecPosFieldD.pi`. -/
private theorem recExt_step_pi {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {dep : Nat} {calleeCls : Nat → Prop} {tl : Nat}
    {e dom body bodyNf : Expr md} {mb : BinderMeta}
    (hw : (rulesJW (md := md)).whnf env dep e (.forallE dom body mb))
    (hnf : exprNoFvarIn ctx.nP ctx.hi dom = true)
    (hbody : RecPosFieldD (rulesJW (md := md)) env spec w.g w.memberSynTys ctx targets holeCls
      (dep + 1) calleeCls tl (body.instantiate1 (.fvar dep dom)) bodyNf)
    (ih : RecExtMotiveField A ctx targets holeCls (dep + 1) calleeCls tl
      (body.instantiate1 (.fvar dep dom)) bodyNf) :
    RecExtMotiveField A ctx targets holeCls dep calleeCls (tl + 1) e (.forallE dom (bodyNf.abstract1 dep) mb) := by
  intro pf curId curDp off Δa ea nfa hctx htargs hhc hdep hΔlen hΔdrop hfrE hCPE hea hgE hnfDen
    baseId hbase hcurLt
  subst hctx; subst htargs; subst hhc
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  obtain ⟨hfrP, hsubP, pa, hpa, hgP, _⟩ := hJ.whnf φ hw hfrE hCPE.toCtxOk hea hgE
  obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hpa
  have hCPP : CtxOkPrefix m φ dep Δa (.forallE dom body mb) := hCPE.of_subset hsubP
  have hCPDom : CtxOkPrefix m φ dep Δa dom := hCPP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
  have hCPBody : CtxOkPrefix m φ dep Δa body := hCPP.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
  have hwsP : Expr.WScoped dep dom ∧ Expr.WScoped dep body := by simpa only [Expr.WScoped] using hfrP.1
  have hfrDom : Rules.Frame dep dom :=
    ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfrP.2.1).1, fun l hl => hfrP.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
  have hgDom : Rules.Graded V Δa da := fun τ hτ =>
    ⟨(WellDenoted_pi V τ _ _ da ba ▸ (hgP τ hτ).1).1,
     (AnnotValid_pi V τ _ _ da ba ▸ (hgP τ hτ).2).1⟩
  have hgBody : Rules.Graded V (da :: Δa) ba := fun τ hτ => by
    have h0 : τ 0 ∈ˢ interp V (fun j => τ (j + 1)) da := by have := hτ 0 da rfl; simpa using this
    have htl : Sat V Δa (fun j => τ (j + 1)) := Sat_tail hτ
    have hcons : cons (τ 0) (fun j => τ (j + 1)) = τ := by funext j; cases j <;> rfl
    have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hgP _ htl).1).2 (τ 0) h0
    have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hgP _ htl).2).2.1 (τ 0) h0
    rw [hcons] at h1 h2; exact ⟨h1, h2⟩
  have hfrOpen : Rules.Frame (dep + 1) (body.instantiate1 (.fvar dep dom)) := by
    refine ⟨hwsP.1.instantiate1 0 hwsP.2,
      Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrP.2.1).2, fun l hl => ?_⟩
    rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
    · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
    · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact hfrDom.2.1
      · exact hfrP.2.2 l (by simp [Expr.fvarLeaves, hl'])
  have hCPOpen : CtxOkPrefix m φ (dep + 1) (da :: Δa) (body.instantiate1 (.fvar dep dom)) :=
    CtxOkPrefix.open hCPBody hCPDom hwsP.1 hda hgDom
  obtain ⟨hfrBodyNf, _, bodyNfA, hbodyNfDen, _, _⟩ :=
    posFieldD_redJ hJ hbody.toPosFieldD hfrOpen hCPOpen.toCtxOk hba hgBody
  have hnfaEq : nfa = .pi 0 (pwBit φ mb.pw) da bodyNfA := by
    rw [denoteMeta_forallE, hda] at hnfDen
    have hinstDen : denoteMeta m.acval env φ (dep + 1)
        ((bodyNf.abstract1 dep).instantiate1 (.fvar dep dom)) = some bodyNfA :=
      (denoteMeta_of_exprEqPW (exprEqPW_instantiate1_abstract1 dep dom bodyNf 0 hfrBodyNf.2.1)).trans hbodyNfDen
    rw [hinstDen] at hnfDen; exact (Option.some.inj hnfDen).symm
  have hDomNoBv : NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + 0)) da := by
    have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega) hda hwsP.1 hnf
    unfold PosCtx.isHolePos; simpa [hdep] using h1
  have hInstWs : Expr.WScoped (dep + 1) ((bodyNf.abstract1 dep).instantiate1 (.fvar dep dom)) := by
    have habWs : Expr.WScoped dep (bodyNf.abstract1 dep) := by
      have go : ∀ (k : Nat) (e0 : Expr md), Expr.WScoped (dep + 1) e0 → Expr.WScoped dep (e0.abstract1 dep k) := by
        intro k e0; induction e0 generalizing k with
        | bvar _ | sort _ | const _ _ | lit _ => intro _; simp only [Expr.abstract1, Expr.WScoped]
        | fvar i ty =>
          intro h0; simp only [Expr.abstract1]
          split
          · simp only [Expr.WScoped]
          · next hne =>
            simp only [Expr.WScoped] at h0 ⊢
            exact ⟨by omega, h0.2⟩
        | app _ _ ih1 ih2 => intro h0; simp only [Expr.abstract1, Expr.WScoped] at h0 ⊢; exact ⟨ih1 k h0.1, ih2 k h0.2⟩
        | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
          intro h0; simp only [Expr.abstract1, Expr.WScoped] at h0 ⊢; exact ⟨ih1 k h0.1, ih2 (k + 1) h0.2⟩
        | letE _ _ _ _ ih1 ih2 ih3 =>
          intro h0; simp only [Expr.abstract1, Expr.WScoped] at h0 ⊢; exact ⟨ih1 k h0.1, ih2 k h0.2.1, ih3 (k + 1) h0.2.2⟩
        | proj _ _ _ ih1 => intro h0; simp only [Expr.abstract1, Expr.WScoped] at h0 ⊢; exact ih1 k h0
      exact go 0 bodyNf hfrBodyNf.1
    exact hwsP.1.instantiate1 0 habWs
  obtain ⟨added, call0, hSyn0, hEdge0⟩ := ih pf curId curDp (off + 1) (da :: Δa) ba bodyNfA
    rfl rfl rfl (by omega) (by simp [hΔlen]) (by simp [hΔdrop]) hfrOpen hCPOpen hba hgBody hbodyNfDen
    baseId hbase hcurLt
  cases call0 with
  | none =>
    refine ⟨added, .none, hSyn0, fun all hsl hpar => ?_⟩
    exact ⟨(hEdge0 all hsl hpar).1, trivial⟩
  | hole hIdx tl' xBs iAs =>
    obtain ⟨rfl, hhLt, hxLen, hiLen, hbnfaEq, hcls, hxNb, hiNb, xsTail, leafTail, hty, iArgs,
      hopTail, hleafTail, hxDomDen, hiSp, hiWs, hiArgsLen⟩ := hSyn0
    have hEqInst := exprEqPW_instantiate1_abstract1 dep dom bodyNf 0 hfrBodyNf.2.1
    have hopTail' : openPisAtFvars tl' bodyNf (dep + 1) = some (xsTail, leafTail) := by
      rwa [show dep + 1 = pf.ctx.hi + (off + 1) by omega]
    obtain ⟨xs1, leaf1, hop1, hxs1Len, hxs1Eq, hleaf1Eq⟩ :=
      openPisAtFvars_exprEqPW tl' hEqInst hopTail'
    have hfn1 : leaf1.getAppFn = .fvar (spec.nP + hIdx) (leaf1.getAppFn.fvarTypeD) := by
      have hfnEq := hleaf1Eq.getAppFn_getAppArgs.1
      rw [hleafTail, getAppFn_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)] at hfnEq
      cases hlf : leaf1.getAppFn with
      | fvar k ty => rw [hlf] at hfnEq; change k = spec.nP + hIdx at hfnEq; rw [hfnEq]; rfl
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hlf] at hfnEq; exact hfnEq.elim
    have hargs1Eq := hleaf1Eq.getAppFn_getAppArgs.2
    rw [hleafTail, getAppArgs_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)] at hargs1Eq
    have hleaf1Form : leaf1 = Expr.mkAppN (.fvar (spec.nP + hIdx) leaf1.getAppFn.fvarTypeD) leaf1.getAppArgs := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs leaf1, hfn1]
    have hiSp1 : DenoteMetaSpine m.acval env φ (pf.ctx.hi + off + (tl' + 1)) leaf1.getAppArgs iAs := by
      have go : ∀ {as bs : List (Expr md)} {ys : List AnnotTerm},
          as.length = bs.length →
          (∀ (q : Nat) a b, as[q]? = some a → bs[q]? = some b → ExprEqPW a b) →
          DenoteMetaSpine m.acval env φ (pf.ctx.hi + off + (tl' + 1)) bs ys →
          DenoteMetaSpine m.acval env φ (pf.ctx.hi + off + (tl' + 1)) as ys := by
        intro as bs ys hlen hall hsp
        induction hsp generalizing as with
        | nil => cases as with | nil => exact .nil | cons _ _ => simp at hlen
        | cons hx hrest ih =>
          cases as with
          | nil => simp at hlen
          | cons a as =>
            have h0 := hall 0 a _ rfl rfl
            exact .cons ((denoteMeta_of_exprEqPW h0).trans hx)
              (ih (by simpa using hlen) fun q a' b' h1 h2 => hall (q + 1) a' b' (by simpa using h1) (by simpa using h2))
      exact go hargs1Eq.1 hargs1Eq.2 (by rwa [show pf.ctx.hi + off + (tl' + 1) = pf.ctx.hi + (off + 1) + tl' by omega])
    have hiWs1 : ∀ a ∈ leaf1.getAppArgs, Expr.WScoped (pf.ctx.hi + off + (tl' + 1)) a := by
      have hwsLeaf1 : Expr.WScoped (dep + 1 + tl') leaf1 := (openPisAtFvars_WScoped hop1 hInstWs).2
      rw [hleaf1Form] at hwsLeaf1
      have h1 := wscoped_mkAppN_args hwsLeaf1
      rwa [show dep + 1 + tl' = pf.ctx.hi + off + (tl' + 1) by omega] at h1
    refine ⟨added, .hole hIdx (tl' + 1) ((0, pwBit φ mb.pw, da) :: xBs) iAs, ?_, fun all hsl hpar => ?_⟩
    · refine ⟨rfl, hhLt, by simp [hxLen], hiLen, ?_, hcls, ?_, ?_,
        .fvar dep dom :: xs1, leaf1, leaf1.getAppFn.fvarTypeD, leaf1.getAppArgs, ?_, hleaf1Form, ?_,
        hiSp1, hiWs1, hargs1Eq.1.trans hiArgsLen⟩
      · rw [hnfaEq, hbnfaEq]; simp only [mkPisAV]
        rw [show pf.ctx.hi + (off + 1) + tl' - 1 - (spec.nP + hIdx) =
          pf.ctx.hi + off + (tl' + 1) - 1 - (spec.nP + hIdx) by omega]
      · intro q p hq
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq; exact hDomNoBv
        | succ q =>
          have h1 := hxNb q p (by simpa using hq)
          rwa [show pf.ctx.hi + (off + 1) + q = pf.ctx.hi + off + (q + 1) by omega] at h1
      · intro a ha
        have h1 := hiNb a ha
        rwa [show pf.ctx.hi + (off + 1) + tl' = pf.ctx.hi + off + (tl' + 1) by omega] at h1
      · simp only [openPisAtFvars, ← hdep, hop1]
      · intro q fv p h1 h2
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; simp only [Expr.fvarTypeD, ← hdep]; exact hda
        | succ q =>
          simp only [List.getElem?_cons_succ] at h1 h2
          have hqLt : q < xsTail.length := by
            have := (List.getElem?_eq_some_iff.mp h1).1
            rw [openPisAtFvars_length hopTail]; omega
          have hgetT : xsTail[q]? = some xsTail[q] := List.getElem?_eq_getElem hqLt
          have hEqD := hxs1Eq q fv xsTail[q] h1 hgetT
          have hdenT := hxDomDen q xsTail[q] p hgetT h2
          rw [show pf.ctx.hi + off + (q + 1) = pf.ctx.hi + (off + 1) + q by omega]
          exact (denoteMeta_of_exprEqPW hEqD).trans hdenT
    · exact ⟨(hEdge0 all hsl hpar).1, trivial⟩
  | cont childId cC tl' xBs pAs iAs =>
    obtain ⟨rfl, hxLen, hxNb, hiNb, C, us, pArgs, iArgs, xsTail, leafTail,
      hopTail, hleafTail, hxDomDen, hiSp, hiWs, hClLen⟩ := hSyn0
    have hEqInst := exprEqPW_instantiate1_abstract1 dep dom bodyNf 0 hfrBodyNf.2.1
    have hopTail' : openPisAtFvars tl' bodyNf (dep + 1) = some (xsTail, leafTail) := by
      rwa [show dep + 1 = pf.ctx.hi + (off + 1) by omega]
    obtain ⟨xs1, leaf1, hop1, _, hxs1Eq, hleaf1Eq⟩ :=
      openPisAtFvars_exprEqPW tl' hEqInst hopTail'
    have hfn1 : ∃ us1, leaf1.getAppFn = .const C us1 := by
      have hfnEq := hleaf1Eq.getAppFn_getAppArgs.1
      rw [hleafTail, getAppFn_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)] at hfnEq
      cases hlf : leaf1.getAppFn with
      | const C' us' =>
        rw [hlf] at hfnEq; obtain ⟨rfl, _, _⟩ := hfnEq; exact ⟨us', rfl⟩
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hlf] at hfnEq; exact hfnEq.elim
    obtain ⟨us1, hfn1⟩ := hfn1
    have hargs1Eq := hleaf1Eq.getAppFn_getAppArgs.2
    rw [hleafTail, getAppArgs_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)] at hargs1Eq
    let pArgs1 := leaf1.getAppArgs.take pArgs.length
    let iArgs1 := leaf1.getAppArgs.drop pArgs.length
    have hleaf1Form : leaf1 = Expr.mkAppN (.const C us1) (pArgs1 ++ iArgs1) := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs leaf1, hfn1]
      rw [List.take_append_drop]
    have hpArgs1Len : pArgs1.length = pArgs.length := by
      simp [pArgs1, hargs1Eq.1]
    have hiArgs1Len : iArgs1.length = iArgs.length := by
      simp [iArgs1, hargs1Eq.1]
    have hiSp1 : DenoteMetaSpine m.acval env φ (pf.ctx.hi + off + (tl' + 1)) iArgs1 iAs := by
      have go : ∀ {as bs : List (Expr md)} {ys : List AnnotTerm},
          as.length = bs.length →
          (∀ (q : Nat) a b, as[q]? = some a → bs[q]? = some b → ExprEqPW a b) →
          DenoteMetaSpine m.acval env φ (pf.ctx.hi + off + (tl' + 1)) bs ys →
          DenoteMetaSpine m.acval env φ (pf.ctx.hi + off + (tl' + 1)) as ys := by
        intro as bs ys hlen hall hsp
        induction hsp generalizing as with
        | nil => cases as with | nil => exact .nil | cons _ _ => simp at hlen
        | cons hx hrest ih =>
          cases as with
          | nil => simp at hlen
          | cons a as =>
            exact .cons ((denoteMeta_of_exprEqPW (hall 0 a _ rfl rfl)).trans hx)
              (ih (by simpa using hlen) fun q a' b' h1 h2 => hall (q + 1) a' b' (by simpa using h1) (by simpa using h2))
      refine go hiArgs1Len (fun q a b ha hb => ?_)
        (by rwa [show pf.ctx.hi + off + (tl' + 1) = pf.ctx.hi + (off + 1) + tl' by omega])
      rw [List.getElem?_drop] at ha
      refine hargs1Eq.2 (pArgs.length + q) a b ha ?_
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hb
    have hiWs1 : ∀ a ∈ iArgs1, Expr.WScoped (pf.ctx.hi + off + (tl' + 1)) a := by
      have hwsLeaf1 : Expr.WScoped (dep + 1 + tl') leaf1 := (openPisAtFvars_WScoped hop1 hInstWs).2
      rw [hleaf1Form] at hwsLeaf1
      intro a ha
      have h1 := wscoped_mkAppN_args hwsLeaf1 a (List.mem_append_right pArgs1 ha)
      rwa [show dep + 1 + tl' = pf.ctx.hi + off + (tl' + 1) by omega] at h1
    refine ⟨added, .cont childId cC (tl' + 1) ((0, pwBit φ mb.pw, da) :: xBs) pAs iAs, ?_,
      fun all hsl hpar => ?_⟩
    · refine ⟨rfl, by simp [hxLen], ?_, ?_, C, us1, pArgs1, iArgs1, .fvar dep dom :: xs1, leaf1,
        by simp only [openPisAtFvars, ← hdep, hop1], hleaf1Form, ?_, hiSp1, hiWs1,
        fun t ht => by obtain ⟨hcT, hpT, hiT⟩ := hClLen t ht; exact ⟨hcT, hpArgs1Len.trans hpT, hiArgs1Len.trans hiT⟩⟩
      · intro q p hq
        cases q with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hq; subst hq; exact hDomNoBv
        | succ q =>
          have h1 := hxNb q p (by simpa using hq)
          rwa [show pf.ctx.hi + (off + 1) + q = pf.ctx.hi + off + (q + 1) by omega] at h1
      · intro a ha
        have h1 := hiNb a ha
        rwa [show pf.ctx.hi + (off + 1) + tl' = pf.ctx.hi + off + (tl' + 1) by omega] at h1
      · intro q fv p h1 h2
        cases q with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; simp only [Expr.fvarTypeD, ← hdep]; exact hda
        | succ q =>
          simp only [List.getElem?_cons_succ] at h1 h2
          have hqLt : q < xsTail.length := by
            have := (List.getElem?_eq_some_iff.mp h1).1
            rw [openPisAtFvars_length hopTail]; omega
          have hgetT : xsTail[q]? = some xsTail[q] := List.getElem?_eq_getElem hqLt
          have hEqD := hxs1Eq q fv xsTail[q] h1 hgetT
          have hdenT := hxDomDen q xsTail[q] p hgetT h2
          rw [show pf.ctx.hi + off + (q + 1) = pf.ctx.hi + (off + 1) + q by omega]
          exact (denoteMeta_of_exprEqPW hEqD).trans hdenT
    · obtain ⟨hSl, _, hch1, hch2, nd, hndGet, hdp, hbaseC, hcCLt, hiAsL, hbnfaEq, hclsRel⟩ :=
        hEdge0 all hsl hpar
      refine ⟨hSl, rfl, hch1, hch2, nd, hndGet, hdp, ?_, hcCLt, hiAsL, ?_, hclsRel⟩
      · rcases hbaseC with ⟨a1, a2, a3, a4, a5, hpLift⟩ | ⟨a1, a2, a3, a4, a5, hpLift⟩
        · exact Or.inl ⟨a1, a2, a3, a4, a5, by rwa [show off + (tl' + 1) = (off + 1) + tl' by omega]⟩
        · exact Or.inr ⟨a1, a2, a3, a4, a5,
            by rwa [show off + (tl' + 1) + (pf.ctx.hi - spec.posCtx.hi) = (off + 1) + tl' + (pf.ctx.hi - spec.posCtx.hi) by omega]⟩
      · rw [hnfaEq, hbnfaEq]; rfl

/-- Step handler for `RecPosFieldD.hole`. -/
private theorem recExt_step_hole {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {dep mIdx : Nat} {calleeCls : Nat → Prop} {e hty : Expr md} {args : List (Expr md)}
    (hw : (rulesJW (md := md)).whnf env dep e (Expr.mkAppN (.fvar (ctx.nP + mIdx) hty) args))
    (hm : mIdx < ctx.totalHoles)
    (har : args.length = ctx.holeAr mIdx)
    (hargs : ∀ a ∈ args, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true)
    (hcl : ∀ t, calleeCls t → holeCls mIdx t) :
    RecExtMotiveField A ctx targets holeCls dep calleeCls 0 e
      (Expr.mkAppN (.fvar (ctx.nP + mIdx) hty) args) := by
  intro pf curId curDp off Δa ea nfa hctx htargs hhc hdep _ _ hfrE hCPE hea hgE hnfDen baseId _ _
  subst hctx; subst htargs; subst hhc
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  obtain ⟨hfrW, _, _, _, _, _⟩ := hJ.whnf φ hw hfrE hCPE.toCtxOk hea hgE
  obtain ⟨fa, iAs, hfa, hiSp, rfl⟩ := denoteMeta_mkAppN_inv hnfDen
  rw [denoteMeta_fvar] at hfa
  obtain rfl := Option.some.inj hfa
  have hargsWs : ∀ a ∈ args, Expr.WScoped (pf.ctx.hi + off + 0) a := by
    simpa [hdep] using wscoped_mkAppN_args hfrW.1
  have hiAsLen : iAs.length = pf.ctx.holeAr mIdx := by rw [← denoteMetaSpine_length_eq hiSp, har]
  have hiNb : ∀ a ∈ iAs, NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + 0)) a := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
    have hqA : q < args.length := by rw [denoteMetaSpine_length_eq hiSp]; exact hq
    obtain ⟨a', ha'Get, ha'Den⟩ := denoteMetaSpine_getElem? hiSp q args[q] (List.getElem?_eq_getElem hqA)
    have hEqA : iAs[q] = a' := Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans ha'Get)
    rw [hEqA]
    have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega) ha'Den
      (by simpa [hdep] using hargsWs args[q] (List.getElem_mem hqA)) (hargs args[q] (List.getElem_mem hqA)).2
    unfold PosCtx.isHolePos; simpa [hdep] using h1
  refine ⟨[], .hole mIdx 0 [] iAs, ?_, fun all _ _ => ⟨NodeSliceOk_nil A all baseId, trivial⟩⟩
  refine ⟨rfl, hm, rfl, hiAsLen, ?_, hcl, (fun _ _ h0 => nomatch h0), hiNb,
    [], Expr.mkAppN (.fvar (spec.nP + mIdx) hty) args, hty, args,
    by rw [pf.hCtxNP]; rfl, rfl, (fun _ _ _ h0 => nomatch h0),
    by simpa [hdep] using hiSp, hargsWs, har⟩
  simp only [mkPisAV, pf.hCtxNP, hdep, Nat.add_zero]

/-- Step handler for `RecPosFieldD.cont`. -/
private theorem recExt_step_cont {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx ctxBase : PosCtx md} {targets targetsBase : List (Expr md)}
    {holeCls holeClsBase grpClsRel : Nat → Nat → Prop}
    {dep cC : Nat} {calleeCls : Nat → Prop} {e : Expr md} {C : Key md}
    {cvC : ConstantVal md} {capsC : IndCaps md}
    {us : List Level} {pArgs iArgs : List (Expr md)}
    {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    (hbase : (ctxBase = ctx ∧ targetsBase = targets ∧ holeClsBase = holeCls) ∨
      (ctxBase = ctx.resetCont ∧ targetsBase = rootMemberTargets spec w.g ∧
        holeClsBase = rootHoleCls spec.members.length))
    (hw : (rulesJW (md := md)).whnf env dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs)))
    (hfC : env.find? C = some (.indInfo cvC capsC))
    (hneQ : C ≠ Ix.Kernel.quotName)
    (hnc : ctx.names.contains C = false)
    (hneAll : capsC.all ≠ [])
    (hus : us.length = cvC.levelParams.length)
    (hnp : pArgs.length = capsC.nparams)
    (hpArgs : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
      exprMemberFree ctx.names d = true)
    (hiArgs : ∀ a ∈ iArgs, exprMemberFree ctx.names a = true ∧ exprNoFvarIn ctx.nP ctx.hi a = true)
    (hsort : ctx.sort = some bs)
    (hnd : grpNames.Nodup)
    (hiff : ∀ x, x ∈ grpNames ↔ x ∈ capsC.all)
    (hcLen : cIdxs.length = grpNames.length)
    (hiLen : instTys.length = grpNames.length)
    (hcC : cC < grpNames.length)
    (hC : grpNames.getD cC default = C)
    (hia : iArgs.length = cIdxs.getD cC 0)
    (hcl : ∀ t, calleeCls t → grpClsRel cC t)
    (hinfFrame : ∃ tyF, (rulesJW (md := md)).infer env ctxBase.hi
      (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF)
    (hmem : ∀ cL, cL < grpNames.length →
      RecPosContMem (rulesJW (md := md)) env spec w.g w.memberSynTys ctx ctxBase targetsBase holeClsBase
        cvC.levelParams capsC.nparams us pArgs bs grpNames cIdxs instTys grpClsRel cL)
    (ihMem : ∀ cL, cL < grpNames.length →
      RecExtMotiveMem A ctx ctxBase targetsBase holeClsBase cvC.levelParams capsC.nparams us pArgs bs
        grpNames cIdxs instTys grpClsRel cL) :
    RecExtMotiveField A ctx targets holeCls dep calleeCls 0 e
      (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) := by
  intro pf curId curDp off Δa ea nfa hctx htargs hhc hdep hΔlen hΔdrop hfrE hCPE hea hgE hnfDen
    baseId hbase1 hcurLt
  subst hctx; subst htargs; subst hhc
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  have hbsEq : bs = spec.resSort := Option.some.inj (hsort.symm.trans pf.hCtxSort)
  subst hbsEq
  have hResetEq : pf.ctx.resetCont = spec.posCtx := by
    cases hce : pf.ctx with
    | mk names nP nIdxs extraArs sort =>
      have h1 := pf.hCtxNames; have h2 := pf.hCtxNP; have h3 := pf.hCtxNIdxs; have h4 := pf.hCtxSort
      rw [hce] at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
  -- Choose `pfBase` and `isReset`
  have hBaseChoice : ∃ (pfBase : PosFrame A) (baseAnc : Nat),
      pfBase.ctx = ctxBase ∧ pfBase.targets = targetsBase ∧ pfBase.holeCls = holeClsBase ∧
      pfBase.ctx.hi ≤ dep ∧ Δa.drop (dep - pfBase.ctx.hi) = pfBase.Δ ∧
      ((baseAnc = curId ∧ pfBase.ctx = pf.ctx ∧ pfBase.R = pf.R ∧ pfBase.frExt = pf.frExt ∧
        pfBase.holeCls = pf.holeCls ∧ dep - pfBase.ctx.hi = off) ∨
       (baseAnc = 0 ∧ pfBase.ctx = spec.posCtx ∧ pfBase.R = (rootPosFrame A).R ∧
        pfBase.frExt = (rootPosFrame A).frExt ∧ pfBase.holeCls = (rootPosFrame A).holeCls ∧
        dep - pfBase.ctx.hi = off + (pf.ctx.hi - spec.posCtx.hi))) := by
    rcases hbase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨pf, curId, rfl, rfl, rfl, by omega, by rw [show dep - pf.ctx.hi = off by omega]; exact hΔdrop,
        Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩⟩
    · have hrootHi : (rootPosFrame A).ctx.hi = spec.posCtx.hi := rfl
      refine ⟨rootPosFrame A, 0, hResetEq.symm, rfl, rfl, by have := pf.hHiGe; omega, ?_,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl, by have := pf.hHiGe; omega⟩⟩
      have hsub : dep - (rootPosFrame A).ctx.hi = off + (pf.ctx.hi - spec.posCtx.hi) := by
        have := pf.hHiGe; omega
      rw [hsub, ← List.drop_drop, hΔdrop]; exact pf.hΔDropRoot
  obtain ⟨pfBase, baseAnc, hBaseCtx, hBaseTargs, hBaseHc, hBaseLe, hΔDropBase, hBaseAlt⟩ := hBaseChoice
  subst hBaseCtx; subst hBaseTargs; subst hBaseHc
  -- Lower `pArgs` from `(dep, Δa)` to `(pfBase.ctx.hi, pfBase.Δ)`
  obtain ⟨hfrW, hsubW, _, _, _, _⟩ := hJ.whnf φ hw hfrE hCPE.toCtxOk hea hgE
  have hCPW : CtxOkPrefix m φ dep Δa (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) :=
    hCPE.of_subset hsubW
  have hpWsBase : ∀ a ∈ pArgs, Expr.WScoped pfBase.ctx.hi a := fun a ha =>
    wscoped_of_fvarsBelow (wscoped_mkAppN_args hfrW.1 a (List.mem_append_left iArgs ha)) (hpArgs a ha).2.1
  have hpFrBase : ∀ a ∈ pArgs, Rules.Frame pfBase.ctx.hi a := fun a ha =>
    ⟨hpWsBase a ha, (hpArgs a ha).1,
     fun l hl => hfrW.2.2 l (fvarLeaves_mkAppN_arg a (List.mem_append_left iArgs ha) l hl)⟩
  have hpCPBase : ∀ a ∈ pArgs, CtxOkPrefix m φ pfBase.ctx.hi pfBase.Δ a := fun a ha => by
    have hSub : Rules.LeavesSub a (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) :=
      fun l hl => fvarLeaves_mkAppN_arg a (List.mem_append_left iArgs ha) l hl
    have h1 := (hCPW.of_subset hSub).drop hBaseLe (hpWsBase a ha)
    rwa [hΔDropBase] at h1
  -- Build `cg : ContGroupData pfBase`
  have hMemStep : ∀ cL, cL < grpNames.length → ∃ cvCm capsCm ibs sM,
      env.find? (grpNames.getD cL default) = some (.indInfo cvCm capsCm) ∧
      cvCm.levelParams = cvC.levelParams ∧
      uInstPisWith pArgs (cvCm.type.instantiateLevelParams cvC.levelParams us) = some (instTys.getD cL default) ∧
      (instTys.getD cL default).stripPis (cIdxs.getD cL 0) = some (ibs, .sort sM) ∧
      (∀ φ' : LevelParam → Nat, Level.eval φ' sM = Level.eval φ' spec.resSort) ∧
      (∀ b ∈ ibs, exprNoFvarIn spec.nP pfBase.ctx.hi b.1 = true) ∧
      (∀ c_cls, grpClsRel cL c_cls →
        c_cls < w.g.cls.length ∧ ∃ ci', w.g.cls[c_cls]? = some ci' ∧
          ci'.ind = grpNames.getD cL default ∧
          RecClassMatchJ (rulesJW (md := md)) env spec w.memberSynTys w.g.params ci'.lvls ci'.ds us
            (pArgs.map (uReplaceFVars (recNfBackMap spec.nP pfBase.ctx.hi pfBase.targets [])))) := by
    intro cL hcL
    match hmem cL hcL with
    | .mk hfm hlps hinst hstrip hsM hibs hrel _ _ =>
      exact ⟨_, _, _, _, hfm, hlps, hinst, hstrip, hsM, by rwa [pf.hCtxNP] at hibs, hrel⟩
  obtain ⟨cg, hcgLps, hcgNPc, hcgUs, hcgPArgs, hcgGrp, hcgCIdxs, hcgInst, hcgRel⟩ :=
    contGroupData_exists pfBase hfC hneQ (pf.hCtxNames ▸ hnc) hneAll rfl rfl hus hnp
      hpFrBase hpCPBase hnd hiff hcLen hiLen hinfFrame hMemStep
  -- Invert `hnfDen` to get `pAs` and `iAs`
  obtain ⟨fa, allAs, hfa, hallSp, rfl⟩ := denoteMeta_mkAppN_inv hnfDen
  have hfaEq : fa = m.acval C (Level.substFn φ cg.lpsC cg.us) := by
    simp only [denoteMeta, hfC, ConstantInfo.toConstantVal, hus, ↓reduceIte, Option.some.injEq] at hfa
    rw [← hfa, hcgLps, hcgUs]
  subst hfaEq
  obtain ⟨pAs, iAs, hallSplit, hpSpDep, hiSpDep⟩ := denoteMetaSpine_append_inv hallSp
  -- Show `pAs = cg.pAsBase.map (·.liftN (dep - pfBase.ctx.hi) 0)`
  have hpAsEq : pAs = cg.pAsBase.map (·.liftN (dep - pfBase.ctx.hi) 0) := by
    have hLiftSp : DenoteMetaSpine m.acval env φ dep pArgs
        (cg.pAsBase.map (·.liftN (dep - pfBase.ctx.hi) 0)) := by
      have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
          DenoteMetaSpine m.acval env φ pfBase.ctx.hi xs ys →
          (∀ x ∈ xs, Expr.WScoped pfBase.ctx.hi x) →
          DenoteMetaSpine m.acval env φ dep xs (ys.map (·.liftN (dep - pfBase.ctx.hi) 0)) := by
        intro xs ys hsp
        induction hsp with
        | nil => intro _; exact .nil
        | cons hx _ ih =>
          intro hws
          have h1 := denoteMeta_weaken_add m (φ := φ) (dep - pfBase.ctx.hi) (hws _ (.head _))
          rw [show pfBase.ctx.hi + (dep - pfBase.ctx.hi) = dep by omega, hx] at h1
          exact .cons h1 (ih fun x hx' => hws x (.tail _ hx'))
      exact go (hcgPArgs ▸ cg.hpSpBase) hpWsBase
    exact denoteMetaSpine_det hpSpDep hLiftSp
  -- Extract children across `cL = 0 ..< cg.grpNames.length` starting at `baseId + 1`!
  let thisId := baseId
  let thisDp := curDp + 1
  obtain ⟨childrenAdded, ctorOf, hChildren⟩ := seq_extract_range
    (β := fun cL => (j : Nat) → j < cg.D.nctors (cg.idxInD cL) → ContCtorNode A cg cL j)
    cg.grpNames.length (thisId + 1) (by omega)
    (fun all b sub => ParentAt A all thisId thisDp cg.pfExt → NodeSliceOk A all b sub)
    (fun all b _ => NodeSliceOk_nil A all b)
    (fun all b s₁ s₂ h1 h2 hpar => NodeSliceOk_append A all b s₁ s₂ (h1 hpar) (h2 hpar))
    (fun all cL _ ctorsFor =>
      ParentAt A all thisId thisDp cg.pfExt →
        ∀ j hj, ContCtorEdgesOk A all thisId thisDp cg cL j (ctorsFor j hj))
    (fun cL hcL bId hbId => by
      obtain ⟨addC, ctorsC, hC'⟩ := ihMem cL (hcgGrp ▸ hcL) pfBase cg thisId thisDp
        rfl rfl rfl hcgLps hcgNPc hcgUs hcgPArgs hcgGrp hcgCIdxs hcgInst hcgRel hcL
        bId (by omega) (by omega)
      exact ⟨addC, ctorsC, fun all hsl =>
        ⟨fun hpar => (hC' all hsl hpar).1, fun hpar => (hC' all hsl hpar).2⟩⟩)
    (thisId + 1) (Nat.le_refl _)
  let thisNode : ContNode A := {
    dp := thisDp
    hDpPos := by omega
    baseAnc := baseAnc
    pfBase := pfBase
    cg := cg
    ctorOf := ctorOf
  }
  have hiWs : ∀ a ∈ iArgs, Expr.WScoped (pf.ctx.hi + off + 0) a := fun a ha => by
    have h1 := wscoped_mkAppN_args hfrW.1 a (List.mem_append_right pArgs ha)
    simpa [hdep] using h1
  have hiNb : ∀ a ∈ iAs, NoBVar (pf.ctx.isHolePos (pf.ctx.hi + off + 0)) a := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
    have hqA : q < iArgs.length := by rw [denoteMetaSpine_length_eq hiSpDep]; exact hq
    obtain ⟨a', ha'Get, ha'Den⟩ := denoteMetaSpine_getElem? hiSpDep q iArgs[q] (List.getElem?_eq_getElem hqA)
    have hEqA : iAs[q] = a' := Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans ha'Get)
    rw [hEqA]
    have h1 := denoteMeta_noBVar_of_noFvarIn m.cval_closed (by omega) ha'Den
      (by simpa [hdep] using hiWs iArgs[q] (List.getElem_mem hqA)) (hiArgs iArgs[q] (List.getElem_mem hqA)).2
    unfold PosCtx.isHolePos; simpa [hdep] using h1
  have hcCLt : cC < cg.grpNames.length := hcgGrp.symm ▸ hcC
  have hiAsLen : iAs.length = (cg.D.ids (cg.idxInD cC) (Level.substFn φ cg.lpsC cg.us)).length := by
    rw [← denoteMetaSpine_length_eq hiSpDep, hia, ← hcgCIdxs]
    exact cg.hCIdxsEq cC hcCLt
  refine ⟨thisNode :: childrenAdded, .cont baseId cC 0 [] pAs iAs, ?_, fun all hsl hpar => ?_⟩
  · refine ⟨rfl, rfl, (fun _ _ h0 => nomatch h0), hiNb, C, us, pArgs, iArgs, [],
      Expr.mkAppN (.const C us) (pArgs ++ iArgs), rfl, rfl, (fun _ _ _ h0 => nomatch h0),
      by simpa [hdep] using hiSpDep, hiWs, fun t ht => ?_⟩
    obtain ⟨hcT, hDeq, hmcEq, hψEq, _⟩ := cg.hClassEq cC t hcCLt (hcgRel.symm ▸ hcl t ht)
    have hGe : spec.members.length ≤ t := Classical.byContradiction fun hlt => by
      have htk : t < spec.members.length := Nat.lt_of_not_ge hlt
      have hD0 : cg.D = rb.D₀ := hDeq.symm.trans ((pr.cdOf t hcT).hRoot htk).1
      obtain ⟨hcDC, hEqDC⟩ := cg.hIdxInD cC hcCLt
      have hCin : C ∈ spec.memberNames := by
        rw [← rb.hNames, ← hD0, ← hC, ← hcgGrp, ← hEqDC]
        unfold LfpDatum.member
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (cg.hDlen.symm ▸ hcDC), Option.getD_some]
        exact List.getElem_mem (cg.hDlen.symm ▸ hcDC)
      have hCont : spec.memberNames.contains C = true := List.contains_iff_mem.mpr hCin
      have hnc' : spec.memberNames.contains C = false := pf.hCtxNames ▸ hnc
      rw [hnc'] at hCont; exact nomatch hCont
    have hFindT : env.find? (cg.D.member (cg.idxInD cC)) =
        some (.indInfo (pr.cdOf t hcT).cvC (pr.cdOf t hcT).capsC) := by
      rw [← hmcEq, ← hDeq, (pr.cdOf t hcT).hInd]; exact (pr.cdOf t hcT).hFind
    have hParEq : (pr.cdOf t hcT).ci.nPc = cg.nPc := by
      have h1 := (cg.hOwn.capsCtors (cg.idxInD cC) (cg.hIdxInD cC hcCLt).1 _ _ hFindT).2.2
        (Level.substFn φ cg.lpsC cg.us)
      rw [(pr.cdOf t hcT).hNParams]
      exact h1.symm.trans cg.hParamsLen
    have hIdxEq : (pr.cdOf t hcT).ci.nIdx = iArgs.length := by
      rw [((pr.cdOf t hcT).hAux hGe).1, hDeq, hmcEq, hψEq, ← hiAsLen, denoteMetaSpine_length_eq hiSpDep]
    exact ⟨hcT, by rw [hnp, ← hcgNPc, hParEq], hIdxEq.symm⟩
  · obtain ⟨hb1, hbLen, hgetThis⟩ := hsl.cons_head
    have hParThis : ParentAt A all thisId thisDp cg.pfExt :=
      Or.inr ⟨hb1, hbLen, thisNode, hgetThis, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hSlCh, hEdgesCh⟩ := hChildren all hsl.cons_tail
    have hThisOk : NodeEntryOk A all baseId thisNode := by
      refine ⟨?_, ?_, fun cL hcL j hj => hEdgesCh cL hcL hParThis j hj⟩
      · rcases hBaseAlt with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hcurLt
        · dsimp only [thisNode]; omega
      · rcases hBaseAlt with ⟨rfl, h1, h2, h3, h4, _⟩ | ⟨rfl, h1, h2, h3, h4, _⟩
        · rcases hpar with ⟨rfl, rfl, r1, r2, r3, r4⟩ | ⟨hc1, hc2, ndP, hndP, hdpP, r1, r2, r3, r4⟩
          · exact Or.inl ⟨rfl, h1.trans r1, h2.trans r2, h3.trans r3, h4.trans r4⟩
          · exact Or.inr ⟨hc1, hc2, ndP, hndP, by dsimp only [thisNode, thisDp]; omega,
              h1.trans r1, h2.trans r2, h3.trans r3, h4.trans r4⟩
        · exact Or.inl ⟨rfl, h1, h2, h3, h4⟩
    refine ⟨NodeSliceOk_cons A all baseId thisNode childrenAdded hThisOk (hSlCh hParThis),
      rfl, hb1, hbLen, thisNode, hgetThis, rfl, ?_, hcCLt, hiAsLen, ?_,
      fun t ht => hcgRel.symm ▸ hcl t ht⟩
    · rcases hBaseAlt with ⟨rfl, h1, h2, h3, h4, hdiff⟩ | ⟨rfl, h1, h2, h3, h4, hdiff⟩
      · exact Or.inl ⟨rfl, h1, h2, h3, h4, by rwa [Nat.add_zero, ← hdiff]⟩
      · exact Or.inr ⟨rfl, h1, h2, h3, h4, by rwa [Nat.add_zero, ← hdiff]⟩
    · simp only [mkPisAV, ← hallSplit, thisNode, hcgGrp, hC, m]

/-- Step handler for `RecPosContMem.mk`. -/
private theorem recExt_step_mem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {cL : Nat} {cvCm : ConstantVal md} {capsCm : IndCaps md}
    {ctors : List (ConstantVal md × Nat)}
    (hfm : env.find? (grpNames.getD cL default) = some (.indInfo cvCm capsCm))
    (hlps : cvCm.levelParams = lpsC)
    (hclen : ctors.length = capsCm.ctors.length)
    (ihCtors : ∀ j (hj : j < ctors.length),
      RecExtMotiveCtor A ctxBase targetsBase holeClsBase nPc us pArgs grpNames cIdxs instTys
        grpClsRel cL j (capsCm.ctors.getD j default) ctors[j].1 ctors[j].2) :
    RecExtMotiveMem A ctx ctxBase targetsBase holeClsBase lpsC nPc us pArgs bs
      grpNames cIdxs instTys grpClsRel cL := by
  intro pfBase cg thisId thisDp hctx htargs hhc hlpsC hnPc hus hpArgs hgrp hcIdxs hinst hrel
    hcL baseId hbase1 hthisLt
  subst hctx; subst htargs; subst hhc; subst hlpsC; subst hnPc; subst hus; subst hpArgs
  subst hgrp; subst hcIdxs; subst hinst; subst hrel
  obtain ⟨hcD, hEqD⟩ := cg.hIdxInD cL hcL
  have hfmD : env.find? (cg.D.member (cg.idxInD cL)) = some (.indInfo cvCm capsCm) := by rwa [hEqD]
  obtain ⟨hCapsLen, hCapsNames, _⟩ := cg.hOwn.capsCtors (cg.idxInD cL) hcD cvCm capsCm hfmD
  obtain ⟨added, ctorsFor, hAll⟩ := seq_extract_range (β := fun j => ContCtorNode A cg cL j)
    (cg.D.nctors (cg.idxInD cL)) (thisId + 1) (by omega)
    (fun all b sub => ParentAt A all thisId thisDp cg.pfExt → NodeSliceOk A all b sub)
    (fun all b _ => NodeSliceOk_nil A all b)
    (fun all b s₁ s₂ h1 h2 hpar => NodeSliceOk_append A all b s₁ s₂ (h1 hpar) (h2 hpar))
    (fun all j _ cn => ParentAt A all thisId thisDp cg.pfExt →
      ContCtorEdgesOk A all thisId thisDp cg cL j cn)
    (fun j hj bId hbId => by
      have hjCt : j < ctors.length := by omega
      obtain ⟨addJ, cnJ, hJ'⟩ := ihCtors j hjCt pfBase cg thisId thisDp
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcL hj (hCapsNames j hj) ⟨cvCm, capsCm, hfm, hlps⟩
        bId (by omega) (by omega)
      exact ⟨addJ, cnJ, fun all hsl =>
        ⟨fun hpar => (hJ' all hsl hpar).1, fun hpar => (hJ' all hsl hpar).2⟩⟩)
    baseId (by omega)
  exact ⟨added, ctorsFor, fun all hsl hpar =>
    ⟨(hAll all hsl).1 hpar, fun j hj => (hAll all hsl).2 j hj hpar⟩⟩

/-- Step handler for `RecPosContCtor.mk`. -/
private theorem recExt_step_ctor {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {cL j : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    {instCur ty_cj : Expr md} {s_cj : Level}
    {ords : List Bool} {nfs resArgs : List (Expr md)}
    {fieldCalls : List ((Nat → Prop) × Nat)}
    (hfcj : env.find? ctorKey = some (.ctorInfo cvCj nPc nFj))
    (hcrest : uNestCrest grpNames us pArgs
      ((List.range grpNames.length).map fun c' =>
        .fvar (ctxBase.hi + c') (instTys.getD c' default))
      (cvCj.type.instantiateLevelParams cvCj.levelParams us) = some instCur)
    (hinfer : (rulesJW (md := md)).infer env (ctxBase.hi + grpNames.length) instCur ty_cj)
    (hsort : (rulesJW (md := md)).sort env (ctxBase.hi + grpNames.length) ty_cj s_cj)
    (hpt : RecPosTeleD (rulesJW (md := md)) env spec w.g w.memberSynTys (ctxBase.pushCont cIdxs)
      (recContTargets spec.nP ctxBase.hi targetsBase us pArgs grpNames)
      (pushHoleCls ctxBase.totalHoles holeClsBase grpClsRel)
      (ctxBase.hi + grpNames.length) nFj 0 instCur ords nfs fieldCalls (ctxBase.totalHoles + cL) resArgs)
    (hk53 : ∀ c_cls ci' xs' x' dfvs' dres' ws',
      grpClsRel cL c_cls →
      w.g.cls[c_cls]? = some ci' →
      w.g.ctors[c_cls]? = some xs' →
      xs'[j]? = some x' →
      openPisAtFvars x'.nF x'.tyD spec.nP = some (dfvs', dres') →
      Ix.Kernel.targetPiDomsWith dfvs' x'.tyN = some ws' →
      ∀ (i t tl : Nat), x'.kinds[i]? = some (ClassField.recursive t tl) →
        (∃ callP : Nat → Prop, fieldCalls[i]? = some (callP, tl) ∧ callP t) ∧
        RecFieldK53J (rulesJW (md := md)) env spec w.memberSynTys w.g.params (w.g.cls.getD t default)
          tl (ws'.getD i default)
          (uReplaceFVars (recNfBackMap spec.nP (ctxBase.hi + grpNames.length)
            (recContTargets spec.nP ctxBase.hi targetsBase us pArgs grpNames) dfvs')
            (nfs.getD i default)))
    (ihTele : RecExtMotiveTele A (ctxBase.pushCont cIdxs)
      (recContTargets spec.nP ctxBase.hi targetsBase us pArgs grpNames)
      (pushHoleCls ctxBase.totalHoles holeClsBase grpClsRel)
      (ctxBase.hi + grpNames.length) nFj 0 instCur ords nfs fieldCalls (ctxBase.totalHoles + cL) resArgs) :
    RecExtMotiveCtor A ctxBase targetsBase holeClsBase nPc us pArgs grpNames cIdxs instTys
      grpClsRel cL j ctorKey cvCj nFj := by
  intro pfBase cg thisId thisDp hctx htargs hhc hnPc hus hpArgs hgrp hcIdxs hinst hrel
    hcL hj hkeyEq hMemInfo baseId hbase1 hthisLt
  subst hctx; subst htargs; subst hhc; subst hnPc; subst hus; subst hpArgs
  subst hgrp; subst hcIdxs; subst hinst; subst hrel
  have hctx'Hi : cg.pfExt.ctx.hi = pfBase.ctx.hi + cg.grpNames.length := by
    rw [cg.hPfExtCtx, PosCtx.hi_pushCont, cg.hCIdxsLen]
  obtain ⟨cura, domAs, nfAs, resAs, hfrCur, hCPCur, hcura, hgCur, hDomLen, hNfLen, hResLen,
      hResLenD, hFieldsEq, hStep, hSpineEquiv, hResAgree, hResNb, hFitsMono⟩ :=
    contCtor_tele_prep cg hcL hj hkeyEq hMemInfo hfcj hcrest hinfer hsort
      (cg.hPfExtCtx.symm ▸ hpt.toPosTeleD)
  obtain ⟨added, calls, hCallsLen, hFcLen, hCallsSyn0, hCallsEdge0⟩ :=
    ihTele cg.pfExt thisId thisDp cg.pfExt.Δ cura nfAs
      cg.hPfExtCtx cg.hPfExtTargets cg.hPfExtHoleCls hctx'Hi.symm
      (by simp [cg.pfExt.hΔLen]) (by simp) (by simpa using hfrCur) (by simpa using hCPCur)
      (by simpa using hcura) hgCur hNfLen
      (fun i hi => by
        obtain ⟨nf, nfa, h1, h2, h3, _, _⟩ := hStep i hi
        exact ⟨nf, nfa, h1, h2, by simpa using h3⟩)
      baseId hbase1 hthisLt
  have hRecMatch : ∀ (c_cls : Nat) (hc : c_cls < w.g.cls.length),
      cg.grpClsRel cL c_cls →
      ∀ (hjG : j < (w.g.ctors.getD c_cls []).length),
      let ctd := pr.ctdOf c_cls hc j hjG
      ∀ (i t_cls tl : Nat) (hi : i < ctd.x.nF) (ht : t_cls < w.g.cls.length)
        (hkind : ctd.x.kinds[i]? = some (ClassField.recursive t_cls tl)),
      let rfs := pr.rfsOf c_cls hc j hjG i t_cls tl hi ht hkind
      i < nFj ∧
      (fieldCalls.getD i (fun _ => False, 0)).1 t_cls ∧
      (fieldCalls.getD i (fun _ => False, 0)).2 = tl ∧
      ∀ fs : List V, fs.length = ctd.x.nF →
        (∀ xs : List V,
          SpineFit (consList (fs.take i) cg.pfExt.frExt) ((calls.getD i .none).xBs.map (·.2.2)) xs ↔
            SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) ∧
        (∀ xs : List V, xs.length = tl →
          (calls.getD i .none).iAs.map (interp V (consList xs (consList (fs.take i) cg.pfExt.frExt))) =
            rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ))))) := by
    intro c_cls hc hclsRel hjG ctd i t_cls tl hi ht hkind rfs
    let cd := pr.cdOf c_cls hc
    let cdT := pr.cdOf t_cls ht
    obtain ⟨_, hDeq, hmcEq, _, _⟩ := cg.hClassEq cL c_cls hcL hclsRel
    have hnfEq : ctd.x.nF = nFj := by
      have hnm : ctd.x.cv.name = ctorKey := by rw [ctd.hCtorName, hDeq, hmcEq, hkeyEq]
      have h1 := ctd.hCtorFind; rw [hnm, hfcj] at h1
      exact (ConstantInfo.ctorInfo.inj (Option.some.inj h1)).2.2.symm
    have hiLt : i < nFj := hnfEq ▸ hi
    obtain ⟨_, xs0, _, hxs0, _, _⟩ := h.ctors_ok c_cls hc
    have hxsEq : w.g.ctors.getD c_cls [] = xs0 := by rw [List.getD_eq_getElem?_getD, hxs0]; rfl
    have hxGet : xs0[j]? = some ctd.x := hxsEq ▸ ctd.hx
    obtain ⟨⟨callP, hfcGet, hcallPt⟩, hK53⟩ :=
      hk53 c_cls cd.ci xs0 ctd.x ctd.dfvs ctd.dres ctd.ws hclsRel cd.hci hxs0 hxGet
        ctd.hopD ctd.hws i t_cls tl hkind
    have hcdTci : w.g.cls.getD t_cls default = cdT.ci := by
      rw [List.getD_eq_getElem?_getD, cdT.hci]; rfl
    rw [hcdTci] at hK53
    obtain ⟨nfI, nfaI, hnfIGet, hnfaIGet, _, hnfIFr, _⟩ := hStep i hiLt
    obtain ⟨nfI', nfaI', fc, hnfIGet', hnfaIGet', hfcGet', hSynI⟩ := hCallsSyn0 i hiLt
    obtain rfl := Option.some.inj (hnfIGet.symm.trans hnfIGet')
    obtain rfl := Option.some.inj (hnfaIGet.symm.trans hnfaIGet')
    have hfcEq : fc = (callP, tl) := Option.some.inj (hfcGet'.symm.trans hfcGet)
    subst hfcEq
    have hfcGetD : fieldCalls.getD i (fun _ => False, 0) = (callP, tl) := by
      rw [List.getD_eq_getElem?_getD, hfcGet]; rfl
    have hnfGetD : nfs.getD i default = nfI := by
      rw [List.getD_eq_getElem?_getD, hnfIGet]; rfl
    rw [hnfGetD] at hK53
    rw [Nat.zero_add] at hSynI
    refine ⟨hiLt, by rw [hfcGetD]; exact hcallPt, by rw [hfcGetD], fun fs hfsLen => ?_⟩
    cases hcall : calls.getD i .none with
    | none =>
      rw [hcall] at hSynI; exact absurd hcallPt (hSynI t_cls)
    | hole hIdx tl' xBs iAs =>
      rw [hcall] at hSynI
      obtain ⟨rfl, hhLt, hxLen, _, _, hclsH, _, _, xsNf, leafNf, hty, iArgs,
        hopNf, hleafNf, hxDomDen, hiSp, hiWs, hiArgsLen⟩ := hSynI
      have hholeT : cg.pfExt.holeCls hIdx t_cls := hclsH t_cls hcallPt
      obtain ⟨_, harEq⟩ := cg.pfExt.hHoleArCls hIdx t_cls hhLt hholeT
      obtain ⟨targ, _, hgetT, ⟨I, us', targs, hShape, hTlen⟩, _, _, _, _, _⟩ := cg.pfExt.hTargets hIdx hhLt
      have htargEq : cg.pfExt.targets.getD hIdx default = targ := by
        rw [List.getD_eq_getElem?_getD, hgetT]; rfl
      have hTlen' : targs.length = cdT.ci.nPc := (hTlen t_cls hholeT).2
      have hLeafHead : (∃ hIdx' hty', hIdx' < cg.pfExt.ctx.totalHoles ∧
          leafNf = Expr.mkAppN (.fvar (spec.nP + hIdx') hty') iArgs ∧
          (cg.pfExt.targets.getD hIdx' default).getAppArgs.length = cdT.ci.nPc ∧
          ∀ f a, (cg.pfExt.targets.getD hIdx' default).getAppFn ≠ .app f a) :=
        ⟨hIdx, hty, hhLt, hleafNf,
          by rw [htargEq, hShape, getAppArgs_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]; exact hTlen',
          (by rw [htargEq, hShape, getAppFn_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]; intro _ _ h0; cases h0)⟩
      exact openPisAtFvars_back_rfs_match cd ctd hi cdT rfs hnfIFr.1 hopNf hxLen hxDomDen hiSp hiWs
        (hiArgsLen.trans harEq) (Or.inl hLeafHead)
        (Or.inr (by rw [cg.hPfExtTargets, hctx'Hi]; exact hK53)) hfsLen
    | cont childId cC tl' xBs pAs iAs =>
      rw [hcall] at hSynI
      obtain ⟨rfl, hxLen, _, _, C', us', pArgs', iArgs, xsNf, leafNf,
        hopNf, hleafNf, hxDomDen, hiSp, hiWs, hClLen⟩ := hSynI
      obtain ⟨_, hpT, hiT⟩ := hClLen t_cls hcallPt
      exact openPisAtFvars_back_rfs_match cd ctd hi cdT rfs hnfIFr.1 hopNf hxLen hxDomDen hiSp hiWs
        hiT (Or.inr ⟨C', us', pArgs', hleafNf, hpT⟩)
        (Or.inr (by rw [cg.hPfExtTargets, hctx'Hi]; exact hK53)) hfsLen
  let cn : ContCtorNode A cg cL j := {
    nFj := nFj
    domAs := domAs
    nfAs := nfAs
    resAs := resAs
    calls := calls
    fieldCalls := fieldCalls
    hDomLen := hDomLen
    hNfLen := hNfLen
    hResLen := hResLen
    hResLenD := hResLenD
    hCallsLen := hCallsLen
    hFieldCallsLen := hFcLen
    hFieldsEq := hFieldsEq
    hFieldGrad := fun i hi => by
      obtain ⟨_, nfaI, _, hnfaGet, _, _, hgr⟩ := hStep i hi
      rwa [List.getD_eq_getElem?_getD, hnfaGet, Option.getD_some]
    hSpineEquiv := hSpineEquiv
    hResAgree := hResAgree
    hResNb := hResNb
    hFitsMono := hFitsMono
    hCallsSyn := fun i hi => by
      obtain ⟨nfI, nfaI, fc, _, hnfaGet, hfcGet, hsyn⟩ := hCallsSyn0 i hi
      refine ⟨nfI, ?_⟩
      simpa only [List.getD_eq_getElem?_getD, hnfaGet, hfcGet, Option.getD_some, Nat.zero_add] using hsyn
    hRecMatch := hRecMatch
  }
  refine ⟨added, cn, fun all hsl hpar => ?_⟩
  obtain ⟨hSl, hEdges⟩ := hCallsEdge0 all hsl hpar
  refine ⟨hSl, fun i hi => ?_⟩
  obtain ⟨nfaI, fc, hnfaGet, hfcGet, hEd⟩ := hEdges i hi
  simpa only [cn, List.getD_eq_getElem?_getD, hnfaGet, hfcGet, Option.getD_some, Nat.zero_add] using hEd

/-- Step handler for `RecPosTeleD.nil`. -/
private theorem recExt_step_nil {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {base j0 mm : Nat} {hty : Expr md} {resArgs : List (Expr md)} :
    RecExtMotiveTele A ctx targets holeCls base 0 j0 (Expr.mkAppN (.fvar (ctx.nP + mm) hty) resArgs)
      [] [] [] mm resArgs := by
  intro pf curId curDp Δa cura nfAs _ _ _ _ _ _ _ _ _ _ _ _ baseId _ _
  exact ⟨[], [], rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun all _ _ => ⟨NodeSliceOk_nil A all baseId, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩

/-- Step handler for `RecPosTeleD.cons`. -/
private theorem recExt_step_cons {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {base nF' j0 mm tl : Nat} {calleeCls : Nat → Prop}
    {dom body domNf : Expr md} {mb : BinderMeta}
    {ord : Bool} {ords : List Bool} {restNfs resArgs : List (Expr md)}
    {restCalls : List ((Nat → Prop) × Nat)}
    (ihField : RecExtMotiveField A ctx targets holeCls (base + j0) calleeCls tl dom domNf)
    (ihRest : RecExtMotiveTele A ctx targets holeCls base nF' (j0 + 1)
      (body.instantiate1 (.fvar (base + j0) dom)) ords restNfs restCalls mm resArgs) :
    RecExtMotiveTele A ctx targets holeCls base (nF' + 1) j0 (.forallE dom body mb)
      (ord :: ords) (domNf :: restNfs) ((calleeCls, tl) :: restCalls) mm resArgs := by
  intro pf curId curDp Δa cura nfAs hctx htargs hhc hbaseEq hΔlen hΔdrop hfrCur hCPCur hcur hgCur
    hnfLen hnfStep baseId hbase1 hcurLt
  subst hctx; subst htargs; subst hhc; subst hbaseEq
  cases nfAs with
  | nil => simp at hnfLen
  | cons dnfa nfAsRest =>
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hcur
    have hwsP : Expr.WScoped (pf.ctx.hi + j0) dom ∧ Expr.WScoped (pf.ctx.hi + j0) body := by
      simpa only [Expr.WScoped] using hfrCur.1
    have hfrDom : Rules.Frame (pf.ctx.hi + j0) dom :=
      ⟨hwsP.1, (Bool.and_eq_true _ _ ▸ hfrCur.2.1).1,
       fun l hl => hfrCur.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hCPDom : CtxOkPrefix u.mp.base2 φ (pf.ctx.hi + j0) Δa dom :=
      hCPCur.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCPBody : CtxOkPrefix u.mp.base2 φ (pf.ctx.hi + j0) Δa body :=
      hCPCur.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hgDom : Rules.Graded V Δa da := fun τ hτ =>
      ⟨(WellDenoted_pi V τ _ _ da ba ▸ (hgCur τ hτ).1).1,
       (AnnotValid_pi V τ _ _ da ba ▸ (hgCur τ hτ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun τ hτ => by
      have h0 : τ 0 ∈ˢ interp V (fun j => τ (j + 1)) da := by have := hτ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun j => τ (j + 1)) := Sat_tail hτ
      have hcons : cons (τ 0) (fun j => τ (j + 1)) = τ := by funext j; cases j <;> rfl
      have h1 := (WellDenoted_pi V _ _ _ da ba ▸ (hgCur _ htl).1).2 (τ 0) h0
      have h2 := (AnnotValid_pi V _ _ _ da ba ▸ (hgCur _ htl).2).2.1 (τ 0) h0
      rw [hcons] at h1 h2; exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (pf.ctx.hi + (j0 + 1)) (body.instantiate1 (.fvar (pf.ctx.hi + j0) dom)) := by
      rw [show pf.ctx.hi + (j0 + 1) = pf.ctx.hi + j0 + 1 by omega]
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 (Bool.and_eq_true _ _ ▸ hfrCur.2.1).2, fun l hl => ?_⟩
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfrCur.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfrCur.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCPOpen : CtxOkPrefix u.mp.base2 φ (pf.ctx.hi + (j0 + 1)) (da :: Δa)
        (body.instantiate1 (.fvar (pf.ctx.hi + j0) dom)) := by
      rw [show pf.ctx.hi + (j0 + 1) = pf.ctx.hi + j0 + 1 by omega]
      exact CtxOkPrefix.open hCPBody hCPDom hwsP.1 hda hgDom
    obtain ⟨nf0, nfa0, hnf0, hnfa0, hden0⟩ := hnfStep 0 (by omega)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hnf0 hnfa0
    subst hnf0; subst hnfa0
    obtain ⟨added₁, call0, hSyn0, hEdge0⟩ := ihField pf curId curDp j0 Δa da dnfa
      rfl rfl rfl rfl hΔlen hΔdrop hfrDom hCPDom hda hgDom (by simpa using hden0)
      baseId hbase1 hcurLt
    obtain ⟨added₂, callsRest, hCallsLenR, hFcLenR, hSynR, hEdgeR⟩ :=
      ihRest pf curId curDp (da :: Δa) ba nfAsRest rfl rfl rfl rfl
        (by simp [hΔlen]; omega) (by simp [hΔdrop]) hfrOpen hCPOpen
        (by rwa [show pf.ctx.hi + (j0 + 1) = pf.ctx.hi + j0 + 1 by omega]) hgBody
        (by simpa using hnfLen)
        (fun i hi => by
          obtain ⟨nf, nfa, h1, h2, h3⟩ := hnfStep (i + 1) (by omega)
          exact ⟨nf, nfa, by simpa using h1, by simpa using h2,
            by rwa [show pf.ctx.hi + (j0 + 1) + i = pf.ctx.hi + j0 + (i + 1) by omega]⟩)
        (baseId + added₁.length) (by omega) (by omega)
    refine ⟨added₁ ++ added₂, call0 :: callsRest, by simp [hCallsLenR], by simp [hFcLenR], ?_,
      fun all hsl hpar => ?_⟩
    · intro i hi
      cases i with
      | zero =>
        exact ⟨domNf, dnfa, (calleeCls, tl), rfl, rfl, rfl, by simpa using hSyn0⟩
      | succ i =>
        obtain ⟨nf, nfa, fc, h1, h2, h3, h4⟩ := hSynR i (by omega)
        refine ⟨nf, nfa, fc, by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
        simpa only [show j0 + (i + 1) = j0 + 1 + i by omega, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ] using h4
    · obtain ⟨hSl1, hEd1⟩ := hEdge0 all hsl.append_left hpar
      obtain ⟨hSl2, hEd2⟩ := hEdgeR all hsl.append_right hpar
      refine ⟨NodeSliceOk_append A all baseId added₁ added₂ hSl1 hSl2, fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨dnfa, (calleeCls, tl), rfl, rfl, by simpa using hEd1⟩
      | succ i =>
        obtain ⟨nfa, fc, h1, h2, h3⟩ := hEd2 i (by omega)
        refine ⟨nfa, fc, by simpa using h1, by simpa using h2, ?_⟩
        simpa only [show j0 + (i + 1) = j0 + 1 + i by omega, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ] using h3

/-- Mutual extraction theorem at `RecPosTeleD`. -/
private theorem extract_recPosTele {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx : PosCtx md} {targets : List (Expr md)} {holeCls : Nat → Nat → Prop}
    {base nF j0 mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    {fieldCalls : List ((Nat → Prop) × Nat)}
    (ht : RecPosTeleD (rulesJW (md := md)) env spec w.g w.memberSynTys ctx targets holeCls
      base nF j0 cur ords nfs fieldCalls mm resArgs) :
    RecExtMotiveTele A ctx targets holeCls base nF j0 cur ords nfs fieldCalls mm resArgs :=
  @RecPosTeleD.rec md (rulesJW (md := md)) env spec w.g w.memberSynTys
    (fun ctx t hc dep cC tl e nf _ => RecExtMotiveField A ctx t hc dep cC tl e nf)
    (fun ctx cb tb hcb lps nPc us pAs bs gn cI iT gr cL _ =>
      RecExtMotiveMem A ctx cb tb hcb lps nPc us pAs bs gn cI iT gr cL)
    (fun cb tb hcb nPc us pAs gn cI iT gr cL j ck cv nF _ =>
      RecExtMotiveCtor A cb tb hcb nPc us pAs gn cI iT gr cL j ck cv nF)
    (fun ctx t hc base nF j0 cur ords nfs fc mm rA _ =>
      RecExtMotiveTele A ctx t hc base nF j0 cur ords nfs fc mm rA)
    (fun _ _ hnc => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ baseId _ _ =>
      ⟨[], .none, hnc, fun all _ _ => ⟨NodeSliceOk_nil A all baseId, trivial⟩⟩)
    (fun _ _ _ hnc => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ baseId _ _ =>
      ⟨[], .none, hnc, fun all _ _ => ⟨NodeSliceOk_nil A all baseId, trivial⟩⟩)
    (fun hw _ hnf hbody ih => recExt_step_pi A hw hnf hbody ih)
    (fun hw hm har hargs hcl => recExt_step_hole A hw hm har hargs hcl)
    (fun hbase hw hfC hneQ hnc hneAll hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
        hcC hC hia hcl hinfFrame hmem ihMem =>
      recExt_step_cont A hbase hw hfC hneQ hnc hneAll hus hnp hpArgs hiArgs hsort hnd hiff
        hcLen hiLen hcC hC hia hcl hinfFrame hmem ihMem)
    (fun hfm hlps _ _ _ _ _ hclen _ ihCtors => recExt_step_mem A hfm hlps hclen ihCtors)
    (fun hfcj hcrest hinfer hsort hpt _ _ hk53 ihTele =>
      recExt_step_ctor A hfcj hcrest hinfer hsort hpt hk53 ihTele)
    (fun _ _ _ => recExt_step_nil A)
    (fun _ _ _ _ ihField ihRest => recExt_step_cons A ihField ihRest)
    ctx targets holeCls base nF j0 cur ords nfs fieldCalls mm resArgs ht

/-- Mutual extraction theorem at `RecPosContMem`. -/
private theorem extract_recPosMem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {ctx ctxBase : PosCtx md} {targetsBase : List (Expr md)}
    {holeClsBase grpClsRel : Nat → Nat → Prop}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {cL : Nat}
    (hm : RecPosContMem (rulesJW (md := md)) env spec w.g w.memberSynTys ctx ctxBase targetsBase
      holeClsBase lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel cL) :
    RecExtMotiveMem A ctx ctxBase targetsBase holeClsBase lpsC nPc us pArgs bs
      grpNames cIdxs instTys grpClsRel cL :=
  @RecPosContMem.rec md (rulesJW (md := md)) env spec w.g w.memberSynTys
    (fun ctx t hc dep cC tl e nf _ => RecExtMotiveField A ctx t hc dep cC tl e nf)
    (fun ctx cb tb hcb lps nPc us pAs bs gn cI iT gr cL _ =>
      RecExtMotiveMem A ctx cb tb hcb lps nPc us pAs bs gn cI iT gr cL)
    (fun cb tb hcb nPc us pAs gn cI iT gr cL j ck cv nF _ =>
      RecExtMotiveCtor A cb tb hcb nPc us pAs gn cI iT gr cL j ck cv nF)
    (fun ctx t hc base nF j0 cur ords nfs fc mm rA _ =>
      RecExtMotiveTele A ctx t hc base nF j0 cur ords nfs fc mm rA)
    (fun _ _ hnc => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ baseId _ _ =>
      ⟨[], .none, hnc, fun all _ _ => ⟨NodeSliceOk_nil A all baseId, trivial⟩⟩)
    (fun _ _ _ hnc => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ baseId _ _ =>
      ⟨[], .none, hnc, fun all _ _ => ⟨NodeSliceOk_nil A all baseId, trivial⟩⟩)
    (fun hw _ hnf hbody ih => recExt_step_pi A hw hnf hbody ih)
    (fun hw hm har hargs hcl => recExt_step_hole A hw hm har hargs hcl)
    (fun hbase hw hfC hneQ hnc hneAll hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
        hcC hC hia hcl hinfFrame hmem ihMem =>
      recExt_step_cont A hbase hw hfC hneQ hnc hneAll hus hnp hpArgs hiArgs hsort hnd hiff
        hcLen hiLen hcC hC hia hcl hinfFrame hmem ihMem)
    (fun hfm hlps _ _ _ _ _ hclen _ ihCtors => recExt_step_mem A hfm hlps hclen ihCtors)
    (fun hfcj hcrest hinfer hsort hpt _ _ hk53 ihTele =>
      recExt_step_ctor A hfcj hcrest hinfer hsort hpt hk53 ihTele)
    (fun _ _ _ => recExt_step_nil A)
    (fun _ _ _ _ ihField ihRest => recExt_step_cons A ihField ihRest)
    ctx ctxBase targetsBase holeClsBase lpsC nPc us pArgs bs grpNames cIdxs instTys grpClsRel cL hm

/-- Extract a `RootCtorNode` and its allocated container subtree for root constructor `(c, j)`
when `spec.members.length < w.g.cls.length` (guaranteeing Arm 2: `RecRootCtorWalkJ`). -/
private theorem extract_root_ctor {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (hNest : spec.members.length < w.g.cls.length)
    {c j : Nat} (hck : c < spec.members.length) (hj : j < rb.D₀.nctors c)
    (baseId : Nat) (hbase1 : 1 ≤ baseId) :
    ∃ (added : List (ContNode A)) (rc : RootCtorNode A c j),
      ∀ all : List (ContNode A), SliceAt all baseId added →
        NodeSliceOk A all baseId added ∧
        ∀ i, i < rc.nFj →
          FieldCallEdgeOk A all 0 0 (rootPosFrame A) i (rc.nfAs.getD i default)
            (rc.fieldCalls.getD i (fun _ => False, 0)).1
            (rc.fieldCalls.getD i (fun _ => False, 0)).2
            (rc.calls.getD i .none) := by
  let m := u.mp.base2
  let hJ := judgeSoundW_rulesJW u.mp
  let σB := consList pVals ρ
  have hcK : c < w.g.cls.length := Nat.lt_of_lt_of_le hck h.g_cls_ge
  let cd := pr.cdOf c hcK
  obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot hck
  have hjG : j < (w.g.ctors.getD c []).length := by rw [pr.hCtorsLen c hcK, hDeq, hmcEq]; exact hj
  let ctd := pr.ctdOf c hcK j hjG
  have hcD₀ : c < rb.D₀.k := rb.hK.symm ▸ hck
  have hPosHi : spec.posCtx.hi = spec.nP + rb.D₀.k := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, rb.hK]
  have hSatP₀ : Sat V (rb.D₀.params φ).reverse σB :=
    sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
  have hWalk : RecRootCtorWalkJ (rulesJW (md := md)) env spec w.g w.memberSynTys c ctd.x ctd.dfvs ctd.ws := by
    obtain ⟨_, _, _, dfvs', dres', ws', hop', hws', _, _, _, _, _, hlink, _⟩ := ctd.hRecChecked
    have h1 := Option.some.inj (ctd.hopD.symm.trans hop')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    have h2 : ctd.ws = ws' := Option.some.inj (ctd.hws.symm.trans hws')
    subst h2
    rcases hlink with ⟨hFlat, _⟩ | ⟨_, hW⟩ | hGe
    · omega
    · exact hW
    · omega
  obtain ⟨holes0', openedCur, tyC, sC, ords, domNfs, resArgs, fieldCalls,
    hH0Len, hH0, hCrest, hOcLb, hOcWs, _, _, hInf, hSort, hPT, _, _, hCallsSpec, _, hWsBack⟩ := hWalk
  have hHolesEq : holes0' = A.holes0 := holes0_eq_canon A hH0Len hH0
  subst hHolesEq
  obtain ⟨cvR, nPcR, nFR, hFindR, hnfR, hLpsAll, _, A_cj, hA_cj, hOcc, hAψ⟩ :=
    rb.hCtorReads₀.2 c hcD₀ j hj
  have hCtorName0 : ctd.x.cv.name = rb.D₀.ctorName c j := by
    have := ctd.hCtorName; rw [hDeq, hmcEq] at this; exact this
  rw [← hCtorName0, ctd.hCtorFind] at hFindR
  obtain ⟨rfl, hnPcEq, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hFindR)
  have hnPcSpec : nPcR = spec.nP := by
    obtain ⟨_, _, ci0, _, _, hci0, _, _, _, _, hnPc0, _, _, _⟩ := h.member_classes c hck
    rw [cd.hci] at hci0; cases hci0; exact hnPcEq.symm.trans hnPc0
  subst hnPcSpec
  obtain ⟨cvmC, capsmC, hFindM, hlpsEq⟩ := hLpsAll c hcD₀
  have hFindM0 : env.find? (rb.D₀.member c) = some (.indInfo cd.cvC cd.capsC) := by
    have := cd.hInd; rw [hDeq, hmcEq] at this; rw [this]; exact cd.hFind
  rw [hFindM0] at hFindM
  obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hFindM)
  have hlpsSpec : ctd.x.cv.levelParams = spec.lps := by
    obtain ⟨mem, hmem, _, _, _, _, hFindMem, _⟩ := h.members_stored c hck
    obtain ⟨mem', _, ci0, hmem', _, hci0, _, hind0, _, _, _, _, _, _⟩ := h.member_classes c hck
    rw [hmem] at hmem'; cases hmem'; rw [cd.hci] at hci0; cases hci0
    have hF1 := cd.hFind; rw [hind0, hFindMem] at hF1
    obtain ⟨hcvEq, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hF1)
    exact hlpsEq.symm.trans (hcvEq.symm ▸ h.member_lps mem (List.mem_of_getElem? hmem))
  have hlpsNd : spec.lps.Nodup := by
    obtain ⟨cvm, _, hf, hnd⟩ := rb.hOwn₀.lvlNodup c hcD₀
    rw [hFindM0] at hf
    obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    rwa [hlpsEq, hlpsSpec] at hnd
  obtain ⟨_, _, ab_A, Tys, hADen, habALen, hTysLen, hTysMem, hFeqOn⟩ := hAψ φ
  have hD₀len : rb.D₀.names.length = rb.D₀.k := u.lfpCover.len rb.D₀ rb.hD₀in
  have hOcEq : openedCur = uReplaceFVars (uNestKeyMap w.g.params A.holes0) A_cj := by
    have hA_cj' : uNestCanonCrest rb.D₀.names (spec.lps.map .param) w.g.params.length ctd.x.cv.type = some A_cj := by
      rw [h.g_params_len, ← hlpsSpec]; exact hA_cj
    have hCrest' : uNestCrest spec.memberNames (spec.lps.map .param) w.g.params A.holes0
        (ctd.x.cv.type.instantiateLevelParams spec.lps (spec.lps.map .param)) = some openedCur := by
      rw [hlpsSpec] at hCrest; exact hCrest
    have h1 := uNestCrest_eq_replaceFVars_canon (lps := spec.lps) (us := spec.lps.map .param)
      hlpsNd (by simp) (by simp [UniformBlockSpec.memberNames, A.hHolesLen]) hnfR
      (fun x => by rw [rb.hNames])
      (fun mm x hm hx g hg => by
        rw [rb.hNames] at hm hx
        have hndSpec : spec.memberNames.Nodup := rb.hNames ▸ u.lfpCover.nodup rb.D₀ rb.hD₀in
        have hfind := findIdx?_nodup_getElem hndSpec hx
        have hgEq : mm = g := Option.some.inj (hfind.symm.trans hg)
        rw [hgEq])
      hA_cj' hOcc hCrest'
    rwa [Ix.Kernel.Expr.instantiateLevelParams_self] at h1
  have hA_fv : ∀ idx ty, (idx, ty) ∈ A_cj.fvarLeaves → idx < spec.nP + rb.D₀.k := by
    simp only [uNestCanonCrest, Option.map_eq_some_iff] at hA_cj
    obtain ⟨e0, he0, rfl⟩ := hA_cj
    have he0Fv : ∀ idx ty, (idx, ty) ∈ e0.fvarLeaves → idx < spec.nP + rb.D₀.k := by
      intro idx ty hm
      rcases uInstPisWith_fvarLeaves (uNestPhs spec.nP) he0 (idx, ty) hm with h1 | ⟨a, ha, h1⟩
      · rw [fvarLeaves_eq_nil_of_not_hasFvar hnfR] at h1; exact nomatch h1
      · exact Nat.lt_of_lt_of_le (uNestPhs_fvarLeaves_lt a ha idx ty h1) (Nat.le_add_right _ _)
    refine uReplaceApps_fvarLeaves_lt (fun _ _ r hsub idx ty hm => ?_) he0Fv
    simp only [uNestCanonSub] at hsub
    split at hsub
    · simp only [Option.map_eq_some_iff] at hsub
      obtain ⟨m', hm', rfl⟩ := hsub
      simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, _⟩ := Prod.mk.inj hm
      have hlt := (findIdx?_eq_some_getElem hm').1; rw [hD₀len] at hlt; omega
    · exact nomatch hsub
  have hOcFvm : FvarLeavesMatch (w.g.params ++ A.holes0) openedCur := by
    have hKeyTot : ∀ idx, idx < spec.nP + rb.D₀.k → (uNestKeyMap w.g.params A.holes0 idx).isSome = true := by
      intro idx hidx; simp only [uNestKeyMap]
      by_cases h1 : idx < w.g.params.length
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        have : idx - w.g.params.length < A.holes0.length := by
          rw [h.g_params_len] at h1 ⊢; rw [A.hHolesLen, ← rb.hK]; omega
        simp [this]
    intro l hl; rw [hOcEq] at hl
    obtain ⟨idx, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hA_fv hl
    simp only [uNestKeyMap] at hfi
    by_cases h1 : idx < w.g.params.length
    · simp only [h1, ↓reduceIte] at hfi
      have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen, ← h.g_params_len]; exact h1)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen, ← h.g_params_len]; exact h1)
      obtain ⟨⟨dom, hEq⟩, _, _, hfmP, _, _⟩ := rb.hParamsFvs idx r _ hfi hpa
      rw [hEq] at hlr hfmP
      simp only [Expr.fvarLeaves, List.mem_cons] at hlr
      rcases hlr with rfl | hlr'
      · exact ⟨r, by rw [List.getElem?_append_left h1]; exact hfi, by rw [hEq]; rfl⟩
      · obtain ⟨fv', hfv', hty'⟩ := hfmP l hlr'
        have hlt' : l.1 < w.g.params.length := (List.getElem?_eq_some_iff.mp hfv').1
        exact ⟨fv', by rw [List.getElem?_append_left hlt']; exact hfv', hty'⟩
    · simp only [h1, ↓reduceIte] at hfi
      have hmK : idx - w.g.params.length < spec.members.length := by
        have := (List.getElem?_eq_some_iff.mp hfi).1; omega
      obtain ⟨synM, instM, hsynM, hinstM, hholM⟩ := A.hHolesOk (idx - w.g.params.length) hmK
      rw [hholM, Option.some.injEq] at hfi; subst hfi
      simp only [Expr.fvarLeaves, List.mem_cons] at hlr
      rcases hlr with rfl | hlr'
      · refine ⟨.fvar (spec.nP + (idx - w.g.params.length)) instM, ?_, rfl⟩
        rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len, Nat.add_sub_cancel_left]
        simpa only [h.g_params_len] using hholM
      · obtain ⟨_, _, _, _, hsyn', hnfSyn, _, _, _, _, _, _, _, _⟩ := rb.synOk (idx - w.g.params.length) hmK
        rw [hsynM] at hsyn'; cases hsyn'
        rcases uInstPisWith_fvarLeaves w.g.params hinstM l hlr' with h0 | ⟨a, ha, hla⟩
        · rw [fvarLeaves_eq_nil_of_not_hasFvar hnfSyn] at h0; exact nomatch h0
        · obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
          have hfvP : w.g.params[p]? = some w.g.params[p] := List.getElem?_eq_getElem hp
          have hpa : rb.paramAs[p]? = some (rb.paramAs[p]'(by rw [rb.hParamAsLen, ← h.g_params_len]; exact hp)) :=
            List.getElem?_eq_getElem (by rw [rb.hParamAsLen, ← h.g_params_len]; exact hp)
          obtain ⟨⟨dom, hEq⟩, _, _, hfmP, _, _⟩ := rb.hParamsFvs p _ _ hfvP hpa
          rw [hEq] at hla hfmP
          simp only [Expr.fvarLeaves, List.mem_cons] at hla
          rcases hla with rfl | hla'
          · exact ⟨w.g.params[p], by rw [List.getElem?_append_left hp]; exact hfvP, by rw [hEq]; rfl⟩
          · obtain ⟨fv', hfv', hty'⟩ := hfmP l hla'
            have hlt' : l.1 < w.g.params.length := (List.getElem?_eq_some_iff.mp hfv').1
            exact ⟨fv', by rw [List.getElem?_append_left hlt']; exact hfv', hty'⟩
  have hOcFr : Rules.Frame spec.posCtx.hi openedCur := ⟨hOcWs, hOcLb, A.rpf.hLb hOcFvm⟩
  have hOcCP : CtxOkPrefix m φ spec.posCtx.hi A.rpf.Δ_root openedCur := A.rpf.hCtxPrefix hOcFvm
  have hOcCtx : CtxOk m φ spec.posCtx.hi A.rpf.Δ_root openedCur := hOcCP.toCtxOk
  obtain ⟨curA, hcurDen⟩ := hJ.accepted φ hInf hOcFr.1 hOcFr.2.1 hOcFr.2.2
  obtain ⟨tyCA, htyCDen⟩ := hJ.reads φ hInf hOcFr.1 hOcFr.2.1 hOcFr.2.2 hOcCtx hcurDen
  have hCurGr : Rules.Graded V A.rpf.Δ_root curA :=
    fun τ hτ => (hJ.infer φ hInf hOcFr.1 hOcFr.2.1 hOcFr.2.2 hOcCtx hcurDen htyCDen).1 τ hτ
  obtain ⟨abD, hdB, domAs, nfAs, resAs, hcurEq, habMap, hdomLen, hnfLen, _, hFieldsEq, hStep, _⟩ :=
    posTeleD_redJ_graded hJ hPT.toPosTeleD (by simpa using hOcFr) (by simpa using hOcCtx)
      (by simpa using hcurDen) hCurGr
  have hDomAsEq : ∀ (Y : Nat → V) (fs : List V),
      SpineFit (rb.D₀.frame φ σB Y) (ab_A.map (·.2.2)) fs ↔ SpineFit (rb.D₀.frame φ σB Y) domAs fs := by
    intro Y fs
    let raKey : Nat → AnnotTerm := fun idx => .bvar (spec.nP + rb.D₀.k - 1 - idx)
    have hKeySpec : ∀ idx, idx < spec.nP + rb.D₀.k → ∃ r,
        uNestKeyMap w.g.params A.holes0 idx = some r ∧
        Expr.WScoped (spec.nP + rb.D₀.k) r ∧ r.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ (spec.nP + rb.D₀.k) r = some (raKey idx) := by
      intro idx hidx
      by_cases h1 : idx < spec.nP
      · have hfvP : w.g.params[idx]? = some (w.g.params[idx]'(by rw [h.g_params_len]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [h.g_params_len]; exact h1)
        have hpa : rb.paramAs[idx]? = some (rb.paramAs[idx]'(by rw [rb.hParamAsLen]; exact h1)) :=
          List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
        obtain ⟨⟨dom, hEq⟩, hWsP, _⟩ := rb.hParamsFvs idx _ _ hfvP hpa
        rw [hEq] at hWsP
        refine ⟨w.g.params[idx]'(by rw [h.g_params_len]; exact h1),
          by simp [uNestKeyMap, h.g_params_len, h1],
          by rw [hEq]; simp only [Expr.WScoped]; exact ⟨by omega, hWsP⟩,
          by rw [hEq]; rfl, by rw [hEq, denoteMeta_fvar]⟩
      · have hmK : idx - spec.nP < spec.members.length := by rw [← rb.hK]; omega
        obtain ⟨_, instM, _, _, hholM⟩ := A.hHolesOk (idx - spec.nP) hmK
        have htaM : A.rpf.holeTyAs[idx - spec.nP]? =
            some (A.rpf.holeTyAs[idx - spec.nP]'(by rw [A.rpf.hHoleTyLen]; exact hmK)) :=
          List.getElem?_eq_getElem (by rw [A.rpf.hHoleTyLen]; exact hmK)
        obtain ⟨hWsH, _, _⟩ := A.rpf.hHoleDen (idx - spec.nP) _ _ hholM htaM
        refine ⟨.fvar (spec.nP + (idx - spec.nP)) instM,
          by simp [uNestKeyMap, h.g_params_len, h1, hholM],
          by simp only [Expr.WScoped]; exact ⟨by omega, hWsH⟩, rfl,
          by rw [denoteMeta_fvar]; simp [raKey, show spec.nP + (idx - spec.nP) = idx by omega]⟩
    have hKeyAll : ∀ idx r, uNestKeyMap w.g.params A.holes0 idx = some r →
        Expr.WScoped (spec.nP + rb.D₀.k) r ∧ r.looseBVarsBounded 0 = true := by
      intro idx r hfi
      have hidx : idx < spec.nP + rb.D₀.k := by
        simp only [uNestKeyMap] at hfi
        split at hfi
        · rename_i h1; rw [h.g_params_len] at h1; omega
        · have := (List.getElem?_eq_some_iff.mp hfi).1; rw [A.hHolesLen, h.g_params_len, ← rb.hK] at this; omega
      obtain ⟨r', hr', h1, h2, _⟩ := hKeySpec idx hidx
      rw [hr', Option.some.injEq] at hfi; subst hfi; exact ⟨h1, h2⟩
    have hOpenOc : ∃ fvsB bres, openPisAtFvars ctd.x.nF openedCur (spec.nP + rb.D₀.k) = some (fvsB, bres) := by
      have hgo : ∀ (nF : Nat) {base j0 m0 : Nat} {cur : Expr md} {ords' : List Bool} {nfs' rArgs' : List (Expr md)},
          PosTeleD (rulesJW (md := md)) env spec.posCtx base nF j0 cur ords' nfs' m0 rArgs' →
          ∃ fvs res, openPisAtFvars nF cur (base + j0) = some (fvs, res) := by
        intro nF; induction nF with
        | zero => intro _ _ _ _ _ _ _ _; exact ⟨_, _, rfl⟩
        | succ nF ih =>
          intro base0 j1 m0 cur0 ords' nfs' rArgs' hpt
          match hpt with
          | .cons (dom := dom0) _ _ _ hrest =>
            obtain ⟨fvs, res, hop⟩ := ih hrest
            rw [show base0 + (j1 + 1) = (base0 + j1) + 1 by omega] at hop
            exact ⟨.fvar (base0 + j1) dom0 :: fvs, res, by simp [openPisAtFvars, hop]⟩
      simpa [hPosHi] using hgo ctd.x.nF hPT.toPosTeleD
    obtain ⟨fvsB, bres, hopOc⟩ := hOpenOc
    have habDLen : abD.length = ctd.x.nF := by have := congrArg List.length habMap; simpa [hdomLen] using this
    have hPisAgree := (denoteMeta_uReplaceFVars_pis_agree m (lps := []) (us := [])
      habALen habDLen hopOc hA_fv hKeySpec hKeyAll
      (by rw [Ix.Kernel.exprInstLevelParams_nil]; exact hOcEq.symm)
      hADen (by rw [← hPosHi, ← hcurEq]; exact hcurDen)).1
      (σ_A := rb.D₀.frame φ σB Y) (σ_B := rb.D₀.frame φ σB Y)
      (fun idx _ => by simp [raKey, interp_bvar])
    rw [habMap] at hPisAgree; exact hPisAgree.1 fs
  have hSpineEquiv : ∀ Y, InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ σB) Y →
      ∀ fs : List V, SpineFit (rb.D₀.frame φ σB Y) (rb.D₀.fields φ c j) fs ↔
        SpineFit (rb.D₀.frame φ σB Y) nfAs fs := by
    intro Y hY fs
    have hSatDFrame : Sat V (rb.D₀.params φ ++ Tys).reverse (rb.D₀.frame φ σB Y) := by
      have go : ∀ m', m' ≤ rb.D₀.k →
          Sat V ((Tys.take m').reverse ++ (rb.D₀.params φ).reverse)
            (consList ((List.range m').map (rb.D₀.holeVal φ σB Y)) σB) := by
        intro m'; induction m' with
        | zero => intro _; simpa [consList] using hSatP₀
        | succ m' ih =>
          intro hle
          have hprev := ih (by omega)
          have htake : Tys.take (m' + 1) = Tys.take m' ++ [Tys.getD m' default] := by
            rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
            simp [List.getD_eq_getElem?_getD, show m' < Tys.length by omega]
          rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons_append, List.range_succ, List.map_append, List.map_singleton, consList_append]
          simp only [consList]
          obtain ⟨_, _, _, _, hmem⟩ := hTysMem m' (by omega)
          exact Sat_cons V hprev (hmem σB Y hSatP₀ hY)
      have hfull := go rb.D₀.k (Nat.le_refl _)
      rw [List.take_of_length_le (by omega : Tys.length ≤ rb.D₀.k)] at hfull
      simpa [List.reverse_append, LfpDatum.frame] using hfull
    exact (FieldsEqOn.spineFit_iff hFeqOn hSatDFrame fs).symm.trans
      ((hDomAsEq Y fs).trans (FieldsEqOn.spineFit_iff hFieldsEq (A.rpf.hSatOf ρ pVals hpFit Y hY) fs))
  -- Extract field calls & child nodes from `hPT`!
  have hRpfCtx : (rootPosFrame A).ctx = spec.posCtx := rfl
  obtain ⟨added, calls, hCallsLen, hFcLen, hCallsSyn0, hCallsEdge0⟩ :=
    extract_recPosTele A hPT (rootPosFrame A) 0 0 A.rpf.Δ_root curA nfAs
      hRpfCtx rfl rfl (by rw [hRpfCtx]) (by rw [hRpfCtx]; simp [A.rpf.hΔLen]) (by simp [rootPosFrame])
      (by rw [hRpfCtx]; simpa using hOcFr) (by rw [hRpfCtx]; simpa using hOcCP)
      (by rw [hRpfCtx]; simpa using hcurDen) hCurGr hnfLen
      (fun i hi => by
        obtain ⟨nf, nfa, h1, h2, h3, _, _⟩ := hStep i hi
        exact ⟨nf, nfa, h1, h2, by rw [hRpfCtx]; simpa using h3⟩)
      baseId hbase1 (by omega)
  have hRecMatch : ∀ (hc : c < w.g.cls.length) (hjG' : j < (w.g.ctors.getD c []).length),
      let ctd' := pr.ctdOf c hc j hjG'
      ∀ (i t_cls tl : Nat) (hi : i < ctd'.x.nF) (ht : t_cls < w.g.cls.length)
        (hkind : ctd'.x.kinds[i]? = some (ClassField.recursive t_cls tl)),
      let rfs := pr.rfsOf c hc j hjG' i t_cls tl hi ht hkind
      i < ctd.x.nF ∧
      (fieldCalls.getD i (fun _ => False, 0)).1 t_cls ∧
      (fieldCalls.getD i (fun _ => False, 0)).2 = tl ∧
      ∀ fs : List V, fs.length = ctd'.x.nF →
        (∀ xs : List V,
          SpineFit (consList (fs.take i) (rootPosFrame A).frExt) ((calls.getD i .none).xBs.map (·.2.2)) xs ↔
            SpineFit (consList (fs.take i) (consList pVals ρ)) (rfs.xBs0.map (·.2.2)) xs) ∧
        (∀ xs : List V, xs.length = tl →
          (calls.getD i .none).iAs.map (interp V (consList xs (consList (fs.take i) (rootPosFrame A).frExt))) =
            rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) (consList pVals ρ))))) := by
    intro hc hjG' ctd' i t_cls tl hi ht hkind rfs
    let cdT := pr.cdOf t_cls ht
    obtain ⟨callP, hfcGet, hcallPt⟩ := hCallsSpec i t_cls tl hkind
    obtain ⟨nfI, nfaI, hnfIGet, hnfaIGet, _, hnfIFr, _⟩ := hStep i hi
    obtain ⟨nfI', nfaI', fc, hnfIGet', hnfaIGet', hfcGet', hSynI⟩ := hCallsSyn0 i hi
    obtain rfl := Option.some.inj (hnfIGet.symm.trans hnfIGet')
    obtain rfl := Option.some.inj (hnfaIGet.symm.trans hnfaIGet')
    have hfcEq : fc = (callP, tl) := Option.some.inj (hfcGet'.symm.trans hfcGet)
    subst hfcEq
    have hfcGetD : fieldCalls.getD i (fun _ => False, 0) = (callP, tl) := by
      rw [List.getD_eq_getElem?_getD, hfcGet]; rfl
    have hnfGetD : domNfs.getD i default = nfI := by
      rw [List.getD_eq_getElem?_getD, hnfIGet]; rfl
    have hEqBack : ExprEqPW
        (uReplaceFVars (recNfBackMap spec.nP (rootPosFrame A).ctx.hi (rootPosFrame A).targets ctd.dfvs) nfI)
        (ctd.ws.getD i default) := by
      rw [← hnfGetD]; exact hWsBack i hi
    rw [Nat.zero_add] at hSynI
    refine ⟨hi, by rw [hfcGetD]; exact hcallPt, by rw [hfcGetD], fun fs hfsLen => ?_⟩
    cases hcall : calls.getD i .none with
    | none => rw [hcall] at hSynI; exact absurd hcallPt (hSynI t_cls)
    | hole hIdx tl' xBs iAs =>
      rw [hcall] at hSynI
      obtain ⟨rfl, hhLt, hxLen, _, _, hclsH, _, _, xsNf, leafNf, hty, iArgs,
        hopNf, hleafNf, hxDomDen, hiSp, hiWs, hiArgsLen⟩ := hSynI
      have hholeT : (rootPosFrame A).holeCls hIdx t_cls := hclsH t_cls hcallPt
      obtain ⟨_, harEq⟩ := (rootPosFrame A).hHoleArCls hIdx t_cls hhLt hholeT
      obtain ⟨targ, _, hgetT, ⟨I, us', targs, hShape, hTlen⟩, _, _, _, _, _⟩ :=
        (rootPosFrame A).hTargets hIdx hhLt
      have htargEq : (rootPosFrame A).targets.getD hIdx default = targ := by
        rw [List.getD_eq_getElem?_getD, hgetT]; rfl
      have hTlen' : targs.length = cdT.ci.nPc := (hTlen t_cls hholeT).2
      have hLeafHead : (∃ hIdx' hty', hIdx' < (rootPosFrame A).ctx.totalHoles ∧
          leafNf = Expr.mkAppN (.fvar (spec.nP + hIdx') hty') iArgs ∧
          ((rootPosFrame A).targets.getD hIdx' default).getAppArgs.length = cdT.ci.nPc ∧
          ∀ f a, ((rootPosFrame A).targets.getD hIdx' default).getAppFn ≠ .app f a) :=
        ⟨hIdx, hty, hhLt, hleafNf,
          by rw [htargEq, hShape, getAppArgs_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]; exact hTlen',
          (by rw [htargEq, hShape, getAppFn_mkAppN_of_ne_app (fun _ _ h0 => by cases h0)]; intro _ _ h0; cases h0)⟩
      exact openPisAtFvars_back_rfs_match cd ctd hi cdT rfs
        (by rw [hRpfCtx]; simpa using hnfIFr.1) hopNf hxLen hxDomDen hiSp hiWs (hiArgsLen.trans harEq)
        (Or.inl hLeafHead) (Or.inl hEqBack) hfsLen
    | cont childId cC tl' xBs pAs iAs =>
      rw [hcall] at hSynI
      obtain ⟨rfl, hxLen, _, _, C', us', pArgs', iArgs, xsNf, leafNf,
        hopNf, hleafNf, hxDomDen, hiSp, hiWs, hClLen⟩ := hSynI
      obtain ⟨_, hpT, hiT⟩ := hClLen t_cls hcallPt
      exact openPisAtFvars_back_rfs_match cd ctd hi cdT rfs
        (by rw [hRpfCtx]; simpa using hnfIFr.1) hopNf hxLen hxDomDen hiSp hiWs hiT
        (Or.inr ⟨C', us', pArgs', hleafNf, hpT⟩) (Or.inl hEqBack) hfsLen
  let rc : RootCtorNode A c j := {
    nFj := ctd.x.nF
    domAs := domAs
    nfAs := nfAs
    calls := calls
    fieldCalls := fieldCalls
    hDomLen := hdomLen
    hNfLen := hnfLen
    hCallsLen := hCallsLen
    hFieldCallsLen := hFcLen
    hFieldsEq := hFieldsEq
    hFieldGrad := fun i hi => by
      obtain ⟨_, nfaI, _, hnfaGet, _, _, hgr⟩ := hStep i hi
      rwa [List.getD_eq_getElem?_getD, hnfaGet, Option.getD_some]
    hSpineEquiv := hSpineEquiv
    hCallsSyn := fun i hi => by
      obtain ⟨nfI, nfaI, fc, _, hnfaGet, hfcGet, hsyn⟩ := hCallsSyn0 i hi
      refine ⟨nfI, ?_⟩
      simpa only [List.getD_eq_getElem?_getD, hnfaGet, hfcGet, Option.getD_some, Nat.zero_add] using hsyn
    hRecMatch := hRecMatch
  }
  refine ⟨added, rc, fun all hsl => ?_⟩
  have hParRoot : ParentAt A all 0 0 (rootPosFrame A) := Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hSl, hEdges⟩ := hCallsEdge0 all hsl hParRoot
  refine ⟨hSl, fun i hi => ?_⟩
  obtain ⟨nfaI, fc, hnfaGet, hfcGet, hEd⟩ := hEdges i hi
  simpa only [rc, List.getD_eq_getElem?_getD, hnfaGet, hfcGet, Option.getD_some, Nat.zero_add] using hEd

/-- Extract a depth-1 `ContNode` and its subtree for any auxiliary container class `k ≤ c < K`
from `h.aux_seeds c`. -/
private theorem extract_aux_seed {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    {c : Nat} (hge : spec.members.length ≤ c) (hc : c < w.g.cls.length)
    (baseId : Nat) (hbase1 : 1 ≤ baseId) :
    ∃ (added : List (ContNode A)) (nd : ContNode A),
      added.head? = some nd ∧
      (∃ cL < nd.cg.grpNames.length, nd.cg.grpClsRel cL c) ∧
      ∀ all : List (ContNode A), SliceAt all baseId added → NodeSliceOk A all baseId added := by
  obtain ⟨ci, cvC, capsC, holes0', pArgs, grpNames, cIdxs, instTys, grpClsRel, cLoc,
    _, hfC, hneQ, hNotMem, hneAll, husLen, hH0Len, hH0Ok, hpLen, hpArgs, _, _,
    hnd, hgrpEq, hcIdxsLen, hinstLen, hcLocLt, _, hLocRel, hinfFrame, hMem⟩ := h.aux_seeds c hge hc
  have hH0Eq : holes0' = A.holes0 := holes0_eq_canon A hH0Len hH0Ok
  subst hH0Eq
  have hpFrBase : ∀ a ∈ pArgs, Rules.Frame (rootPosFrame A).ctx.hi a := fun a ha => by
    obtain ⟨hlb, hfb, hfm, _⟩ := hpArgs a ha
    have hws : Expr.WScoped spec.posCtx.hi a := by
      have hfmWs : ∀ l ∈ a.fvarLeaves, Expr.WScoped l.1 l.2 := fun l hl => by
        obtain ⟨fv, hfv, hty⟩ := hfm l hl
        rw [hty]
        by_cases h1 : l.1 < spec.nP
        · rw [List.getElem?_append_left (by rw [h.g_params_len]; exact h1)] at hfv
          have hpa : rb.paramAs[l.1]? = some (rb.paramAs[l.1]'(by rw [rb.hParamAsLen]; exact h1)) :=
            List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact h1)
          exact (rb.hParamsFvs l.1 fv _ hfv hpa).2.1
        · rw [List.getElem?_append_right (by rw [h.g_params_len]; omega), h.g_params_len] at hfv
          have hmK : l.1 - spec.nP < spec.members.length := by
            have := (List.getElem?_eq_some_iff.mp hfv).1; rw [A.hHolesLen] at this; omega
          have hta : A.rpf.holeTyAs[l.1 - spec.nP]? =
              some (A.rpf.holeTyAs[l.1 - spec.nP]'(by rw [A.rpf.hHoleTyLen]; exact hmK)) :=
            List.getElem?_eq_getElem (by rw [A.rpf.hHoleTyLen]; exact hmK)
          have h0 := (A.rpf.hHoleDen (l.1 - spec.nP) fv _ hfv hta).1
          rwa [show spec.nP + (l.1 - spec.nP) = l.1 by omega] at h0
      have go : ∀ (e : Expr md), e.fvarsBelow spec.posCtx.hi →
          (∀ l ∈ e.fvarLeaves, Expr.WScoped l.1 l.2) → Expr.WScoped spec.posCtx.hi e := by
        intro e; induction e with
        | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp only [Expr.WScoped]
        | fvar i ty =>
          intro hfb0 hlw; simp only [Expr.WScoped]
          exact ⟨hfb0, hlw (i, ty) (by simp [Expr.fvarLeaves])⟩
        | app _ _ ih1 ih2 =>
          intro hfb0 hlw; simp only [Expr.WScoped]
          exact ⟨ih1 hfb0.1 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl]),
                 ih2 hfb0.2 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl])⟩
        | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
          intro hfb0 hlw; simp only [Expr.WScoped]
          exact ⟨ih1 hfb0.1 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl]),
                 ih2 hfb0.2 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl])⟩
        | letE _ _ _ _ ih1 ih2 ih3 =>
          intro hfb0 hlw; simp only [Expr.WScoped]
          exact ⟨ih1 hfb0.1 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl]),
                 ih2 hfb0.2.1 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl]),
                 ih3 hfb0.2.2 fun l hl => hlw l (by simp [Expr.fvarLeaves, hl])⟩
        | proj _ _ _ ih1 =>
          intro hfb0 hlw; simp only [Expr.WScoped]
          exact ih1 hfb0 fun l hl => hlw l (by simpa [Expr.fvarLeaves] using hl)
      exact go a hfb hfmWs
    exact ⟨hws, hlb, A.rpf.hLb hfm⟩
  have hpCPBase : ∀ a ∈ pArgs, CtxOkPrefix u.mp.base2 φ (rootPosFrame A).ctx.hi (rootPosFrame A).Δ a :=
    fun a ha => A.rpf.hCtxPrefix (hpArgs a ha).2.2.1
  have hMemStep : ∀ cL, cL < grpNames.length → ∃ cvCm capsCm ibs sM,
      env.find? (grpNames.getD cL default) = some (.indInfo cvCm capsCm) ∧
      cvCm.levelParams = cvC.levelParams ∧
      uInstPisWith pArgs (cvCm.type.instantiateLevelParams cvC.levelParams ci.lvls) = some (instTys.getD cL default) ∧
      (instTys.getD cL default).stripPis (cIdxs.getD cL 0) = some (ibs, .sort sM) ∧
      (∀ φ' : LevelParam → Nat, Level.eval φ' sM = Level.eval φ' spec.resSort) ∧
      (∀ b ∈ ibs, exprNoFvarIn spec.nP (rootPosFrame A).ctx.hi b.1 = true) ∧
      (∀ c_cls, grpClsRel cL c_cls →
        c_cls < w.g.cls.length ∧ ∃ ci', w.g.cls[c_cls]? = some ci' ∧
          ci'.ind = grpNames.getD cL default ∧
          RecClassMatchJ (rulesJW (md := md)) env spec w.memberSynTys w.g.params ci'.lvls ci'.ds ci.lvls
            (pArgs.map (uReplaceFVars (recNfBackMap spec.nP (rootPosFrame A).ctx.hi (rootPosFrame A).targets [])))) := by
    intro cL hcL
    match hMem cL hcL with
    | .mk hfm hlps hinst hstrip hsM hibs hrel _ _ =>
      exact ⟨_, _, _, _, hfm, hlps, hinst, hstrip, hsM, hibs, hrel⟩
  obtain ⟨cg, hcgLps, hcgNPc, hcgUs, hcgPArgs, hcgGrp, hcgCIdxs, hcgInst, hcgRel⟩ :=
    contGroupData_exists (rootPosFrame A) hfC hneQ hNotMem hneAll rfl rfl husLen hpLen
      hpFrBase hpCPBase hnd hgrpEq hcIdxsLen hinstLen hinfFrame hMemStep
  let thisId := baseId
  let thisDp := 1
  obtain ⟨childrenAdded, ctorOf, hChildren⟩ := seq_extract_range
    (β := fun cL => (j : Nat) → j < cg.D.nctors (cg.idxInD cL) → ContCtorNode A cg cL j)
    cg.grpNames.length (thisId + 1) (by omega)
    (fun all b sub => ParentAt A all thisId thisDp cg.pfExt → NodeSliceOk A all b sub)
    (fun all b _ => NodeSliceOk_nil A all b)
    (fun all b s₁ s₂ h1 h2 hpar => NodeSliceOk_append A all b s₁ s₂ (h1 hpar) (h2 hpar))
    (fun all cL _ ctorsFor =>
      ParentAt A all thisId thisDp cg.pfExt →
        ∀ j hj, ContCtorEdgesOk A all thisId thisDp cg cL j (ctorsFor j hj))
    (fun cL hcL bId hbId => by
      obtain ⟨addC, ctorsC, hC'⟩ := extract_recPosMem A (hMem cL (hcgGrp ▸ hcL))
        (rootPosFrame A) cg thisId thisDp rfl rfl rfl hcgLps hcgNPc hcgUs hcgPArgs hcgGrp
        hcgCIdxs hcgInst hcgRel hcL bId (by omega) (by omega)
      exact ⟨addC, ctorsC, fun all hsl =>
        ⟨fun hpar => (hC' all hsl hpar).1, fun hpar => (hC' all hsl hpar).2⟩⟩)
    (thisId + 1) (Nat.le_refl _)
  let thisNode : ContNode A := {
    dp := 1
    hDpPos := Nat.zero_lt_one
    baseAnc := 0
    pfBase := rootPosFrame A
    cg := cg
    ctorOf := ctorOf
  }
  refine ⟨thisNode :: childrenAdded, thisNode, rfl,
    ⟨cLoc, hcgGrp.symm ▸ hcLocLt, hcgRel.symm ▸ hLocRel⟩, fun all hsl => ?_⟩
  obtain ⟨hb1, hbLen, hgetThis⟩ := hsl.cons_head
  have hParThis : ParentAt A all thisId thisDp cg.pfExt :=
    Or.inr ⟨hb1, hbLen, thisNode, hgetThis, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hSlCh, hEdgesCh⟩ := hChildren all hsl.cons_tail
  have hThisOk : NodeEntryOk A all baseId thisNode :=
    ⟨hbase1, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩,
     fun cL hcL j hj => hEdgesCh cL hcL hParThis j hj⟩
  exact NodeSliceOk_cons A all baseId thisNode childrenAdded hThisOk (hSlCh hParThis)

/-! ### 5.2B.6: Node table assembly, `NestKit`, `NestNodeInd.ind_recNodesOn`, and `block_rec_induction` -/

/-- `lfpTuple` depends on `Is` only at components `< k`. -/
private theorem lfpTuple_congr_Is {w k : Nat} {Is₁ Is₂ : Nat → V} {Φ : (Nat → V) → Nat → V}
    (hIs : ∀ m, m < k → Is₁ m = Is₂ m) (hCl : ∃ L, IsClosedTuple w k Is₁ Φ L)
    {m : Nat} (hm : m < k) :
    lfpTuple w k Is₁ Φ m = lfpTuple w k Is₂ Φ m := by
  have hSp : ∀ X, InTupleSpace w k Is₁ X ↔ InTupleSpace w k Is₂ X := fun X =>
    ⟨fun h m' hm' => hIs m' hm' ▸ h m' hm', fun h m' hm' => (hIs m' hm').symm ▸ h m' hm'⟩
  have hLe : ∀ X Y, TupleLe k Is₁ X Y ↔ TupleLe k Is₂ X Y := fun X Y =>
    ⟨fun h m' hm' => hIs m' hm' ▸ h m' hm', fun h m' hm' => (hIs m' hm').symm ▸ h m' hm'⟩
  have hClIff : ∀ X, IsClosedTuple w k Is₁ Φ X ↔ IsClosedTuple w k Is₂ Φ X := fun X =>
    ⟨fun ⟨h1, h2⟩ => ⟨(hSp X).mp h1, (hLe _ _).mp h2⟩,
     fun ⟨h1, h2⟩ => ⟨(hSp X).mpr h1, (hLe _ _).mpr h2⟩⟩
  have hCl₂ : ∃ L, IsClosedTuple w k Is₂ Φ L := hCl.imp fun _ hL => (hClIff _).mp hL
  refine famSpace_ext (lfpTuple_mem w k Is₁ Φ m hm) (hIs m hm ▸ lfpTuple_mem w k Is₂ Φ m hm) fun t ht => ?_
  have ht₂ : t ∈ˢ Is₂ m := hIs m hm ▸ ht
  refine ext fun x => ?_
  rw [mem_app_lfpTuple hCl ht, mem_app_lfpTuple hCl₂ ht₂]
  exact ⟨fun h X hX => h X ((hClIff X).mpr hX), fun h X hX => h X ((hClIff X).mp hX)⟩

/-- Equal `teleOfFields` implies equal `idxSet`. -/
private theorem idxSet_eq_of_teleOfFields_eq {u : Nat} {ρ₁ ρ₂ : Nat → V} {Ids : List AnnotTerm}
    (hEq : Ix.Kernel.Semantics.teleOfFields ρ₁ Ids = Ix.Kernel.Semantics.teleOfFields ρ₂ Ids) :
    idxSet u ρ₁ Ids = idxSet u ρ₂ Ids := by
  have hIff : ∀ is : List V, SpineFit ρ₁ Ids is ↔ SpineFit ρ₂ Ids is := fun is => by
    rw [← fitsS_teleOfFields, hEq, fitsS_teleOfFields]
  refine ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨is, his, rfl⟩ := mem_idxSet_elim ht; exact tupW_mem ((hIff is).mp his)
  · obtain ⟨is, his, rfl⟩ := mem_idxSet_elim ht; exact tupW_mem ((hIff is).mpr his)

/-- `root_holeVal` membership in `abSyn.drop spec.nP` via `rb.synDropPi`. -/
private theorem root_holeVal_mem_synDrop {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    {m : Nat} (hm : m < spec.members.length)
    {Y : Nat → V} (hY : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y)
    {synTy : Expr md} {abSyn : List (Nat × Nat × AnnotTerm)}
    (hsyn : w.memberSynTys[m]? = some synTy)
    (hden : denoteMeta u.mp.base2.acval env φ 0 synTy = some (mkPisAV abSyn (.sort (spec.resSort.eval φ)))) :
    rb.D₀.holeVal φ (consList pVals ρ) Y m ∈ˢ
      interp V (consList pVals ρ) (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
  have hpFitD := (rb.hParamFit ρ pVals).mp hpFit
  rw [rb.synDropPi m hm hsyn hden ρ pVals hpFitD]
  have hmN : m < rb.D₀.N := by rw [rb.hN, rb.hK]; exact hm
  have hmem := holeVal_mem_mkPisAV rb.D₀ φ (consList pVals ρ) Y hmN hY
  have hpiEq : ∀ (Ids : List AnnotTerm) (σ : Nat → V),
      interp V σ (mkPisAV (Ids.map fun A => (0, 1, A)) (.sort (rb.D₀.w φ))) =
        piTeleR 1 (Ix.Kernel.Semantics.teleOfFields σ Ids) (fun _ => (univ (rb.D₀.w φ) : V)) := by
    intro Ids
    induction Ids with
    | nil => intro σ; rfl
    | cons A rest ih =>
      intro σ; simp only [List.map_cons, mkPisAV, interp_pi, Ix.Kernel.Semantics.teleOfFields, piTeleR_cons]
      exact piR_congr fun a _ => ih (cons a σ)
  rwa [hpiEq] at hmem

/-- `HoldsLe` between two root hole frames `rb.D₀.frame φ σB Y₁` and `rb.D₀.frame φ σB Y₂`
whenever `TupleLe rb.D₀.N (rb.D₀.idx φ σB) Y₁ Y₂`. -/
private theorem holdsLe_rootFrame {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ}
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    {Y₁ Y₂ : Nat → V}
    (hY₁ : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y₁)
    (hLe : TupleLe rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y₁ Y₂) :
    HoldsLe (spec.posCtx.holeQ spec.posCtx.hi)
      (rb.D₀.frame φ (consList pVals ρ) Y₁) (rb.D₀.frame φ (consList pVals ρ) Y₂) := by
  let σB := consList pVals ρ
  rintro ⟨pos, vs, y⟩ ⟨m, hmTot, rfl, hvsLen⟩ hy
  have hmk : m < spec.members.length := by
    simpa [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames] using hmTot
  have hmK : m < rb.D₀.k := rb.hK.symm ▸ hmk
  have hmN : m < rb.D₀.N := rb.hN.symm ▸ hmK
  have hpos : spec.posCtx.hi - 1 - (spec.posCtx.nP + m) = rb.D₀.k - 1 - m := by
    simp only [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, List.length_map, List.length_nil, Nat.add_zero]
    have := rb.hK; omega
  change y ∈ˢ vs.foldl app (rb.D₀.frame φ σB Y₁ (spec.posCtx.hi - 1 - (spec.posCtx.nP + m))) at hy
  change y ∈ˢ vs.foldl app (rb.D₀.frame φ σB Y₂ (spec.posCtx.hi - 1 - (spec.posCtx.nP + m)))
  rw [hpos] at hy ⊢
  unfold LfpDatum.frame at hy ⊢
  rw [consList_range_map_get _ σB rb.D₀.k m hmK] at hy ⊢
  obtain ⟨mem, synTy, abSyn, hmem, hsyn, _, _, habLen, habPos, hden, _, _, _, hDrop⟩ := rb.synOk m hmk
  have hDropPos : ∀ d ∈ abSyn.drop spec.nP, d.2.1 ≠ 0 := fun d hd => habPos d (List.mem_of_mem_drop hd)
  have hvsLen' : vs.length = (abSyn.drop spec.nP).length := by
    have hltK : m < spec.posCtx.k := by
      simpa [UniformBlockSpec.posCtx, PosCtx.k, UniformBlockSpec.memberNames] using hmk
    have har : spec.posCtx.holeAr m = mem.nIdx := by
      change (if m < spec.posCtx.k then spec.posCtx.nIdxs.getD m 0 else _) = mem.nIdx
      simp only [hltK, ↓reduceIte]
      simp only [UniformBlockSpec.posCtx, UniformBlockSpec.memberNIdxs,
        List.getD_eq_getElem?_getD, List.getElem?_map, hmem, Option.map_some, Option.getD_some]
    rw [hvsLen, har, List.length_drop, habLen]; omega
  have hMemDrop := root_holeVal_mem_synDrop hpFit hmk hY₁ hsyn hden
  have hFitDrop := spineFit_of_mem_foldl_app_mkPisAV hDropPos hvsLen' hMemDrop hy
  have hFitIds : SpineFit σB (rb.D₀.ids m φ) vs :=
    ((hDrop ρ pVals ((rb.hParamFit ρ pVals).mp hpFit)).1 vs).mp hFitDrop
  have hApp1 : vs.foldl app (rb.D₀.holeVal φ σB Y₁ m) = app (Y₁ m) (tupW (rb.D₀.u m φ) vs) :=
    appList_holeFam hFitIds
  have hApp2 : vs.foldl app (rb.D₀.holeVal φ σB Y₂ m) = app (Y₂ m) (tupW (rb.D₀.u m φ) vs) :=
    appList_holeFam hFitIds
  rw [hApp1] at hy; rw [hApp2]
  exact hLe m hmN _ (tupW_mem hFitIds) _ hy

/-- `HoldsLe` step across `contExtFrame`: lifts base `HoldsLe` and `TupleLe` on the pushed
container group to `HoldsLe` on `cg.pfExt`. -/
private theorem holdsLe_contExtFrame {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {pfBase : PosFrame A}
    (cg : ContGroupData pfBase)
    {σ₁ σ₂ Y₁ Y₂ : Nat → V}
    (hR : pfBase.R σ₁ σ₂)
    (hLeBase : HoldsLe (pfBase.ctx.holeQ pfBase.ctx.hi) σ₁ σ₂)
    (hY₁ : InTupleSpace (cg.D.w (Level.substFn φ cg.lpsC cg.us)) cg.D.N
      (cg.D.idx (Level.substFn φ cg.lpsC cg.us) (consList (cg.pAsBase.map (interp V σ₁)) σ₁)) Y₁)
    (hLeY : TupleLe cg.D.N
      (cg.D.idx (Level.substFn φ cg.lpsC cg.us) (consList (cg.pAsBase.map (interp V σ₁)) σ₁)) Y₁ Y₂) :
    let ψC := Level.substFn φ cg.lpsC cg.us
    HoldsLe (cg.pfExt.ctx.holeQ cg.pfExt.ctx.hi)
      (contExtFrame cg.D ψC cg.pAsBase cg.grpNames.length cg.idxInD σ₁ Y₁)
      (contExtFrame cg.D ψC cg.pAsBase cg.grpNames.length cg.idxInD σ₂ Y₂) := by
  intro ψC
  let nG := cg.grpNames.length
  let ρp₁ := consList (cg.pAsBase.map (interp V σ₁)) σ₁
  let ρp₂ := consList (cg.pAsBase.map (interp V σ₂)) σ₂
  rintro ⟨pos, vs, y⟩ ⟨r, hrTot, rfl, hvsLen⟩ hy
  rw [cg.hPfExtCtx, PosCtx.totalHoles_pushCont, cg.hCIdxsLen] at hrTot
  by_cases hrB : r < pfBase.ctx.totalHoles
  · have hpos : cg.pfExt.ctx.hi - 1 - (cg.pfExt.ctx.nP + r) =
        (pfBase.ctx.hi - 1 - (pfBase.ctx.nP + r)) + nG := by
      rw [cg.hPfExtCtx, PosCtx.hi_pushCont, cg.hCIdxsLen]
      dsimp only [PosCtx.pushCont, PosCtx.hi] at *; omega
    change y ∈ˢ vs.foldl app (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ₁ Y₁
      (cg.pfExt.ctx.hi - 1 - (cg.pfExt.ctx.nP + r))) at hy
    change y ∈ˢ vs.foldl app (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ₂ Y₂
      (cg.pfExt.ctx.hi - 1 - (cg.pfExt.ctx.nP + r)))
    rw [hpos] at hy ⊢
    unfold contExtFrame at hy ⊢
    rw [consList_get_ge _ σ₁ _ (by simp [nG])] at hy
    rw [consList_get_ge _ σ₂ _ (by simp [nG])]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel] at hy ⊢
    have hvsB : vs.length = pfBase.ctx.holeAr r := by
      rw [hvsLen, cg.hPfExtCtx, PosCtx.holeAr_pushCont_lt pfBase.ctx cg.cIdxs hrB]
    exact hLeBase (pfBase.ctx.hi - 1 - (pfBase.ctx.nP + r), vs, y) ⟨r, hrB, rfl, hvsB⟩ hy
  · let cL := r - pfBase.ctx.totalHoles
    have hcL : cL < nG := by omega
    obtain ⟨hcD, _⟩ := cg.hIdxInD cL hcL
    have hcN : cg.idxInD cL < cg.D.N := cg.hDwid.symm ▸ hcD
    have hpos : cg.pfExt.ctx.hi - 1 - (cg.pfExt.ctx.nP + r) = nG - 1 - cL := by
      rw [cg.hPfExtCtx, PosCtx.hi_pushCont, cg.hCIdxsLen]
      dsimp only [PosCtx.pushCont, PosCtx.hi] at *; omega
    change y ∈ˢ vs.foldl app (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ₁ Y₁
      (cg.pfExt.ctx.hi - 1 - (cg.pfExt.ctx.nP + r))) at hy
    change y ∈ˢ vs.foldl app (contExtFrame cg.D ψC cg.pAsBase nG cg.idxInD σ₂ Y₂
      (cg.pfExt.ctx.hi - 1 - (cg.pfExt.ctx.nP + r)))
    rw [hpos] at hy ⊢
    unfold contExtFrame at hy ⊢
    rw [consList_range_map_get _ σ₁ nG cL hcL] at hy
    rw [consList_range_map_get _ σ₂ nG cL hcL]
    have hvsLen' : vs.length = ((cg.D.ids (cg.idxInD cL) ψC).map fun A => (0, 1, A)).length := by
      rw [List.length_map, hvsLen, cg.hPfExtCtx, show r = pfBase.ctx.totalHoles + cL by omega,
        PosCtx.holeAr_pushCont_add, cg.hCIdxsEq cL hcL]
    have hMem1 := holeVal_mem_mkPisAV cg.D ψC ρp₁ Y₁ hcN hY₁
    have hFit1 : SpineFit ρp₁ (cg.D.ids (cg.idxInD cL) ψC) vs := by
      have h0 := spineFit_of_mem_foldl_app_mkPisAV (fun d hd => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact Nat.one_ne_zero) hvsLen' hMem1 hy
      simpa [List.map_map, Function.comp_def] using h0
    have hFit2 : SpineFit ρp₂ (cg.D.ids (cg.idxInD cL) ψC) vs := by
      rw [← fitsS_teleOfFields, ← cg.hTeleEq σ₁ σ₂ hR (cg.idxInD cL) hcN,
        fitsS_teleOfFields]
      exact hFit1
    have hApp1 : vs.foldl app (cg.D.holeVal ψC ρp₁ Y₁ (cg.idxInD cL)) =
        app (Y₁ (cg.idxInD cL)) (tupW (cg.D.u (cg.idxInD cL) ψC) vs) := appList_holeFam hFit1
    have hApp2 : vs.foldl app (cg.D.holeVal ψC ρp₂ Y₂ (cg.idxInD cL)) =
        app (Y₂ (cg.idxInD cL)) (tupW (cg.D.u (cg.idxInD cL) ψC) vs) := appList_holeFam hFit2
    rw [hApp1] at hy; rw [hApp2]
    exact hLeY (cg.idxInD cL) hcN _ (tupW_mem hFit1) _ hy

/-- Top-level assembly of the global container node list `nodes` and root constructor records
`rootCtors` from all root constructors (`c < k`) and auxiliary container seeds (`k ≤ c < K`). -/
private theorem extract_all_nodes {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (hNest : spec.members.length < w.g.cls.length) :
    ∃ (nodes : List (ContNode A))
      (rootCtors : (c : Nat) → c < spec.members.length → (j : Nat) → j < rb.D₀.nctors c →
        RootCtorNode A c j),
      NodeSliceOk A nodes 1 nodes ∧
      (∀ c (hc : c < spec.members.length) j (hj : j < rb.D₀.nctors c) i,
        i < (rootCtors c hc j hj).nFj →
          FieldCallEdgeOk A nodes 0 0 (rootPosFrame A) i ((rootCtors c hc j hj).nfAs.getD i default)
            ((rootCtors c hc j hj).fieldCalls.getD i (fun _ => False, 0)).1
            ((rootCtors c hc j hj).fieldCalls.getD i (fun _ => False, 0)).2
            ((rootCtors c hc j hj).calls.getD i .none)) ∧
      (∀ c, spec.members.length ≤ c → c < w.g.cls.length →
        ∃ b nd cL, 1 ≤ b ∧ b ≤ nodes.length ∧ nodes[b - 1]? = some nd ∧
          cL < nd.cg.grpNames.length ∧ nd.cg.grpClsRel cL c) := by
  -- 1. Extract all root constructors across `c < spec.members.length`, `j < rb.D₀.nctors c`
  obtain ⟨rootNodes, rootCtors, hRoot⟩ := seq_extract_range
    (β := fun c => (j : Nat) → j < rb.D₀.nctors c → RootCtorNode A c j)
    spec.members.length 1 (Nat.le_refl 1) (NodeSliceOk A) (NodeSliceOk_nil A) (NodeSliceOk_append A)
    (fun all c _ rcs => ∀ j hj i, i < (rcs j hj).nFj →
      FieldCallEdgeOk A all 0 0 (rootPosFrame A) i ((rcs j hj).nfAs.getD i default)
        ((rcs j hj).fieldCalls.getD i (fun _ => False, 0)).1
        ((rcs j hj).fieldCalls.getD i (fun _ => False, 0)).2
        ((rcs j hj).calls.getD i .none))
    (fun c hc bId hbId =>
      seq_extract_range (β := fun j => RootCtorNode A c j)
        (rb.D₀.nctors c) 1 (Nat.le_refl 1) (NodeSliceOk A) (NodeSliceOk_nil A) (NodeSliceOk_append A)
        (fun all j _ rc => ∀ i, i < rc.nFj →
          FieldCallEdgeOk A all 0 0 (rootPosFrame A) i (rc.nfAs.getD i default)
            (rc.fieldCalls.getD i (fun _ => False, 0)).1
            (rc.fieldCalls.getD i (fun _ => False, 0)).2
            (rc.calls.getD i .none))
        (fun j hj bId' hbId' => extract_root_ctor A hNest hc hj bId' hbId')
        bId hbId)
    1 (Nat.le_refl 1)
  -- 2. Extract all auxiliary seeds across `k ≤ c < K`
  obtain ⟨auxNodes, auxIds, hAux⟩ := seq_extract_range
    (β := fun _ => Nat × ContNode A)
    (w.g.cls.length - spec.members.length) 1 (Nat.le_refl 1)
    (NodeSliceOk A) (NodeSliceOk_nil A) (NodeSliceOk_append A)
    (fun all kIdx _ pair =>
      1 ≤ pair.1 ∧ pair.1 ≤ all.length ∧ all[pair.1 - 1]? = some pair.2 ∧
      ∃ cL < pair.2.cg.grpNames.length, pair.2.cg.grpClsRel cL (spec.members.length + kIdx))
    (fun kIdx hkIdx bId hbId => by
      obtain ⟨addC, ndC, hHead, hRel, hSl⟩ :=
        extract_aux_seed A (c := spec.members.length + kIdx) (by omega) (by omega) bId hbId
      refine ⟨addC, (bId, ndC), fun all hsl => ⟨hSl all hsl, ?_⟩⟩
      cases addC with
      | nil => simp at hHead
      | cons x rest =>
        simp only [List.head?_cons, Option.some.injEq] at hHead
        subst hHead
        obtain ⟨hb1, hbLen, hget⟩ := hsl.cons_head
        exact ⟨hb1, hbLen, hget, hRel⟩)
    (1 + rootNodes.length) (by omega)
  let nodes := rootNodes ++ auxNodes
  have hslAll : SliceAt nodes 1 (rootNodes ++ auxNodes) := SliceAt.self nodes
  obtain ⟨hSlR, hEdR⟩ := hRoot nodes hslAll.append_left
  obtain ⟨hSlA, hOutA⟩ := hAux nodes hslAll.append_right
  refine ⟨nodes, rootCtors, NodeSliceOk_append A nodes 1 rootNodes auxNodes hSlR hSlA,
    fun c hc j hj i hi => hEdR c hc j hj i hi, fun c hge hc => ?_⟩
  have hkIdx : c - spec.members.length < w.g.cls.length - spec.members.length := by omega
  obtain ⟨hb1, hbLen, hget, cL, hcL, hrel⟩ := hOutA (c - spec.members.length) hkIdx
  rw [show spec.members.length + (c - spec.members.length) = c by omega] at hrel
  exact ⟨(auxIds _ hkIdx).1, (auxIds _ hkIdx).2, cL, hb1, hbLen, hget, hcL, hrel⟩

/-- Clause for node `b` (`0` = root, `b ≥ 1` = container node `nodes[b - 1]`). -/
private noncomputable def nestCl {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A)) :
    Nat → SClause V (Nat → V)
  | 0 => {
      w := rb.D₀.w φ
      N := rb.D₀.N
      Is := rb.D₀.idx φ (consList pVals ρ)
      Φ := fun _ => rb.D₀.Φ φ (consList pVals ρ)
      Fits := fun _ => rb.D₀.HFits φ (consList pVals ρ)
      inj := rb.D₀.inj φ
    }
  | idx + 1 =>
    if hlt : idx < nodes.length then
      let nd := nodes[idx]
      let ψC := Level.substFn φ nd.cg.lpsC nd.cg.us
      let ρpOf : (Nat → V) → Nat → V := fun σ => consList (nd.cg.pAsBase.map (interp V σ)) σ
      { w := nd.cg.D.w ψC
        N := nd.cg.D.N
        Is := nd.cg.D.idx ψC (ρpOf nd.pfBase.frExt)
        Φ := fun σ => nd.cg.D.Φ ψC (ρpOf σ)
        Fits := fun σ => nd.cg.D.HFits ψC (ρpOf σ)
        inj := nd.cg.D.inj ψC }
    else { w := 0, N := 0, Is := fun _ => empty, Φ := fun _ _ _ => empty,
           Fits := fun _ _ _ _ _ _ => False, inj := fun _ _ _ => pt }

/-- True frame for node `b` (`0` = root frame, `b ≥ 1` = `nd.pfBase.frExt`). -/
private noncomputable def nestFr {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A)) :
    Nat → Nat → V
  | 0 => (rootPosFrame A).frExt
  | idx + 1 => if hlt : idx < nodes.length then nodes[idx].pfBase.frExt else fun _ => pt

/-- Depth of node `b` (`0` at root, `nd.dp ≥ 1` at container nodes). -/
private def nestDp {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A)) : Nat → Nat
  | 0 => 0
  | idx + 1 => if hlt : idx < nodes.length then nodes[idx].dp else 0

/-- Index-tuple level `D.u c ψ` for node `b`, component `c`. -/
private def nestCompU {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A)) : Nat → Nat → Nat
  | 0, c => rb.D₀.u c φ
  | idx + 1, c =>
    if hlt : idx < nodes.length then
      let nd := nodes[idx]
      nd.cg.D.u c (Level.substFn φ nd.cg.lpsC nd.cg.us)
    else 0

/-- Class-to-node relation for `NestNodeInd.ind_recNodesOn`. -/
private def nestRel {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A)) (c : Nat) : Nat → Prop
  | 0 => c < spec.members.length
  | idx + 1 => ∃ hlt : idx < nodes.length,
      let nd := nodes[idx]
      ∃ cL < nd.cg.grpNames.length, nd.cg.grpClsRel cL c

/-- Component index `mOf c` inside any node visiting class `c` (independent of node!). -/
private def nestMOf {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} (pr : PrefixAndRecTyData u h φ rb)
    (c : Nat) : Nat :=
  if hc : c < w.g.cls.length then (pr.cdOf c hc).mc else 0

/-- Unique `(ownerNode, ownerComp)` owning active hole `hIdx` in node `b`'s extended frame. -/
private def nestHoleTarget {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A))
    (hNodesOk : NodeSliceOk A nodes 1 nodes) : Nat → Nat → Nat × Nat
  | 0, hIdx => (0, hIdx)
  | idx + 1, hIdx =>
    if hlt : idx < nodes.length then
      let nd := nodes[idx]
      if nd.pfBase.ctx.totalHoles ≤ hIdx then
        (idx + 1, nd.cg.idxInD (hIdx - nd.pfBase.ctx.totalHoles))
      else
        have hAncLt : nd.baseAnc < idx + 1 := by
          have hE := hNodesOk idx hlt
          simpa [Nat.add_comm] using hE.1
        nestHoleTarget A nodes hNodesOk nd.baseAnc hIdx
    else (0, 0)
termination_by b _ => b

/-- Properties of `nestHoleTarget`: maps every hole `r < pf_b.ctx.totalHoles` to an owner node
`b' ≤ b` with `c' < (nestCl b').N`, matching `nestRel`, `nestMOf`, and `nestCompU`. -/
private theorem nestHoleTarget_spec {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A))
    (hNodesOk : NodeSliceOk A nodes 1 nodes) :
    ∀ (b : Nat), b < nodes.length + 1 →
      let pfB : PosFrame A :=
        match b with
        | 0 => rootPosFrame A
        | idx + 1 => if hlt : idx < nodes.length then nodes[idx].cg.pfExt else rootPosFrame A
      ∀ r, r < pfB.ctx.totalHoles →
        let p := nestHoleTarget A nodes hNodesOk b r
        p.1 < nodes.length + 1 ∧ p.2 < (nestCl A nodes p.1).N ∧
        (∀ t_cls, pfB.holeCls r t_cls →
          nestRel A nodes t_cls p.1 ∧ nestMOf pr t_cls = p.2 ∧
          ∀ hc : t_cls < w.g.cls.length,
            let cdT := pr.cdOf t_cls hc
            nestCompU A nodes p.1 p.2 = cdT.D.u cdT.mc (Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls)) := by
  intro b
  refine Nat.strongRecOn b fun b ih => by
    intro hb
    dsimp only
    intro r hr
    cases b with
    | zero =>
      have hrk : r < spec.members.length := by
        simpa [rootPosFrame, UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k,
          UniformBlockSpec.memberNames] using hr
      unfold nestHoleTarget
      refine ⟨Nat.zero_lt_succ _, by simp [nestCl, rb.hN, rb.hK, hrk], fun t_cls ht => ?_⟩
      obtain ⟨_, rfl⟩ := ht
      have hc : t_cls < w.g.cls.length := Nat.lt_of_lt_of_le hrk h.g_cls_ge
      obtain ⟨hDeq, hmcEq, hψEq, _⟩ := (pr.cdOf t_cls hc).hRoot hrk
      refine ⟨hrk, by simp [nestMOf, hc, hmcEq], fun _ => ?_⟩
      simp only [nestCompU, hDeq, hmcEq, hψEq]
    | succ idx =>
      have hlt : idx < nodes.length := by omega
      let nd := nodes[idx]
      have hr' : r < nd.cg.pfExt.ctx.totalHoles := by simpa [hlt] using hr
      have hrTot : r < nd.pfBase.ctx.totalHoles + nd.cg.grpNames.length := by
        rwa [nd.cg.hPfExtCtx, PosCtx.totalHoles_pushCont, nd.cg.hCIdxsLen] at hr'
      have hEntry : NodeEntryOk A nodes (idx + 1) nd := by
        have h0 := hNodesOk idx hlt; rwa [Nat.add_comm] at h0
      unfold nestHoleTarget
      simp only [hlt, ↓reduceDIte]
      by_cases hOwn : nd.pfBase.ctx.totalHoles ≤ r
      · simp only [nd, hOwn, ↓reduceIte]
        let cL := r - nd.pfBase.ctx.totalHoles
        have hcL : cL < nd.cg.grpNames.length := by omega
        obtain ⟨hcD, _⟩ := nd.cg.hIdxInD cL hcL
        refine ⟨by omega, by simp only [nestCl, hlt, ↓reduceDIte]; exact nd.cg.hDwid.symm ▸ hcD, fun t_cls ht => ?_⟩
        have ht' : nd.cg.pfExt.holeCls r t_cls := by simpa [hlt] using ht
        rw [nd.cg.hPfExtHoleCls] at ht'
        simp only [pushHoleCls, show ¬ r < nd.pfBase.ctx.totalHoles by omega, ↓reduceIte] at ht'
        obtain ⟨hcT, hDeq, hmcEq, hψEq, _⟩ := nd.cg.hClassEq cL t_cls hcL ht'
        refine ⟨⟨hlt, cL, hcL, ht'⟩, by simp only [nestMOf, hcT, ↓reduceDIte]; exact hmcEq, fun _ => ?_⟩
        simp only [nestCompU, hlt, ↓reduceDIte, hDeq, hmcEq, hψEq, cL, nd]
      · simp only [nd, hOwn, ↓reduceIte]
        have hrBase : r < nd.pfBase.ctx.totalHoles := by omega
        have hAncLt : nd.baseAnc < idx + 1 := hEntry.1
        rcases hEntry.2.1 with ⟨hAnc0, hCtx0, _, _, hHc0⟩ | ⟨hP1, hP2, ndP, hndP, _, hCtxP, _, _, hHcP⟩
        · have ih0 := ih nd.baseAnc hAncLt (by omega) r (by
            simp only [hAnc0, rootPosFrame]; rwa [← hCtx0])
          refine ⟨ih0.1, ih0.2.1, fun t_cls ht => ?_⟩
          have ht' : nd.cg.pfExt.holeCls r t_cls := by simpa [hlt] using ht
          rw [nd.cg.hPfExtHoleCls] at ht'
          simp only [pushHoleCls, hrBase, ↓reduceIte] at ht'
          exact ih0.2.2 t_cls (by simpa [hAnc0, hHc0] using ht')
        · cases hAncEq : nd.baseAnc with
          | zero => omega
          | succ pIdx =>
            have hpLt : pIdx < nodes.length := by omega
            have hndPEq : nodes[pIdx] = ndP :=
              Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans (by simpa [hAncEq] using hndP))
            subst hndPEq
            have ihP := ih (pIdx + 1) (hAncEq ▸ hAncLt) (by omega) r (by
              simp only [hpLt, ↓reduceDIte]; rwa [← hCtxP])
            refine ⟨ihP.1, ihP.2.1, fun t_cls ht => ?_⟩
            have ht' : nd.cg.pfExt.holeCls r t_cls := by simpa [hlt] using ht
            rw [nd.cg.hPfExtHoleCls] at ht'
            simp only [pushHoleCls, hrBase, ↓reduceIte] at ht'
            exact ihP.2.2 t_cls (by simp only [hpLt, ↓reduceDIte]; rwa [← hHcP])

/-- Admissible frames `NestAdm` for `NestKit`: inductively tracks the chain of separated
ancestor tuples from node `b` back to the root block `0`. -/
private inductive NestAdm {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A))
    (G : Nat → Nat → V → V → Prop) : Nat → (Nat → V) → Prop where
  | root : NestAdm A nodes G 0 (nestFr A nodes 0)
  | base0 {idx : Nat} (hlt : idx < nodes.length) (hanc : nodes[idx].baseAnc = 0)
      (Y₀ : Nat → V) (hY₀ : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y₀)
      (hG₀ : ∀ m, m < rb.D₀.N → ∀ t, t ∈ˢ rb.D₀.idx φ (consList pVals ρ) m →
        ∀ y, y ∈ˢ app (Y₀ m) t → G 0 m t y) :
      NestAdm A nodes G (idx + 1) (rb.D₀.frame φ (consList pVals ρ) Y₀)
  | basePos {idx pIdx : Nat} (hlt : idx < nodes.length) (hpLt : pIdx < nodes.length)
      (hanc : nodes[idx].baseAnc = pIdx + 1)
      (ρ_p : Nat → V) (hAdmP : NestAdm A nodes G (pIdx + 1) ρ_p)
      (Y_p : Nat → V)
      (hYp : InTupleSpace (nestCl A nodes (pIdx + 1)).w (nestCl A nodes (pIdx + 1)).N
        (nestCl A nodes (pIdx + 1)).Is Y_p)
      (hGp : ∀ cD, cD < (nestCl A nodes (pIdx + 1)).N → ∀ t, t ∈ˢ (nestCl A nodes (pIdx + 1)).Is cD →
        ∀ y, y ∈ˢ app (Y_p cD) t → G (pIdx + 1) cD t y) :
      NestAdm A nodes G (idx + 1)
        (contExtFrame nodes[pIdx].cg.D (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
          nodes[pIdx].cg.pAsBase nodes[pIdx].cg.grpNames.length nodes[pIdx].cg.idxInD ρ_p Y_p)

private theorem NestAdm.mono {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {nodes : List (ContNode A)}
    {G G' : Nat → Nat → V → V → Prop} (hImp : ∀ b c t y, G b c t y → G' b c t y)
    {b : Nat} {σ : Nat → V} (hAdm : NestAdm A nodes G b σ) : NestAdm A nodes G' b σ := by
  induction hAdm with
  | root => exact .root
  | base0 hlt hanc Y₀ hY₀ hG₀ =>
    exact .base0 hlt hanc Y₀ hY₀ fun m hm t ht y hy => hImp _ _ _ _ (hG₀ m hm t ht y hy)
  | basePos hlt hpLt hanc ρ_p _ Y_p hYp hGp ih =>
    exact .basePos hlt hpLt hanc ρ_p ih Y_p hYp fun cD hcD t ht y hy => hImp _ _ _ _ (hGp cD hcD t ht y hy)

/-- Every admissible frame for container node `idx + 1` is `nd.pfBase.R`-related to `nd.pfBase.frExt`. -/
private theorem NestAdm.pfBaseR {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {nodes : List (ContNode A)}
    (hNodesOk : NodeSliceOk A nodes 1 nodes) {G : Nat → Nat → V → V → Prop}
    {b : Nat} {σ : Nat → V} (hAdm : NestAdm A nodes G b σ) :
    ∀ idx (hlt : idx < nodes.length), b = idx + 1 →
      nodes[idx].pfBase.R σ nodes[idx].pfBase.frExt := by
  induction hAdm with
  | root => intro _ _ h0; exact nomatch h0
  | base0 hlt hanc Y₀ hY₀ _ =>
    intro idx' hlt' heq
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨_, _, hR0, hFr0, _⟩ | ⟨hP1, _⟩
    · rw [hR0, hFr0]; exact ⟨Y₀, _, hY₀, lfpTuple_mem _ _ _ _, rfl, rfl⟩
    · omega
  | @basePos _ pIdx hlt hpLt hanc ρ_p _ Y_p hYp _ ih =>
    intro idx' hlt' heq
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨hAnc0, _⟩ | ⟨_, _, ndP, hndP, _, _, hRP, hFrP, _⟩
    · omega
    · have hndPEq : nodes[pIdx] = ndP :=
        Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans (by simpa [hanc] using hndP))
      subst hndPEq
      have hRp := ih pIdx hpLt rfl
      have hIdxEq : ∀ cD, cD < nodes[pIdx].cg.D.N →
          nodes[pIdx].cg.D.idx (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            (consList (nodes[pIdx].cg.pAsBase.map (interp V ρ_p)) ρ_p) cD =
          (nestCl A nodes (pIdx + 1)).Is cD := fun cD hcD => by
        simp only [nestCl, hpLt, ↓reduceDIte]
        exact idxSet_eq_of_teleOfFields_eq (nodes[pIdx].cg.hTeleEq ρ_p _ hRp cD hcD)
      have hYpAt : InTupleSpace (nodes[pIdx].cg.D.w (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us))
          nodes[pIdx].cg.D.N
          (nodes[pIdx].cg.D.idx (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            (consList (nodes[pIdx].cg.pAsBase.map (interp V ρ_p)) ρ_p)) Y_p := by
        intro cD hcD; rw [hIdxEq cD hcD]
        simpa [nestCl, hpLt] using hYp cD (by simpa [nestCl, hpLt] using hcD)
      rw [hRP, hFrP, nodes[pIdx].cg.hPfExtR, nodes[pIdx].cg.hPfExtFr]
      exact ⟨ρ_p, nodes[pIdx].pfBase.frExt, Y_p, _, hRp, hYpAt, lfpTuple_mem _ _ _ _, rfl, rfl⟩

/-- When `G` implies true-class membership, every admissible frame lies below `nd.pfBase.frExt`
under `HoldsLe`. -/
private theorem NestAdm.holdsLe {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {nodes : List (ContNode A)}
    (hNodesOk : NodeSliceOk A nodes 1 nodes) {G : Nat → Nat → V → V → Prop}
    (hGTrue : ∀ b' c t y, G b' c t y →
      y ∈ˢ app ((nestCl A nodes b').carrier (nestFr A nodes b') c) t)
    {b : Nat} {σ : Nat → V} (hAdm : NestAdm A nodes G b σ) :
    ∀ idx (hlt : idx < nodes.length), b = idx + 1 →
      HoldsLe (nodes[idx].pfBase.ctx.holeQ nodes[idx].pfBase.ctx.hi) σ nodes[idx].pfBase.frExt := by
  induction hAdm with
  | root => intro _ _ h0; exact nomatch h0
  | base0 hlt hanc Y₀ hY₀ hG₀ =>
    intro idx' hlt' heq
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨_, hCtx0, _, hFr0, _⟩ | ⟨hP1, _⟩
    · rw [hCtx0, hFr0]
      exact holdsLe_rootFrame hpFit hY₀ fun m hm t ht y hy =>
        hGTrue 0 m t y (hG₀ m hm t ht y hy)
    · omega
  | @basePos _ pIdx hlt hpLt hanc ρ_p hAdmP Y_p hYp hGp ih =>
    intro idx' hlt' heq
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨hAnc0, _⟩ | ⟨_, _, ndP, hndP, _, hCtxP, _, hFrP, _⟩
    · omega
    · have hndPEq : nodes[pIdx] = ndP :=
        Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans (by simpa [hanc] using hndP))
      subst hndPEq
      have hRp := hAdmP.pfBaseR hNodesOk pIdx hpLt rfl
      have hIdxEq : ∀ cD, cD < nodes[pIdx].cg.D.N →
          nodes[pIdx].cg.D.idx (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            (consList (nodes[pIdx].cg.pAsBase.map (interp V ρ_p)) ρ_p) cD =
          (nestCl A nodes (pIdx + 1)).Is cD := fun cD hcD => by
        simp only [nestCl, hpLt, ↓reduceDIte]
        exact idxSet_eq_of_teleOfFields_eq (nodes[pIdx].cg.hTeleEq ρ_p _ hRp cD hcD)
      have hYpAt : InTupleSpace (nodes[pIdx].cg.D.w (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us))
          nodes[pIdx].cg.D.N
          (nodes[pIdx].cg.D.idx (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            (consList (nodes[pIdx].cg.pAsBase.map (interp V ρ_p)) ρ_p)) Y_p := by
        intro cD hcD; rw [hIdxEq cD hcD]
        simpa [nestCl, hpLt] using hYp cD (by simpa [nestCl, hpLt] using hcD)
      have hLeP : TupleLe nodes[pIdx].cg.D.N
          (nodes[pIdx].cg.D.idx (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            (consList (nodes[pIdx].cg.pAsBase.map (interp V ρ_p)) ρ_p)) Y_p
          (nodes[pIdx].cg.D.carrier (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            (consList (nodes[pIdx].cg.pAsBase.map (interp V nodes[pIdx].pfBase.frExt)) nodes[pIdx].pfBase.frExt)) := by
        intro cD hcD t ht y hy
        have ht' : t ∈ˢ (nestCl A nodes (pIdx + 1)).Is cD := hIdxEq cD hcD ▸ ht
        have hG := hGTrue (pIdx + 1) cD t y (hGp cD (by simpa [nestCl, hpLt] using hcD) t ht' y hy)
        simpa [nestCl, nestFr, SClause.carrier, LfpDatum.carrier, hpLt] using hG
      rw [hCtxP, hFrP, nodes[pIdx].cg.hPfExtFr]
      exact holdsLe_contExtFrame nodes[pIdx].cg hRp (ih pIdx hpLt rfl) hYpAt hLeP

/-- Root-suffix extraction for reset `.cont` children: shifting any admissible frame of a
container node down to `spec.posCtx.hi` recovers a root frame `rb.D₀.frame φ σB Y₀` holding
elements satisfying `G 0`. -/
private theorem NestAdm.rootShift {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {nodes : List (ContNode A)}
    (hNodesOk : NodeSliceOk A nodes 1 nodes) {G : Nat → Nat → V → V → Prop}
    {b : Nat} {σ : Nat → V} (hAdm : NestAdm A nodes G b σ) :
    ∀ idx (hlt : idx < nodes.length), b = idx + 1 →
      ∃ Y₀, InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y₀ ∧
        (∀ m, m < rb.D₀.N → ∀ t, t ∈ˢ rb.D₀.idx φ (consList pVals ρ) m →
          ∀ y, y ∈ˢ app (Y₀ m) t → G 0 m t y) ∧
        shiftFrame (nodes[idx].pfBase.ctx.hi - spec.posCtx.hi) σ =
          rb.D₀.frame φ (consList pVals ρ) Y₀ := by
  induction hAdm with
  | root => intro _ _ h0; exact nomatch h0
  | base0 hlt hanc Y₀ hY₀ hG₀ =>
    intro idx' hlt' heq
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨_, hCtx0, _⟩ | ⟨hP1, _⟩
    · refine ⟨Y₀, hY₀, hG₀, ?_⟩
      rw [hCtx0, Nat.sub_self]; funext j; simp [shiftFrame]
    · omega
  | @basePos _ pIdx hlt hpLt hanc ρ_p _ Y_p _ _ ih =>
    intro idx' hlt' heq
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨hAnc0, _⟩ | ⟨_, _, ndP, hndP, _, hCtxP, _⟩
    · omega
    · have hndPEq : nodes[pIdx] = ndP :=
        Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans (by simpa [hanc] using hndP))
      subst hndPEq
      obtain ⟨Y₀, hY₀, hG₀, hShP⟩ := ih pIdx hpLt rfl
      refine ⟨Y₀, hY₀, hG₀, ?_⟩
      have hdiff : nodes[idx'].pfBase.ctx.hi - spec.posCtx.hi =
          (nodes[pIdx].pfBase.ctx.hi - spec.posCtx.hi) + nodes[pIdx].cg.grpNames.length := by
        rw [hCtxP, nodes[pIdx].cg.hPfExtCtx, PosCtx.hi_pushCont, nodes[pIdx].cg.hCIdxsLen]
        have := nodes[pIdx].pfBase.hHiGe; omega
      rw [hdiff]
      have hsh : shiftFrame ((nodes[pIdx].pfBase.ctx.hi - spec.posCtx.hi) + nodes[pIdx].cg.grpNames.length)
          (contExtFrame nodes[pIdx].cg.D (Level.substFn φ nodes[pIdx].cg.lpsC nodes[pIdx].cg.us)
            nodes[pIdx].cg.pAsBase nodes[pIdx].cg.grpNames.length nodes[pIdx].cg.idxInD ρ_p Y_p) =
          shiftFrame (nodes[pIdx].pfBase.ctx.hi - spec.posCtx.hi) ρ_p := by
        funext j; simp only [shiftFrame, contExtFrame]
        rw [show j + ((nodes[pIdx].pfBase.ctx.hi - spec.posCtx.hi) + nodes[pIdx].cg.grpNames.length) =
          (j + (nodes[pIdx].pfBase.ctx.hi - spec.posCtx.hi)) + nodes[pIdx].cg.grpNames.length by omega]
        rw [consList_get_ge _ ρ_p _ (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
      rw [hsh, hShP]

/-- Ancestor hole lookup along an admissible frame: for any `r < nodes[idx].pfBase.ctx.totalHoles`,
the slot `σ (pfBase.ctx.hi - 1 - (spec.nP + r))` holds `Y'` at owner `(b', c') := nestHoleTarget nd.baseAnc r`
satisfying `G b' c'`. -/
private theorem NestAdm.holeLookup {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {nodes : List (ContNode A)}
    (hNodesOk : NodeSliceOk A nodes 1 nodes) {G : Nat → Nat → V → V → Prop}
    {b : Nat} {σ : Nat → V} (hAdm : NestAdm A nodes G b σ) :
    ∀ idx (hlt : idx < nodes.length), b = idx + 1 →
      ∀ r, r < nodes[idx].pfBase.ctx.totalHoles →
        let p := nestHoleTarget A nodes hNodesOk nodes[idx].baseAnc r
        p.1 < nodes.length + 1 ∧ p.2 < (nestCl A nodes p.1).N ∧
        ∀ (is' : List V) (y : V) (iAs : List AnnotTerm) (τ_leaf : Nat → V),
          iAs.length = nodes[idx].pfBase.ctx.holeAr r →
          is' = iAs.map (interp V τ_leaf) →
          WellDenotedV V τ_leaf (AnnotTerm.mkAppN (.bvar 0) iAs) →
          τ_leaf 0 = σ (nodes[idx].pfBase.ctx.hi - 1 - (spec.nP + r)) →
          y ∈ˢ appList (σ (nodes[idx].pfBase.ctx.hi - 1 - (spec.nP + r))) is' →
          tupW (nestCompU A nodes p.1 p.2) is' ∈ˢ (nestCl A nodes p.1).Is p.2 ∧
          G p.1 p.2 (tupW (nestCompU A nodes p.1 p.2) is') y := by
  induction hAdm with
  | root => intro _ _ h0; exact nomatch h0
  | base0 hlt hanc Y₀ hY₀ hG₀ =>
    intro idx' hlt' heq r hr
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨_, hCtx0, _⟩ | ⟨hP1, _⟩
    · have hrk : r < spec.members.length := by
        rw [hCtx0] at hr
        simpa [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames] using hr
      have hrK : r < rb.D₀.k := rb.hK.symm ▸ hrk
      have hrN : r < rb.D₀.N := rb.hN.symm ▸ hrK
      simp only [hanc, nestHoleTarget]
      refine ⟨Nat.zero_lt_succ _, by simpa [nestCl] using hrN, fun is' y iAs τ_leaf hiLen hisEq hWd hτ0 hy => ?_⟩
      have hpos : nodes[idx'].pfBase.ctx.hi - 1 - (spec.nP + r) = rb.D₀.k - 1 - r := by
        rw [hCtx0]; simp only [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
          UniformBlockSpec.memberNames, List.length_map, List.length_nil, Nat.add_zero]
        have := rb.hK; omega
      rw [hpos] at hτ0 hy
      unfold LfpDatum.frame at hτ0 hy
      rw [consList_range_map_get _ (consList pVals ρ) rb.D₀.k r hrK] at hτ0 hy
      obtain ⟨mem, synTy, abSyn, hmem, hsyn, _, _, habLen, habPos, hden, _, _, _, hDrop⟩ := rb.synOk r hrk
      have hDropPos : ∀ d ∈ abSyn.drop spec.nP, d.2.1 ≠ 0 := fun d hd => habPos d (List.mem_of_mem_drop hd)
      have hiLen' : iAs.length = (abSyn.drop spec.nP).length := by
        have hltK : r < spec.posCtx.k := by
          simpa [UniformBlockSpec.posCtx, PosCtx.k, UniformBlockSpec.memberNames] using hrk
        have har : nodes[idx'].pfBase.ctx.holeAr r = mem.nIdx := by
          rw [hCtx0]
          change (if r < spec.posCtx.k then spec.posCtx.nIdxs.getD r 0 else _) = mem.nIdx
          simp only [hltK, ↓reduceIte]
          simp only [UniformBlockSpec.posCtx, UniformBlockSpec.memberNIdxs,
            List.getD_eq_getElem?_getD, List.getElem?_map, hmem, Option.map_some, Option.getD_some]
        rw [hiLen, har, List.length_drop, habLen]; omega
      have hMemDrop : interp V τ_leaf (.bvar 0) ∈ˢ
          interp V (consList pVals ρ) (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
        rw [interp_bvar, hτ0]; exact root_holeVal_mem_synDrop hpFit hrk hY₀ hsyn hden
      have hFitDrop := spineFit_of_wellDenoted_mkAppN_pi_gen
        (σ := consList pVals ρ) (ab := abSyn.drop spec.nP) (ret := .sort (spec.resSort.eval φ))
        hiLen' hDropPos hWd.1 hMemDrop
      rw [← hisEq] at hFitDrop
      have hFitIds : SpineFit (consList pVals ρ) (rb.D₀.ids r φ) is' :=
        ((hDrop ρ pVals ((rb.hParamFit ρ pVals).mp hpFit)).1 is').mp hFitDrop
      have hApp : appList (rb.D₀.holeVal φ (consList pVals ρ) Y₀ r) is' =
          app (Y₀ r) (tupW (rb.D₀.u r φ) is') := appList_holeFam hFitIds
      rw [hApp] at hy
      exact ⟨tupW_mem hFitIds, hG₀ r hrN _ (tupW_mem hFitIds) y hy⟩
    · omega
  | @basePos _ pIdx hlt hpLt hanc ρ_p hAdmP Y_p hYp hGp ih =>
    intro idx' hlt' heq r hr
    obtain rfl := (Nat.succ.inj heq).symm
    have hEntry : NodeEntryOk A nodes (idx' + 1) nodes[idx'] := by
      have h0 := hNodesOk idx' hlt'; rwa [Nat.add_comm] at h0
    rcases hEntry.2.1 with ⟨hAnc0, _⟩ | ⟨_, _, ndP, hndP, _, hCtxP, _, _, _⟩
    · omega
    · have hndPEq : nodes[pIdx] = ndP :=
        Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans (by simpa [hanc] using hndP))
      subst hndPEq
      let ndP' := nodes[pIdx]
      let ψP := Level.substFn φ ndP'.cg.lpsC ndP'.cg.us
      let nG := ndP'.cg.grpNames.length
      have hr' : r < ndP'.pfBase.ctx.totalHoles + nG := by
        rw [hCtxP, ndP'.cg.hPfExtCtx, PosCtx.totalHoles_pushCont, ndP'.cg.hCIdxsLen] at hr; exact hr
      have hRp := hAdmP.pfBaseR hNodesOk pIdx hpLt rfl
      simp only [hanc, nestHoleTarget, hpLt, ↓reduceDIte]
      by_cases hOwn : ndP'.pfBase.ctx.totalHoles ≤ r
      · simp only [ndP', hOwn, ↓reduceIte]
        let cL := r - ndP'.pfBase.ctx.totalHoles
        have hcL : cL < nG := by omega
        obtain ⟨hcD, _⟩ := ndP'.cg.hIdxInD cL hcL
        have hcN : ndP'.cg.idxInD cL < ndP'.cg.D.N := ndP'.cg.hDwid.symm ▸ hcD
        refine ⟨by omega, by simp only [nestCl, hpLt, ↓reduceDIte]; exact hcN,
          fun is' y iAs τ_leaf hiLen hisEq hWd hτ0 hy => ?_⟩
        have hpos : nodes[idx'].pfBase.ctx.hi - 1 - (spec.nP + r) = nG - 1 - cL := by
          rw [hCtxP, ndP'.cg.hPfExtCtx, PosCtx.hi_pushCont, ndP'.cg.hCIdxsLen]
          have := ndP'.pfBase.hCtxNP; dsimp only [PosCtx.hi] at *; omega
        rw [hpos] at hτ0 hy
        unfold contExtFrame at hτ0 hy
        rw [consList_range_map_get _ ρ_p nG cL hcL] at hτ0 hy
        have hIdxEq : ∀ c', c' < ndP'.cg.D.N →
            ndP'.cg.D.idx ψP (consList (ndP'.cg.pAsBase.map (interp V ρ_p)) ρ_p) c' =
            (nestCl A nodes (pIdx + 1)).Is c' := fun c' hc' => by
          simp only [nestCl, hpLt, ↓reduceDIte]
          exact idxSet_eq_of_teleOfFields_eq (ndP'.cg.hTeleEq ρ_p _ hRp c' hc')
        have hYpAt : InTupleSpace (ndP'.cg.D.w ψP) ndP'.cg.D.N
            (ndP'.cg.D.idx ψP (consList (ndP'.cg.pAsBase.map (interp V ρ_p)) ρ_p)) Y_p := by
          intro c' hc'; rw [hIdxEq c' hc']
          simpa [nestCl, hpLt] using hYp c' (by simpa [nestCl, hpLt] using hc')
        have hiLen' : iAs.length = ((ndP'.cg.D.ids (ndP'.cg.idxInD cL) ψP).map fun A => (0, 1, A)).length := by
          rw [List.length_map, hiLen, hCtxP, ndP'.cg.hPfExtCtx,
            show r = ndP'.pfBase.ctx.totalHoles + cL by omega,
            PosCtx.holeAr_pushCont_add, ndP'.cg.hCIdxsEq cL hcL]
        have hMem1 : interp V τ_leaf (.bvar 0) ∈ˢ
            interp V (consList (ndP'.cg.pAsBase.map (interp V ρ_p)) ρ_p)
              (mkPisAV ((ndP'.cg.D.ids (ndP'.cg.idxInD cL) ψP).map fun A => (0, 1, A)) (.sort (ndP'.cg.D.w ψP))) := by
          rw [interp_bvar, hτ0]
          exact holeVal_mem_mkPisAV ndP'.cg.D ψP _ Y_p hcN hYpAt
        have hFitIds : SpineFit (consList (ndP'.cg.pAsBase.map (interp V ρ_p)) ρ_p)
            (ndP'.cg.D.ids (ndP'.cg.idxInD cL) ψP) is' := by
          have h0 := spineFit_of_wellDenoted_mkAppN_pi_gen hiLen'
            (fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact Nat.one_ne_zero) hWd.1 hMem1
          simpa [List.map_map, Function.comp_def, ← hisEq] using h0
        have hApp : appList (ndP'.cg.D.holeVal ψP (consList (ndP'.cg.pAsBase.map (interp V ρ_p)) ρ_p)
            Y_p (ndP'.cg.idxInD cL)) is' =
            app (Y_p (ndP'.cg.idxInD cL)) (tupW (ndP'.cg.D.u (ndP'.cg.idxInD cL) ψP) is') :=
          appList_holeFam hFitIds
        rw [hApp] at hy
        have htMem : tupW (ndP'.cg.D.u (ndP'.cg.idxInD cL) ψP) is' ∈ˢ
            (nestCl A nodes (pIdx + 1)).Is (ndP'.cg.idxInD cL) := by
          rw [← hIdxEq _ hcN]; exact tupW_mem hFitIds
        have huEq : nestCompU A nodes (pIdx + 1) (ndP'.cg.idxInD cL) = ndP'.cg.D.u (ndP'.cg.idxInD cL) ψP := by
          simp [nestCompU, hpLt, ndP', ψP]
        rw [huEq]
        exact ⟨htMem, hGp _ (by simpa [nestCl, hpLt] using hcN) _ htMem y hy⟩
      · simp only [ndP', hOwn, ↓reduceIte]
        have hrBase : r < ndP'.pfBase.ctx.totalHoles := by omega
        have hih := ih pIdx hpLt rfl r hrBase
        refine ⟨hih.1, hih.2.1, fun is' y iAs τ_leaf hiLen hisEq hWd hτ0 hy => ?_⟩
        have hpos : nodes[idx'].pfBase.ctx.hi - 1 - (spec.nP + r) =
            (ndP'.pfBase.ctx.hi - 1 - (spec.nP + r)) + nG := by
          rw [hCtxP, ndP'.cg.hPfExtCtx, PosCtx.hi_pushCont, ndP'.cg.hCIdxsLen]
          have := ndP'.pfBase.hCtxNP; dsimp only [PosCtx.hi] at *; omega
        rw [hpos] at hτ0 hy
        unfold contExtFrame at hτ0 hy
        rw [consList_get_ge _ ρ_p _ (by simp [nG, ndP'])] at hτ0 hy
        simp only [List.length_map, List.length_range, nG, ndP', Nat.add_sub_cancel] at hτ0 hy
        have hiLenB : iAs.length = ndP'.pfBase.ctx.holeAr r := by
          rw [hiLen, hCtxP, ndP'.cg.hPfExtCtx, PosCtx.holeAr_pushCont_lt ndP'.pfBase.ctx ndP'.cg.cIdxs hrBase]
        exact hih.2.2 is' y iAs τ_leaf hiLenB hisEq hWd hτ0 hy

/-- `NestKit.top`: every node's true frame `nestFr b` is admissible once all shallower nodes'
true elements satisfy `G`. -/
private theorem NestAdm.top {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    {A : NestAmb u h φ rb pr ρ pVals hpFit} {nodes : List (ContNode A)}
    (hNodesOk : NodeSliceOk A nodes 1 nodes) :
    ∀ (b : Nat), b < nodes.length + 1 → ∀ (G : Nat → Nat → V → V → Prop),
      (∀ b' c t y, b' < nodes.length + 1 → nestDp A nodes b' < nestDp A nodes b →
        c < (nestCl A nodes b').N → t ∈ˢ (nestCl A nodes b').Is c →
        y ∈ˢ app ((nestCl A nodes b').carrier (nestFr A nodes b') c) t → G b' c t y) →
      NestAdm A nodes G b (nestFr A nodes b) := by
  intro b
  refine Nat.strongRecOn b fun b ih => by
    intro hb G hG
    cases b with
    | zero => exact .root
    | succ idx =>
      have hlt : idx < nodes.length := by omega
      have hEntry : NodeEntryOk A nodes (idx + 1) nodes[idx] := by
        have h0 := hNodesOk idx hlt; rwa [Nat.add_comm] at h0
      simp only [nestFr, hlt, ↓reduceDIte]
      rcases hEntry.2.1 with ⟨hAnc0, _, _, hFr0, _⟩ | ⟨hP1, hP2, ndP, hndP, hdpLt, _, _, hFrP, _⟩
      · rw [hFr0]
        exact .base0 hlt hAnc0 (rb.D₀.carrier φ (consList pVals ρ)) (lfpTuple_mem _ _ _ _)
          fun m hm t ht y hy =>
            hG 0 m t y (Nat.zero_lt_succ _) (by simp [nestDp, hlt, nodes[idx].hDpPos])
              (by simpa [nestCl] using hm) (by simpa [nestCl] using ht) (by simpa [nestCl, SClause.carrier, LfpDatum.carrier] using hy)
      · cases hAncEq : nodes[idx].baseAnc with
        | zero => omega
        | succ pIdx =>
          have hpLt : pIdx < nodes.length := by omega
          have hndPEq : nodes[pIdx] = ndP :=
            Option.some.inj ((List.getElem?_eq_getElem hpLt).symm.trans (by simpa [hAncEq] using hndP))
          subst hndPEq
          have hdpP : nestDp A nodes (pIdx + 1) < nestDp A nodes (idx + 1) := by
            simp only [nestDp, hlt, hpLt, ↓reduceDIte]; exact hdpLt
          have hAdmP : NestAdm A nodes G (pIdx + 1) (nestFr A nodes (pIdx + 1)) :=
            ih (pIdx + 1) (hAncEq ▸ hEntry.1) (by omega) G fun b' c t y hb' hdp' =>
              hG b' c t y hb' (Nat.lt_trans hdp' hdpP)
          rw [hFrP, nodes[pIdx].cg.hPfExtFr]
          have hAdm0 := NestAdm.basePos (A := A) (nodes := nodes) (G := G) hlt hpLt hAncEq
            (nestFr A nodes (pIdx + 1)) hAdmP
            ((nestCl A nodes (pIdx + 1)).carrier (nestFr A nodes (pIdx + 1)))
            (lfpTuple_mem _ _ _ _)
            (fun cD hcD t ht y hy => hG (pIdx + 1) cD t y (by omega) hdpP hcD ht hy)
          simpa [nestFr, nestCl, SClause.carrier, LfpDatum.carrier, hpLt] using hAdm0

/-- Predecessor set for one field call `call` of node `b`, frame `pf`, field `i`, spine `fs`. -/
private noncomputable def nestCallPred {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A))
    (hNodesOk : NodeSliceOk A nodes 1 nodes)
    (b : Nat) (pf : PosFrame A) (fs : List V) (i : Nat) : FieldCall → V
  | .none => empty
  | .hole hIdx _ xBs iAs =>
    let p := nestHoleTarget A nodes hNodesOk b hIdx
    let u' := nestCompU A nodes p.1 p.2
    teleImage (consList (fs.take i) pf.frExt) (xBs.map (·.2.2)) fun xs =>
      nenc p.1 p.2 (tupW u' (iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt)))))
        (appList (fs.getD i pt) xs)
  | .cont childId cC _ xBs _ iAs =>
    if hch : 1 ≤ childId ∧ childId ≤ nodes.length then
      let ndCh := nodes[childId - 1]'(by omega)
      let c' := ndCh.cg.idxInD cC
      let u' := nestCompU A nodes childId c'
      teleImage (consList (fs.take i) pf.frExt) (xBs.map (·.2.2)) fun xs =>
        nenc childId c' (tupW u' (iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt)))))
          (appList (fs.getD i pt) xs)
    else empty

/-- `NestKit.calls` worker for ONE field `i` of EITHER a root constructor (`b = 0`) OR a
container constructor (`b = idx + 1`). -/
private theorem nestKit_call_field {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit) (nodes : List (ContNode A))
    (hNodesOk : NodeSliceOk A nodes 1 nodes)
    {b : Nat} (hb : b < nodes.length + 1)
    {G : Nat → Nat → V → V → Prop} {σ_adm Y : Nat → V}
    (hAdm : NestAdm A nodes G b σ_adm)
    (hY : InTupleSpace (nestCl A nodes b).w (nestCl A nodes b).N (nestCl A nodes b).Is Y)
    {pf : PosFrame A} {τ : Nat → V} {fs : List V} {i : Nat} {nfa : AnnotTerm}
    {nf : Expr md} {calleeCls : Nat → Prop} {tl : Nat} {call : FieldCall}
    (hPf : (b = 0 ∧ pf = rootPosFrame A ∧ τ = rb.D₀.frame φ (consList pVals ρ) Y) ∨
      (∃ (idx : Nat) (hlt : idx < nodes.length), b = idx + 1 ∧ pf = nodes[idx].cg.pfExt ∧
        τ = contExtFrame nodes[idx].cg.D (Level.substFn φ nodes[idx].cg.lpsC nodes[idx].cg.us)
          nodes[idx].cg.pAsBase nodes[idx].cg.grpNames.length nodes[idx].cg.idxInD σ_adm Y))
    (hRτ : pf.R τ pf.frExt)
    (hFiMem : fs.getD i pt ∈ˢ interp V (consList (fs.take i) τ) nfa)
    (hNfaWd : WellDenotedV V (consList (fs.take i) τ) nfa)
    (hTakeLen : (fs.take i).length = i)
    (hSyn : FieldCallSynOk A pf i nfa nf calleeCls tl call)
    (hEdge : FieldCallEdgeOk A nodes b (nestDp A nodes b) pf i nfa calleeCls tl call)
    {v : V} (hv : v ∈ˢ nestCallPred A nodes hNodesOk b pf fs i call) :
    ∃ b' c' t' y, b' < nodes.length + 1 ∧ c' < (nestCl A nodes b').N ∧
      t' ∈ˢ (nestCl A nodes b').Is c' ∧ v = nenc b' c' t' y ∧
      ((b' = b ∧ y ∈ˢ app (Y c') t') ∨ G b' c' t' y ∨
        (nestDp A nodes b < nestDp A nodes b' ∧
          ∃ ρ', NestAdm A nodes (addOwn G b (nestCl A nodes b).N (nestCl A nodes b).Is Y) b' ρ' ∧
            y ∈ˢ app ((nestCl A nodes b').carrier ρ' c') t')) := by
  have hAgPre : ∀ (pre : List V) (q : Nat), pre.length = i + q →
      ∀ j, ¬ pf.ctx.isHolePos (pf.ctx.hi + i + q) j →
        consList pre τ j = consList pre pf.frExt j := by
    intro pre q hpreLen j hj
    by_cases h1 : j < pre.length
    · exact consList_get_lt pre τ pf.frExt j h1
    · rw [consList_get_ge pre τ j (by omega), consList_get_ge pre pf.frExt j (by omega)]
      refine pf.hRAg τ pf.frExt hRτ (j - pre.length) fun hhole => hj ?_
      unfold PosCtx.isHolePos at hhole ⊢
      have := pf.hCtxNP; dsimp only [PosCtx.hi] at *; omega
  cases call with
  | none => exact absurd hv (not_mem_empty _)
  | hole hIdx tl' xBs iAs =>
    obtain ⟨rfl, hhLt, hxLen, hiLen, hnfaEq, _, hxNb, hiNb, _⟩ := hSyn
    obtain ⟨xs, hXsFr, rfl⟩ := mem_teleImage.mp hv
    have hXsLen : xs.length = tl' := by rw [hXsFr.length_eq, List.length_map, hxLen]
    have hXsTau : SpineFit (consList (fs.take i) τ) (xBs.map (·.2.2)) xs := by
      refine (spineFit_congr_all rfl (fun q pre hq hpre => ?_) xs).mpr hXsFr
      have hqLt : q < xBs.length := by simpa using hq
      have hget : xBs[q]? = some xBs[q] := List.getElem?_eq_getElem hqLt
      have hNb := hxNb q xBs[q] hget
      have hEqG : (xBs.map (·.2.2)).getD q default = xBs[q].2.2 := by
        simp [List.getD_eq_getElem?_getD, hqLt]
      rw [hEqG, ← consList_append, ← consList_append]
      exact interp_congr_noBVar _ hNb (hAgPre (fs.take i ++ pre) q (by simp [hTakeLen, hpre]))
    have hIsEq : iAs.map (interp V (consList xs (consList (fs.take i) τ))) =
        iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt))) := by
      refine List.map_congr_left fun a ha => ?_
      rw [← consList_append, ← consList_append]
      exact interp_congr_noBVar a (hiNb a ha) (hAgPre (fs.take i ++ xs) tl' (by simp [hTakeLen, hXsLen]))
    rw [hnfaEq] at hFiMem hNfaWd
    have hAppMem := appList_mem_of_mem_mkPisAV hFiMem hNfaWd.2 hXsTau
    have hLeafWd := (wellDenotedV_mkPisAV_elim hNfaWd).2.1 xs hXsTau
    let τ_leaf := consList xs (consList (fs.take i) τ)
    let is' := iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt)))
    have hBvPos : τ_leaf (pf.ctx.hi + i + tl' - 1 - (spec.nP + hIdx)) =
        τ (pf.ctx.hi - 1 - (spec.nP + hIdx)) := by
      have hhi : spec.nP + hIdx < pf.ctx.hi := by
        have := pf.hCtxNP; dsimp only [PosCtx.hi] at *; omega
      rw [show τ_leaf = consList (fs.take i ++ xs) τ by simp [τ_leaf, consList_append],
        consList_get_ge _ τ _ (by simp [hTakeLen, hXsLen]; omega)]
      simp only [List.length_append, hTakeLen, hXsLen]; congr 1; omega
    have hAppMem' : appList (fs.getD i pt) xs ∈ˢ appList (τ (pf.ctx.hi - 1 - (spec.nP + hIdx))) is' := by
      dsimp only [τ_leaf] at hBvPos
      simpa only [interp_mkAppN_foldl, interp_bvar, hBvPos, hIsEq, is', appList] using hAppMem
    -- Also construct `WellDenotedV` with `.bvar 0` shifted via `cons (τ (...)) τ_leaf`
    let τ_leaf0 := cons (τ (pf.ctx.hi - 1 - (spec.nP + hIdx))) τ_leaf
    have hLeafWd0 : WellDenotedV V τ_leaf0 (AnnotTerm.mkAppN (.bvar 0) (iAs.map (·.liftN 1 0))) := by
      have hlift : ∀ {k : Nat},
          WellDenotedV V τ_leaf (AnnotTerm.mkAppN (.bvar k) iAs) →
          τ_leaf k = τ (pf.ctx.hi - 1 - (spec.nP + hIdx)) →
          WellDenotedV V τ_leaf0 (AnnotTerm.mkAppN (.bvar 0) (iAs.map (·.liftN 1 0))) := by
        intro k hW hkeq
        have go : ∀ {as : List AnnotTerm} {f₁ f₂ : AnnotTerm},
            WellDenotedV V τ_leaf (AnnotTerm.mkAppN f₁ as) →
            WellDenotedV V τ_leaf0 f₂ →
            interp V τ_leaf f₁ = interp V τ_leaf0 f₂ →
            WellDenotedV V τ_leaf0 (AnnotTerm.mkAppN f₂ (as.map (·.liftN 1 0))) := by
          intro as
          induction as with
          | nil => intro _ _ _ hW2 _; exact hW2
          | cons a as ih =>
            intro f₁ f₂ hW1 hW2 hfeq
            have haWd : WellDenotedV V τ_leaf a := (wellDenotedV_mkAppN_inv hW1).2 a (.head _)
            have haWd0 : WellDenotedV V τ_leaf0 (a.liftN 1 0) :=
              ⟨by rw [WellDenoted_liftN]; exact haWd.1, by rw [AnnotValid_liftN]; exact haWd.2⟩
            have hfa1 : WellDenotedV V τ_leaf (.app f₁ a) :=
              (wellDenotedV_mkAppN_inv (f := .app f₁ a) (as := as) hW1).1
            have hfa2 : WellDenotedV V τ_leaf0 (.app f₂ (a.liftN 1 0)) := by
              refine ⟨?_, ?_⟩
              · have h1 := hfa1.1; simp only [WellDenoted] at h1 ⊢
                rw [interp_liftN]
                exact ⟨hW2.1, haWd0.1, by rw [← hfeq]; exact h1.2.2⟩
              · have h2 := hfa1.2; simp only [AnnotValid] at h2 ⊢
                exact ⟨hW2.2, haWd0.2⟩
            exact ih hW1 hfa2 (by simp only [interp_app, interp_liftN, hfeq]; rfl)
        exact go hW ⟨trivial, trivial⟩ (by simp [τ_leaf0, interp_bvar, hkeq])
      exact hlift hLeafWd hBvPos
    have hisEq0 : is' = (iAs.map (·.liftN 1 0)).map (interp V τ_leaf0) := by
      dsimp only [is']
      rw [← hIsEq, List.map_map]
      exact List.map_congr_left fun a _ => by simp [Function.comp_apply, interp_liftN, τ_leaf0]; rfl
    rcases hPf with ⟨rfl, rfl, rfl⟩ | ⟨idx, hlt, rfl, rfl, rfl⟩
    · -- Root node (`b = 0`): every hole `hIdx < k` is `b`'s own hole -> Branch 1!
      have hrk : hIdx < spec.members.length := by
        simpa [rootPosFrame, UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k,
          UniformBlockSpec.memberNames] using hhLt
      have hrK : hIdx < rb.D₀.k := rb.hK.symm ▸ hrk
      have hrN : hIdx < rb.D₀.N := rb.hN.symm ▸ hrK
      have hpos : (rootPosFrame A).ctx.hi - 1 - (spec.nP + hIdx) = rb.D₀.k - 1 - hIdx := by
        simp only [rootPosFrame, UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
          UniformBlockSpec.memberNames, List.length_map, List.length_nil, Nat.add_zero]
        have := rb.hK; omega
      rw [hpos] at hAppMem'
      unfold LfpDatum.frame at hAppMem'
      rw [consList_range_map_get _ (consList pVals ρ) rb.D₀.k hIdx hrK] at hAppMem'
      obtain ⟨mem, synTy, abSyn, hmem, hsyn, _, _, habLen, habPos, hden, _, _, _, hDrop⟩ := rb.synOk hIdx hrk
      have hDropPos : ∀ d ∈ abSyn.drop spec.nP, d.2.1 ≠ 0 := fun d hd => habPos d (List.mem_of_mem_drop hd)
      have hiLen' : (iAs.map (·.liftN 1 0)).length = (abSyn.drop spec.nP).length := by
        have hltK : hIdx < spec.posCtx.k := by
          simpa [UniformBlockSpec.posCtx, PosCtx.k, UniformBlockSpec.memberNames] using hrk
        have har : (rootPosFrame A).ctx.holeAr hIdx = mem.nIdx := by
          change (if hIdx < spec.posCtx.k then spec.posCtx.nIdxs.getD hIdx 0 else _) = mem.nIdx
          simp only [hltK, ↓reduceIte]
          simp only [UniformBlockSpec.posCtx, UniformBlockSpec.memberNIdxs,
            List.getD_eq_getElem?_getD, List.getElem?_map, hmem, Option.map_some, Option.getD_some]
        rw [List.length_map, hiLen, har, List.length_drop, habLen]; omega
      have hMemDrop : interp V τ_leaf0 (.bvar 0) ∈ˢ
          interp V (consList pVals ρ) (mkPisAV (abSyn.drop spec.nP) (.sort (spec.resSort.eval φ))) := by
        rw [interp_bvar]; change rb.D₀.frame φ (consList pVals ρ) Y ((rootPosFrame A).ctx.hi - 1 - (spec.nP + hIdx)) ∈ˢ _
        rw [hpos]; unfold LfpDatum.frame
        rw [consList_range_map_get _ (consList pVals ρ) rb.D₀.k hIdx hrK]
        exact root_holeVal_mem_synDrop hpFit hrk (by simpa [nestCl] using hY) hsyn hden
      have hFitDrop := spineFit_of_wellDenoted_mkAppN_pi_gen
        (σ := consList pVals ρ) (ab := abSyn.drop spec.nP) (ret := .sort (spec.resSort.eval φ))
        hiLen' hDropPos hLeafWd0.1 hMemDrop
      rw [← hisEq0] at hFitDrop
      have hFitIds : SpineFit (consList pVals ρ) (rb.D₀.ids hIdx φ) is' :=
        ((hDrop ρ pVals ((rb.hParamFit ρ pVals).mp hpFit)).1 is').mp hFitDrop
      have hApp : appList (rb.D₀.holeVal φ (consList pVals ρ) Y hIdx) is' =
          app (Y hIdx) (tupW (rb.D₀.u hIdx φ) is') := appList_holeFam hFitIds
      rw [hApp] at hAppMem'
      exact ⟨0, hIdx, tupW (rb.D₀.u hIdx φ) is', appList (fs.getD i pt) xs,
        Nat.zero_lt_succ _, by simpa [nestCl] using hrN,
        by simpa only [nestCl, LfpDatum.idx] using tupW_mem hFitIds,
        by simp [nestHoleTarget, nestCompU, is'], Or.inl ⟨rfl, hAppMem'⟩⟩
    · -- Container node (`b = idx + 1`): either own hole (Branch 1) or ancestor hole (Branch 2)!
      let nd := nodes[idx]
      let ψC := Level.substFn φ nd.cg.lpsC nd.cg.us
      let nG := nd.cg.grpNames.length
      have hhTot : hIdx < nd.pfBase.ctx.totalHoles + nG := by
        rwa [nd.cg.hPfExtCtx, PosCtx.totalHoles_pushCont, nd.cg.hCIdxsLen] at hhLt
      have hRp := hAdm.pfBaseR hNodesOk idx hlt rfl
      by_cases hOwn : nd.pfBase.ctx.totalHoles ≤ hIdx
      · -- Own hole -> Branch 1!
        let cL := hIdx - nd.pfBase.ctx.totalHoles
        have hcL : cL < nG := by omega
        obtain ⟨hcD, _⟩ := nd.cg.hIdxInD cL hcL
        have hcN : nd.cg.idxInD cL < nd.cg.D.N := nd.cg.hDwid.symm ▸ hcD
        have hpos : nd.cg.pfExt.ctx.hi - 1 - (spec.nP + hIdx) = nG - 1 - cL := by
          rw [nd.cg.hPfExtCtx, PosCtx.hi_pushCont, nd.cg.hCIdxsLen]
          have := nd.pfBase.hCtxNP; dsimp only [PosCtx.hi] at *; omega
        have hτVal : contExtFrame nd.cg.D ψC nd.cg.pAsBase nG nd.cg.idxInD σ_adm Y
            (nd.cg.pfExt.ctx.hi - 1 - (spec.nP + hIdx)) =
            nd.cg.D.holeVal ψC (consList (nd.cg.pAsBase.map (interp V σ_adm)) σ_adm) Y (nd.cg.idxInD cL) := by
          rw [hpos]; unfold contExtFrame; exact consList_range_map_get _ σ_adm nG cL hcL
        rw [hτVal] at hAppMem'
        have hIdxEq : ∀ c', c' < nd.cg.D.N →
            nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ_adm)) σ_adm) c' =
            (nestCl A nodes (idx + 1)).Is c' := fun c' hc' => by
          simp only [nestCl, hlt, ↓reduceDIte]
          exact idxSet_eq_of_teleOfFields_eq (nd.cg.hTeleEq σ_adm _ hRp c' hc')
        have hYAt : InTupleSpace (nd.cg.D.w ψC) nd.cg.D.N
            (nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ_adm)) σ_adm)) Y := by
          intro c' hc'; rw [hIdxEq c' hc']
          simpa [nestCl, hlt] using hY c' (by simpa [nestCl, hlt] using hc')
        have hiLen' : (iAs.map (·.liftN 1 0)).length =
            ((nd.cg.D.ids (nd.cg.idxInD cL) ψC).map fun A => (0, 1, A)).length := by
          rw [List.length_map, List.length_map, hiLen, nd.cg.hPfExtCtx,
            show hIdx = nd.pfBase.ctx.totalHoles + cL by omega,
            PosCtx.holeAr_pushCont_add, nd.cg.hCIdxsEq cL hcL]
        have hMem1 : interp V τ_leaf0 (.bvar 0) ∈ˢ
            interp V (consList (nd.cg.pAsBase.map (interp V σ_adm)) σ_adm)
              (mkPisAV ((nd.cg.D.ids (nd.cg.idxInD cL) ψC).map fun A => (0, 1, A)) (.sort (nd.cg.D.w ψC))) := by
          rw [interp_bvar]
          show contExtFrame nd.cg.D ψC nd.cg.pAsBase nG nd.cg.idxInD σ_adm Y
            (nd.cg.pfExt.ctx.hi - 1 - (spec.nP + hIdx)) ∈ˢ _
          rw [hτVal]
          exact holeVal_mem_mkPisAV nd.cg.D ψC _ Y hcN hYAt
        have hFitIds : SpineFit (consList (nd.cg.pAsBase.map (interp V σ_adm)) σ_adm)
            (nd.cg.D.ids (nd.cg.idxInD cL) ψC) is' := by
          have h0 := spineFit_of_wellDenoted_mkAppN_pi_gen hiLen'
            (fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact Nat.one_ne_zero) hLeafWd0.1 hMem1
          simpa [List.map_map, Function.comp_def, ← hisEq0] using h0
        have hApp : appList (nd.cg.D.holeVal ψC (consList (nd.cg.pAsBase.map (interp V σ_adm)) σ_adm)
            Y (nd.cg.idxInD cL)) is' =
            app (Y (nd.cg.idxInD cL)) (tupW (nd.cg.D.u (nd.cg.idxInD cL) ψC) is') :=
          appList_holeFam hFitIds
        rw [hApp] at hAppMem'
        have htMem : tupW (nd.cg.D.u (nd.cg.idxInD cL) ψC) is' ∈ˢ
            (nestCl A nodes (idx + 1)).Is (nd.cg.idxInD cL) := by
          rw [← hIdxEq _ hcN]; exact tupW_mem hFitIds
        have hTargetEq : nestHoleTarget A nodes hNodesOk (idx + 1) hIdx = (idx + 1, nd.cg.idxInD cL) := by
          unfold nestHoleTarget; simp only [hlt, ↓reduceDIte, nd, hOwn, ↓reduceIte, cL]
        refine ⟨idx + 1, nd.cg.idxInD cL, tupW (nd.cg.D.u (nd.cg.idxInD cL) ψC) is',
          appList (fs.getD i pt) xs, by omega, by simpa [nestCl, hlt] using hcN, htMem, ?_,
          Or.inl ⟨rfl, hAppMem'⟩⟩
        simp only [hTargetEq, nestCompU, hlt, ↓reduceDIte, is', nd, ψC]
      · -- Ancestor hole -> Branch 2 via `NestAdm.holeLookup`!
        have hhBase : hIdx < nd.pfBase.ctx.totalHoles := by omega
        have hpos : nd.cg.pfExt.ctx.hi - 1 - (spec.nP + hIdx) =
            (nd.pfBase.ctx.hi - 1 - (spec.nP + hIdx)) + nG := by
          rw [nd.cg.hPfExtCtx, PosCtx.hi_pushCont, nd.cg.hCIdxsLen]
          have := nd.pfBase.hCtxNP; dsimp only [PosCtx.hi] at *; omega
        have hτVal : contExtFrame nd.cg.D ψC nd.cg.pAsBase nG nd.cg.idxInD σ_adm Y
            (nd.cg.pfExt.ctx.hi - 1 - (spec.nP + hIdx)) =
            σ_adm (nd.pfBase.ctx.hi - 1 - (spec.nP + hIdx)) := by
          rw [hpos]; unfold contExtFrame
          rw [consList_get_ge _ σ_adm _ (by simp)]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        rw [hτVal] at hAppMem'
        have hiLenB : (iAs.map (·.liftN 1 0)).length = nd.pfBase.ctx.holeAr hIdx := by
          rw [List.length_map, hiLen, nd.cg.hPfExtCtx,
            PosCtx.holeAr_pushCont_lt nd.pfBase.ctx nd.cg.cIdxs hhBase]
        have hLk := hAdm.holeLookup hNodesOk idx hlt rfl hIdx hhBase
        obtain ⟨htMem, hGMem⟩ := hLk.2.2 is' (appList (fs.getD i pt) xs)
          (iAs.map (·.liftN 1 0)) τ_leaf0 hiLenB hisEq0 hLeafWd0 hτVal hAppMem'
        have hTargetEq : nestHoleTarget A nodes hNodesOk (idx + 1) hIdx =
            nestHoleTarget A nodes hNodesOk nd.baseAnc hIdx := by
          rw [nestHoleTarget]; simp only [hlt, ↓reduceDIte, nd, hOwn, ↓reduceIte]
        let p := nestHoleTarget A nodes hNodesOk nd.baseAnc hIdx
        refine ⟨p.1, p.2, tupW (nestCompU A nodes p.1 p.2) is', appList (fs.getD i pt) xs,
          hLk.1, hLk.2.1, htMem, ?_, Or.inr (Or.inl hGMem)⟩
        simp only [hTargetEq, is', p]
  | cont childId cC tl' xBs pAs iAs =>
    obtain ⟨rfl, hxLen, hxNb, hiNb, _⟩ := hSyn
    obtain ⟨_, hch1, hch2, ndCh, hndChGet, hdpCh, hbaseCh, hcCLt, hiAsLen, hnfaEq, _⟩ := hEdge
    have hchLt : childId - 1 < nodes.length := by omega
    have hndChEq : nodes[childId - 1] = ndCh :=
      Option.some.inj ((List.getElem?_eq_getElem hchLt).symm.trans hndChGet)
    subst hndChEq
    have hv' : v ∈ˢ teleImage (consList (fs.take i) pf.frExt) (xBs.map (·.2.2)) fun xs =>
        nenc childId (nodes[childId - 1].cg.idxInD cC)
          (tupW (nestCompU A nodes childId (nodes[childId - 1].cg.idxInD cC))
            (iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt)))))
          (appList (fs.getD i pt) xs) := by
      simpa only [nestCallPred, hch1, hch2, and_self, ↓reduceDIte] using hv
    obtain ⟨xs, hXsFr, rfl⟩ := mem_teleImage.mp hv'
    have hXsLen : xs.length = tl' := by rw [hXsFr.length_eq, List.length_map, hxLen]
    have hXsTau : SpineFit (consList (fs.take i) τ) (xBs.map (·.2.2)) xs := by
      refine (spineFit_congr_all rfl (fun q pre hq hpre => ?_) xs).mpr hXsFr
      have hqLt : q < xBs.length := by simpa using hq
      have hget : xBs[q]? = some xBs[q] := List.getElem?_eq_getElem hqLt
      have hNb := hxNb q xBs[q] hget
      have hEqG : (xBs.map (·.2.2)).getD q default = xBs[q].2.2 := by
        simp [List.getD_eq_getElem?_getD, hqLt]
      rw [hEqG, ← consList_append, ← consList_append]
      exact interp_congr_noBVar _ hNb (hAgPre (fs.take i ++ pre) q (by simp [hTakeLen, hpre]))
    have hIsEq : iAs.map (interp V (consList xs (consList (fs.take i) τ))) =
        iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt))) := by
      refine List.map_congr_left fun a ha => ?_
      rw [← consList_append, ← consList_append]
      exact interp_congr_noBVar a (hiNb a ha) (hAgPre (fs.take i ++ xs) tl' (by simp [hTakeLen, hXsLen]))
    rw [hnfaEq] at hFiMem hNfaWd
    have hAppMem := appList_mem_of_mem_mkPisAV hFiMem hNfaWd.2 hXsTau
    have hLeafWd := (wellDenotedV_mkPisAV_elim hNfaWd).2.1 xs hXsTau
    let τ_leaf := consList xs (consList (fs.take i) τ)
    let is' := iAs.map (interp V (consList xs (consList (fs.take i) pf.frExt)))
    let ndCh := nodes[childId - 1]
    let ψCh := Level.substFn φ ndCh.cg.lpsC ndCh.cg.us
    let cD := ndCh.cg.idxInD cC
    obtain ⟨hcD, _⟩ := ndCh.cg.hIdxInD cC hcCLt
    have hcN : cD < ndCh.cg.D.N := ndCh.cg.hDwid.symm ▸ hcD
    have hchSucc : childId = (childId - 1) + 1 := by omega
    have huCh : nestCompU A nodes childId cD = ndCh.cg.D.u cD ψCh := by
      rw [hchSucc]; simp only [nestCompU, hchLt, ↓reduceDIte]; rfl
    have hShiftBase : ∀ kShift, pAs = ndCh.cg.pAsBase.map (·.liftN kShift 0) →
        let ρ' := shiftFrame kShift τ_leaf
        NestAdm A nodes (addOwn G b (nestCl A nodes b).N (nestCl A nodes b).Is Y) childId ρ' →
        ∃ b' c' t' y, b' < nodes.length + 1 ∧ c' < (nestCl A nodes b').N ∧
          t' ∈ˢ (nestCl A nodes b').Is c' ∧
          nenc childId cD (tupW (nestCompU A nodes childId cD) is') (appList (fs.getD i pt) xs) =
            nenc b' c' t' y ∧
          ((b' = b ∧ y ∈ˢ app (Y c') t') ∨ G b' c' t' y ∨
            (nestDp A nodes b < nestDp A nodes b' ∧
              ∃ ρ'', NestAdm A nodes (addOwn G b (nestCl A nodes b).N (nestCl A nodes b).Is Y) b' ρ'' ∧
                y ∈ˢ app ((nestCl A nodes b').carrier ρ'' c') t')) := by
      intro kShift hpLift ρ' hAdmCh
      obtain ⟨_, htAt, hLeafEq⟩ := cont_leaf_mem_carrier ndCh.cg hcCLt hpLift hiAsLen hLeafWd
      rw [hLeafEq, hIsEq] at hAppMem; rw [hIsEq] at htAt
      have hRCh : ndCh.pfBase.R ρ' ndCh.pfBase.frExt :=
        hAdmCh.pfBaseR hNodesOk (childId - 1) hchLt hchSucc
      have hIdxCh : ∀ c', c' < ndCh.cg.D.N →
          ndCh.cg.D.idx ψCh (consList (ndCh.cg.pAsBase.map (interp V ρ')) ρ') c' =
          (nestCl A nodes childId).Is c' := fun c' hc' => by
        rw [hchSucc]; simp only [nestCl, hchLt, ↓reduceDIte]
        exact idxSet_eq_of_teleOfFields_eq (ndCh.cg.hTeleEq ρ' _ hRCh c' hc')
      have hSatPCh : Sat V (ndCh.cg.D.params ψCh).reverse
          (consList (ndCh.cg.pAsBase.map (interp V ρ')) ρ') :=
        (ndCh.cg.hBaseSat ρ' (ndCh.pfBase.hRDom _ _ hRCh).1).2
      have hCarCh : (nestCl A nodes childId).carrier ρ' cD =
          ndCh.cg.D.carrier ψCh (consList (ndCh.cg.pAsBase.map (interp V ρ')) ρ') cD := by
        rw [hchSucc]; simp only [SClause.carrier, LfpDatum.carrier, nestCl, hchLt, ↓reduceDIte]
        exact (lfpTuple_congr_Is (fun c' hc' => by
          have h0 := hIdxCh c' hc'
          rw [hchSucc] at h0; simpa only [nestCl, hchLt, ↓reduceDIte] using h0)
          (ndCh.cg.hClause.closed hSatPCh) hcN).symm
      have htMemCh : tupW (ndCh.cg.D.u cD ψCh) is' ∈ˢ (nestCl A nodes childId).Is cD := by
        rw [← hIdxCh cD hcN]; exact htAt
      have hdpLtCh : nestDp A nodes b < nestDp A nodes childId := by
        rw [hchSucc]; simp only [nestDp, hchLt, ↓reduceDIte]; rw [hdpCh]; exact Nat.lt_succ_self _
      refine ⟨childId, cD, tupW (ndCh.cg.D.u cD ψCh) is', appList (fs.getD i pt) xs,
        by omega, by rw [hchSucc]; simpa only [nestCl, hchLt, ↓reduceDIte] using hcN,
        htMemCh, by rw [huCh],
        Or.inr (Or.inr ⟨hdpLtCh, ρ', hAdmCh, by rw [hCarCh]; exact hAppMem⟩)⟩
    have hShLeaf : shiftFrame (i + tl') τ_leaf = τ := by
      funext j; simp only [shiftFrame, τ_leaf, ← consList_append]
      rw [consList_get_ge _ τ _ (by simp [hTakeLen, hXsLen])]
      simp [hTakeLen, hXsLen, Nat.add_sub_cancel]
    rcases hbaseCh with ⟨hAnc, _, _, _, _, hpLift⟩ | ⟨hAnc0, _, _, _, _, hpLift⟩
    · -- Non-reset child: `ρ' = τ`!
      refine hShiftBase (i + tl') hpLift ?_
      rw [hShLeaf]
      rcases hPf with ⟨rfl, rfl, rfl⟩ | ⟨idx, hlt, rfl, rfl, rfl⟩
      · rw [hchSucc]
        exact NestAdm.base0 hchLt hAnc Y (by simpa [nestCl] using hY)
          fun m hm t ht y hy => Or.inr ⟨rfl, by simpa [nestCl] using hm, by simpa [nestCl] using ht, hy⟩
      · rw [hchSucc]
        exact NestAdm.basePos hchLt hlt hAnc σ_adm
          (hAdm.mono fun _ _ _ _ hg => Or.inl hg) Y hY
          fun c' hc' t ht y hy => Or.inr ⟨rfl, hc', ht, hy⟩
    · -- Reset child: `ρ' = shiftFrame (pf.ctx.hi - spec.posCtx.hi) τ`!
      refine hShiftBase (i + tl' + (pf.ctx.hi - spec.posCtx.hi)) hpLift ?_
      have hShReset : shiftFrame (i + tl' + (pf.ctx.hi - spec.posCtx.hi)) τ_leaf =
          shiftFrame (pf.ctx.hi - spec.posCtx.hi) τ := by
        funext j
        have h1 := congrFun hShLeaf (j + (pf.ctx.hi - spec.posCtx.hi))
        simpa only [shiftFrame, Nat.add_assoc, Nat.add_comm (i + tl')] using h1
      rw [hShReset]
      rcases hPf with ⟨rfl, rfl, rfl⟩ | ⟨idx, hlt, rfl, rfl, rfl⟩
      · have h0 : (rootPosFrame A).ctx.hi - spec.posCtx.hi = 0 := by simp [rootPosFrame]
        rw [h0]; change NestAdm A nodes _ childId (shiftFrame 0 _)
        have hsh0 : shiftFrame 0 (rb.D₀.frame φ (consList pVals ρ) Y) = rb.D₀.frame φ (consList pVals ρ) Y := by
          funext j; simp [shiftFrame]
        rw [hsh0, hchSucc]
        exact NestAdm.base0 hchLt hAnc0 Y (by simpa [nestCl] using hY)
          fun m hm t ht y hy => Or.inr ⟨rfl, by simpa [nestCl] using hm, by simpa [nestCl] using ht, hy⟩
      · obtain ⟨Y₀, hY₀, hG₀, hShP⟩ := hAdm.rootShift hNodesOk idx hlt rfl
        have hdiff : nodes[idx].cg.pfExt.ctx.hi - spec.posCtx.hi =
            (nodes[idx].pfBase.ctx.hi - spec.posCtx.hi) + nodes[idx].cg.grpNames.length := by
          rw [nodes[idx].cg.hPfExtCtx, PosCtx.hi_pushCont, nodes[idx].cg.hCIdxsLen]
          have := nodes[idx].pfBase.hHiGe; omega
        have hShExt : shiftFrame (nodes[idx].cg.pfExt.ctx.hi - spec.posCtx.hi)
            (contExtFrame nodes[idx].cg.D (Level.substFn φ nodes[idx].cg.lpsC nodes[idx].cg.us)
              nodes[idx].cg.pAsBase nodes[idx].cg.grpNames.length nodes[idx].cg.idxInD σ_adm Y) =
            rb.D₀.frame φ (consList pVals ρ) Y₀ := by
          rw [hdiff, ← hShP]; funext j; simp only [shiftFrame, contExtFrame]
          rw [show j + ((nodes[idx].pfBase.ctx.hi - spec.posCtx.hi) + nodes[idx].cg.grpNames.length) =
            (j + (nodes[idx].pfBase.ctx.hi - spec.posCtx.hi)) + nodes[idx].cg.grpNames.length by omega]
          rw [consList_get_ge _ σ_adm _ (by simp)]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        rw [hShExt, hchSucc]
        exact NestAdm.base0 hchLt hAnc0 Y₀ hY₀
          fun m hm t ht y hy => Or.inl (hG₀ m hm t ht y hy)

/-- Assemble `NestKit V (Nat → V)` from the extracted `nodes` and `rootCtors`. -/
private noncomputable def buildNestKit {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    {u : EnvModelU V μ env} {h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w}
    {φ : LevelParam → Nat} {rb : RootBlockData u h φ} {pr : PrefixAndRecTyData u h φ rb}
    {ρ : Nat → V} {pVals : List V} {hpFit : SpineFit ρ rb.paramAs pVals}
    (A : NestAmb u h φ rb pr ρ pVals hpFit)
    (nodes : List (ContNode A))
    (rootCtors : (c : Nat) → c < spec.members.length → (j : Nat) → j < rb.D₀.nctors c →
      RootCtorNode A c j)
    (hNodesOk : NodeSliceOk A nodes 1 nodes)
    (hRootEdges : ∀ c (hc : c < spec.members.length) j (hj : j < rb.D₀.nctors c) i,
      i < (rootCtors c hc j hj).nFj →
        FieldCallEdgeOk A nodes 0 0 (rootPosFrame A) i ((rootCtors c hc j hj).nfAs.getD i default)
          ((rootCtors c hc j hj).fieldCalls.getD i (fun _ => False, 0)).1
          ((rootCtors c hc j hj).fieldCalls.getD i (fun _ => False, 0)).2
          ((rootCtors c hc j hj).calls.getD i .none)) :
    NestKit V (Nat → V) where
  nC := nodes.length + 1
  cl := nestCl A nodes
  fr := nestFr A nodes
  dp := nestDp A nodes
  D := (nodes.map (·.dp)).foldr max 0 + 1
  hD := fun b hb => by
    cases b with
    | zero => exact Nat.zero_lt_succ _
    | succ idx =>
      have hlt : idx < nodes.length := by omega
      simp only [nestDp, hlt, ↓reduceDIte]
      have hle : ∀ (xs : List Nat), ∀ x ∈ xs, x ≤ xs.foldr max 0 := by
        intro xs; induction xs with
        | nil => intro _ hx; exact nomatch hx
        | cons a xs ih =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih x hx') (Nat.le_max_right _ _)
      have h1 := hle (nodes.map (·.dp)) nodes[idx].dp (List.mem_map_of_mem (List.getElem_mem hlt))
      omega
  Adm := fun b G σ => NestAdm A nodes G b σ
  pred := fun d =>
    match d.cls with
    | 0 =>
      if hc : d.c < spec.members.length then
        if hj : d.j < rb.D₀.nctors d.c then
          let rc := rootCtors d.c hc d.j hj
          unionList ((List.range rc.nFj).map fun i =>
            nestCallPred A nodes hNodesOk 0 (rootPosFrame A) d.fs i (rc.calls.getD i .none))
        else empty
      else empty
    | idx + 1 =>
      if hlt : idx < nodes.length then
        let nd := nodes[idx]
        if hcD : d.c < nd.cg.D.k then
          if hj : d.j < nd.cg.D.nctors d.c then
            let cL := nd.cg.idxInGrp d.c
            let hcL : cL < nd.cg.grpNames.length := (nd.cg.hIdxInGrp d.c hcD).1
            let cn := nd.ctorOf cL hcL d.j (by rwa [nd.cg.hIdxInvR d.c hcD])
            unionList ((List.range cn.nFj).map fun i =>
              nestCallPred A nodes hNodesOk (idx + 1) nd.cg.pfExt d.fs i (cn.calls.getD i .none))
          else empty
        else empty
      else empty
  ok := fun b hb G σ hAdm => by
    cases b with
    | zero =>
      have hSatP₀ : Sat V (rb.D₀.params φ).reverse (consList pVals ρ) :=
        sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
      exact ⟨rb.hClause₀.mono hSatP₀, rb.hClause₀.closed hSatP₀, rb.hClause₀.fibre φ _ hSatP₀⟩
    | succ idx =>
      have hlt : idx < nodes.length := by omega
      let nd := nodes[idx]
      let ψC := Level.substFn φ nd.cg.lpsC nd.cg.us
      have hR := hAdm.pfBaseR hNodesOk idx hlt rfl
      have hSatP : Sat V (nd.cg.D.params ψC).reverse (consList (nd.cg.pAsBase.map (interp V σ)) σ) :=
        (nd.cg.hBaseSat σ (nd.pfBase.hRDom _ _ hR).1).2
      have hIdxEq : ∀ cD, cD < nd.cg.D.N →
          nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ) cD =
          (nestCl A nodes (idx + 1)).Is cD := fun cD hcD => by
        simp only [nestCl, hlt, ↓reduceDIte]
        exact idxSet_eq_of_teleOfFields_eq (nd.cg.hTeleEq σ _ hR cD hcD)
      have hSpIff : ∀ X, InTupleSpace (nestCl A nodes (idx + 1)).w (nestCl A nodes (idx + 1)).N
          (nestCl A nodes (idx + 1)).Is X ↔
          InTupleSpace (nd.cg.D.w ψC) nd.cg.D.N
            (nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ)) X := fun X =>
        ⟨fun hX c' hc' => hIdxEq c' hc' ▸ (by simpa [nestCl, hlt] using hX c' (by simpa [nestCl, hlt] using hc')),
         fun hX c' hc' => by
           have hc'' : c' < nd.cg.D.N := by simpa [nestCl, hlt] using hc'
           have hEq := hIdxEq c' hc''
           rw [← hEq]; simpa only [nestCl, hlt, ↓reduceDIte, nd, ψC] using hX c' hc''⟩
      have hLeIff : ∀ X Y, TupleLe (nestCl A nodes (idx + 1)).N (nestCl A nodes (idx + 1)).Is X Y ↔
          TupleLe nd.cg.D.N (nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ)) X Y := fun X Y =>
        ⟨fun hL c' hc' => hIdxEq c' hc' ▸ (by simpa [nestCl, hlt] using hL c' (by simpa [nestCl, hlt] using hc')),
         fun hL c' hc' => by
           have hc'' : c' < nd.cg.D.N := by simpa [nestCl, hlt] using hc'
           have hEq := hIdxEq c' hc''
           rw [← hEq]; exact hL c' hc''⟩
      refine ⟨fun X Y hX hY hLe => ?_, ?_, ?_⟩
      · have hM := nd.cg.hClause.mono hSatP X Y ((hSpIff X).mp hX) ((hSpIff Y).mp hY) ((hLeIff X Y).mp hLe)
        exact (hLeIff _ _).mpr (by simpa only [nestCl, hlt, ↓reduceDIte, nd, ψC] using hM)
      · obtain ⟨L, hL1, hL2⟩ := nd.cg.hClause.closed hSatP
        exact ⟨L, (hSpIff L).mpr hL1,
          (hLeIff _ _).mpr (by simpa only [nestCl, hlt, ↓reduceDIte, nd, ψC] using hL2)⟩
      · intro X hX c' hc' t ht x
        have hc'' : c' < nd.cg.D.N := by simpa [nestCl, hlt] using hc'
        have ht'' : t ∈ˢ nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ) c' := by
          rw [hIdxEq c' hc'']; exact ht
        simpa only [nestCl, hlt, ↓reduceDIte, nd, ψC] using
          nd.cg.hClause.fibre ψC _ hSatP X ((hSpIff X).mp hX) c' hc'' t ht'' x
  trans := fun b hb G hGTrue σ hAdm Y hY hSle t cD j fs hcN hFits => by
    cases b with
    | zero =>
      have hSatP₀ : Sat V (rb.D₀.params φ).reverse (consList pVals ρ) :=
        sat_reverse_of_spineFit ((rb.hParamFit ρ pVals).mp hpFit)
      exact rb.hClause₀.fitsMono φ _ hSatP₀ Y (rb.D₀.carrier φ (consList pVals ρ)) hY
        (lfpTuple_mem _ _ _ _) hSle cD hcN t j fs hFits
    | succ idx =>
      have hlt : idx < nodes.length := by omega
      let nd := nodes[idx]
      let ψC := Level.substFn φ nd.cg.lpsC nd.cg.us
      have hcN' : cD < nd.cg.D.N := by simpa [nestCl, hlt] using hcN
      have hcD : cD < nd.cg.D.k := nd.cg.hDwid ▸ hcN'
      have hR := hAdm.pfBaseR hNodesOk idx hlt rfl
      have hLeBase := hAdm.holdsLe hNodesOk hGTrue idx hlt rfl
      have hIdxEq : ∀ c', c' < nd.cg.D.N →
          nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ) c' =
          (nestCl A nodes (idx + 1)).Is c' := fun c' hc' => by
        simp only [nestCl, hlt, ↓reduceDIte]
        exact idxSet_eq_of_teleOfFields_eq (nd.cg.hTeleEq σ _ hR c' hc')
      have hYAt : InTupleSpace (nd.cg.D.w ψC) nd.cg.D.N
          (nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ)) Y := by
        intro c' hc'; rw [hIdxEq c' hc']
        simpa [nestCl, hlt] using hY c' (by simpa [nestCl, hlt] using hc')
      have hLeY : TupleLe nd.cg.D.N
          (nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ)) Y
          (nd.cg.D.carrier ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt)) := by
        intro c' hc' t' ht' y hy
        have ht'' : t' ∈ˢ (nestCl A nodes (idx + 1)).Is c' := hIdxEq c' hc' ▸ ht'
        have h0 := hSle c' (by simpa [nestCl, hlt] using hc') t' ht'' y hy
        simpa [nestCl, nestFr, SClause.carrier, LfpDatum.carrier, hlt] using h0
      have hFits' : nd.cg.D.HFits ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ) Y t cD j fs := by
        simpa [nestCl, hlt] using hFits
      obtain ⟨hj, hSp1, hRes1⟩ := hFits'
      let cL := nd.cg.idxInGrp cD
      have hcL : cL < nd.cg.grpNames.length := (nd.cg.hIdxInGrp cD hcD).1
      have hInv : nd.cg.idxInD cL = cD := nd.cg.hIdxInvR cD hcD
      let cn := nd.ctorOf cL hcL j (hInv.symm ▸ hj)
      let τ₁ := contExtFrame nd.cg.D ψC nd.cg.pAsBase nd.cg.grpNames.length nd.cg.idxInD σ Y
      let τ₂ := nd.cg.pfExt.frExt
      have hRExt : nd.cg.pfExt.R τ₁ τ₂ := by
        dsimp only [τ₂]; rw [nd.cg.hPfExtR, nd.cg.hPfExtFr]
        exact ⟨σ, nd.pfBase.frExt, Y, _, hR, hYAt, lfpTuple_mem _ _ _ _, rfl, rfl⟩
      have hLeExt : HoldsLe (nd.cg.pfExt.ctx.holeQ nd.cg.pfExt.ctx.hi) τ₁ τ₂ := by
        dsimp only [τ₂]; rw [nd.cg.hPfExtFr]; exact holdsLe_contExtFrame nd.cg hR hLeBase hYAt hLeY
      have hSpNf1 : SpineFit τ₁ cn.nfAs fs := (cn.hSpineEquiv σ hR Y hYAt fs).mp (hInv.symm ▸ hSp1)
      have hSpNf2 : SpineFit τ₂ cn.nfAs fs := cn.hFitsMono τ₁ τ₂ hRExt hLeExt fs hSpNf1
      have hSp2 : SpineFit (nd.cg.D.frame ψC
          (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt)
          (nd.cg.D.carrier ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt)))
          (nd.cg.D.fields ψC cD j) fs := by
        have h0 := (cn.hSpineEquiv nd.pfBase.frExt nd.pfBase.hFrR _ (lfpTuple_mem _ _ _ _) fs).mpr
          (by simpa only [τ₂, nd.cg.hPfExtFr, LfpDatum.carrier] using hSpNf2)
        rwa [hInv] at h0
      have hfsLen : fs.length = cn.nFj := by rw [hSpNf1.length_eq, cn.hNfLen]
      have hRes2 : ∀ l, l < (nd.cg.D.ids cD ψC).length → ∃ e, (nd.cg.D.resIdx ψC cD j)[l]? = some e ∧
          interp V (consList fs (nd.cg.D.frame ψC
            (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt)
            (nd.cg.D.carrier ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt)))) e =
            projS l t := by
        intro l hl
        obtain ⟨e, he, heq⟩ := hRes1 l hl
        refine ⟨e, he, ?_⟩
        have hlRes : l < (nd.cg.D.resIdx ψC (nd.cg.idxInD cL) j).length := by
          rw [cn.hResLenD, cn.hResLen, hInv]; exact hl
        have heEq : (nd.cg.D.resIdx ψC cD j).getD l default = e := by
          rw [List.getD_eq_getElem?_getD, he]; rfl
        have h1 := cn.hResAgree σ Y fs hfsLen l hlRes
        have h2 := cn.hResAgree nd.pfBase.frExt
          (nd.cg.D.carrier ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt))
          fs hfsLen l hlRes
        have hresGet : cn.resAs.getD l default ∈ cn.resAs := by
          have hlR : l < cn.resAs.length := by rw [cn.hResLen, hInv]; exact hl
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlR, Option.getD_some]
          exact List.getElem_mem hlR
        have hAgFs : ∀ idx0, ¬ nd.cg.pfExt.ctx.isHolePos (nd.cg.pfExt.ctx.hi + cn.nFj) idx0 →
            consList fs τ₁ idx0 = consList fs τ₂ idx0 := by
          intro idx0 hni
          by_cases h1 : idx0 < fs.length
          · exact consList_get_lt fs τ₁ τ₂ idx0 h1
          · rw [consList_get_ge fs τ₁ idx0 (by omega), consList_get_ge fs τ₂ idx0 (by omega)]
            refine nd.cg.pfExt.hRAg τ₁ τ₂ hRExt (idx0 - fs.length) fun hhole => hni ?_
            unfold PosCtx.isHolePos at hhole ⊢; omega
        have hMid : interp V (consList fs τ₁) (cn.resAs.getD l default) =
            interp V (consList fs τ₂) (cn.resAs.getD l default) :=
          interp_congr_noBVar _ (cn.hResNb _ hresGet) hAgFs
        rw [hInv, heEq] at h1 h2
        dsimp only [τ₁, τ₂] at hMid; rw [nd.cg.hPfExtFr] at hMid
        rw [← heq, h1, hMid, ← h2]
      simpa only [nestCl, nestFr, SClause.carrier, LfpDatum.carrier, LfpDatum.HFits, hlt, ↓reduceDIte, nd, ψC] using
        (⟨hj, hSp2, hRes2⟩ : nd.cg.D.HFits ψC _ _ t cD j fs)
  calls := fun b hb G σ hAdm Y hY cD t j fs hcN ht hFits v hv => by
    cases b with
    | zero =>
      have hck : cD < spec.members.length := by
        have hcN' : cD < rb.D₀.N := by simpa [nestCl] using hcN
        rw [rb.hN, rb.hK] at hcN'; exact hcN'
      have hj : j < rb.D₀.nctors cD := hFits.1
      let rc := rootCtors cD hck j hj
      have hv' : v ∈ˢ unionList ((List.range rc.nFj).map fun i =>
          nestCallPred A nodes hNodesOk 0 (rootPosFrame A) fs i (rc.calls.getD i .none)) := by
        simpa only [hck, hj, ↓reduceDIte] using hv
      obtain ⟨s, hsMem, hvs⟩ := mem_unionList.mp hv'
      obtain ⟨i, hiMem, rfl⟩ := List.mem_map.mp hsMem
      have hi : i < rc.nFj := List.mem_range.mp hiMem
      let τ := rb.D₀.frame φ (consList pVals ρ) Y
      have hY' : InTupleSpace (rb.D₀.w φ) rb.D₀.N (rb.D₀.idx φ (consList pVals ρ)) Y := by
        simpa [nestCl] using hY
      have hRτ : (rootPosFrame A).R τ (rootPosFrame A).frExt :=
        ⟨Y, _, hY', lfpTuple_mem _ _ _ _, rfl, rfl⟩
      have hSpNf : SpineFit τ rc.nfAs fs := (rc.hSpineEquiv Y hY' fs).mp hFits.2.1
      have hfsLen : fs.length = rc.nFj := by rw [hSpNf.length_eq, rc.hNfLen]
      have hTakeLen : (fs.take i).length = i := by rw [List.length_take, hfsLen]; omega
      have hFiMem : fs.getD i pt ∈ˢ interp V (consList (fs.take i) τ) (rc.nfAs.getD i default) := by
        have h1 := spineFit_getElem_mem hSpNf i (by rw [rc.hNfLen]; exact hi) (by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < fs.length),
          List.getElem?_eq_getElem (by rw [rc.hNfLen]; exact hi), Option.getD_some]
        exact h1
      have hSpDom : SpineFit τ rc.domAs fs :=
        (FieldsEqOn.spineFit_iff rc.hFieldsEq ((rootPosFrame A).hRDom _ _ hRτ).1 fs).mpr hSpNf
      have hSatTake : Sat V ((rc.domAs.take i).reverse ++ (rootPosFrame A).Δ) (consList (fs.take i) τ) :=
        sat_of_spineFit ((rootPosFrame A).hRDom _ _ hRτ).1
          (spineFit_take (i := i) hSpDom (by rw [rc.hDomLen]; exact Nat.le_of_lt hi))
      have hNfaWd : WellDenotedV V (consList (fs.take i) τ) (rc.nfAs.getD i default) :=
        rc.hFieldGrad i hi _ hSatTake
      obtain ⟨nfI, hSynI⟩ := rc.hCallsSyn i hi
      exact nestKit_call_field A nodes hNodesOk hb hAdm hY (Or.inl ⟨rfl, rfl, rfl⟩)
        hRτ hFiMem hNfaWd hTakeLen hSynI (hRootEdges cD hck j hj i hi) hvs
    | succ idx =>
      have hlt : idx < nodes.length := by omega
      let nd := nodes[idx]
      let ψC := Level.substFn φ nd.cg.lpsC nd.cg.us
      have hcN' : cD < nd.cg.D.N := by simpa [nestCl, hlt] using hcN
      have hcD : cD < nd.cg.D.k := nd.cg.hDwid ▸ hcN'
      have hFits' : nd.cg.D.HFits ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ) Y t cD j fs := by
        simpa [nestCl, hlt] using hFits
      have hj : j < nd.cg.D.nctors cD := hFits'.1
      let cL := nd.cg.idxInGrp cD
      have hcL : cL < nd.cg.grpNames.length := (nd.cg.hIdxInGrp cD hcD).1
      have hInv : nd.cg.idxInD cL = cD := nd.cg.hIdxInvR cD hcD
      let cn := nd.ctorOf cL hcL j (hInv.symm ▸ hj)
      have hv' : v ∈ˢ unionList ((List.range cn.nFj).map fun i =>
          nestCallPred A nodes hNodesOk (idx + 1) nd.cg.pfExt fs i (cn.calls.getD i .none)) := by
        simpa only [nd, cn, cL, hlt, hcD, hj, ↓reduceDIte] using hv
      obtain ⟨s, hsMem, hvs⟩ := mem_unionList.mp hv'
      obtain ⟨i, hiMem, rfl⟩ := List.mem_map.mp hsMem
      have hi : i < cn.nFj := List.mem_range.mp hiMem
      have hR := hAdm.pfBaseR hNodesOk idx hlt rfl
      have hIdxEq : ∀ c', c' < nd.cg.D.N →
          nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ) c' =
          (nestCl A nodes (idx + 1)).Is c' := fun c' hc' => by
        simp only [nestCl, hlt, ↓reduceDIte]
        exact idxSet_eq_of_teleOfFields_eq (nd.cg.hTeleEq σ _ hR c' hc')
      have hYAt : InTupleSpace (nd.cg.D.w ψC) nd.cg.D.N
          (nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V σ)) σ)) Y := by
        intro c' hc'; rw [hIdxEq c' hc']
        simpa [nestCl, hlt] using hY c' (by simpa [nestCl, hlt] using hc')
      let τ := contExtFrame nd.cg.D ψC nd.cg.pAsBase nd.cg.grpNames.length nd.cg.idxInD σ Y
      have hRτ : nd.cg.pfExt.R τ nd.cg.pfExt.frExt := by
        rw [nd.cg.hPfExtR, nd.cg.hPfExtFr]
        exact ⟨σ, nd.pfBase.frExt, Y, _, hR, hYAt, lfpTuple_mem _ _ _ _, rfl, rfl⟩
      have hSpNf : SpineFit τ cn.nfAs fs := (cn.hSpineEquiv σ hR Y hYAt fs).mp (hInv.symm ▸ hFits'.2.1)
      have hfsLen : fs.length = cn.nFj := by rw [hSpNf.length_eq, cn.hNfLen]
      have hTakeLen : (fs.take i).length = i := by rw [List.length_take, hfsLen]; omega
      have hFiMem : fs.getD i pt ∈ˢ interp V (consList (fs.take i) τ) (cn.nfAs.getD i default) := by
        have h1 := spineFit_getElem_mem hSpNf i (by rw [cn.hNfLen]; exact hi) (by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < fs.length),
          List.getElem?_eq_getElem (by rw [cn.hNfLen]; exact hi), Option.getD_some]
        exact h1
      have hSpDom : SpineFit τ cn.domAs fs :=
        (FieldsEqOn.spineFit_iff cn.hFieldsEq (nd.cg.pfExt.hRDom _ _ hRτ).1 fs).mpr hSpNf
      have hSatTake : Sat V ((cn.domAs.take i).reverse ++ nd.cg.pfExt.Δ) (consList (fs.take i) τ) :=
        sat_of_spineFit (nd.cg.pfExt.hRDom _ _ hRτ).1
          (spineFit_take (i := i) hSpDom (by rw [cn.hDomLen]; exact Nat.le_of_lt hi))
      have hNfaWd : WellDenotedV V (consList (fs.take i) τ) (cn.nfAs.getD i default) :=
        cn.hFieldGrad i hi _ hSatTake
      obtain ⟨nfI, hSynI⟩ := cn.hCallsSyn i hi
      have hEntry : NodeEntryOk A nodes (idx + 1) nd := by
        have h0 := hNodesOk idx hlt; rwa [Nat.add_comm] at h0
      have hEdgeI : FieldCallEdgeOk A nodes (idx + 1) (nestDp A nodes (idx + 1)) nd.cg.pfExt i
          (cn.nfAs.getD i default) (cn.fieldCalls.getD i (fun _ => False, 0)).1
          (cn.fieldCalls.getD i (fun _ => False, 0)).2 (cn.calls.getD i .none) := by
        have h0 := hEntry.2.2 cL hcL j (hInv.symm ▸ hj) i hi
        simpa only [nestDp, hlt, ↓reduceDIte] using h0
      exact nestKit_call_field A nodes hNodesOk hb hAdm hY
        (Or.inr ⟨idx, hlt, rfl, rfl, rfl⟩) hRτ hFiMem hNfaWd hTakeLen hSynI hEdgeI hvs
  top := NestAdm.top hNodesOk


/-- **Nested-block induction (`k < K`)**: induction over all classes `c < K` (block members AND
outside container classes) on a nested block via `buildNestKit` + `NestNodeInd.ind_recNodesOn`. -/
theorem block_rec_induction_nested {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (pr : PrefixAndRecTyData u h φ rb)
    (hNest : spec.members.length < w.g.cls.length)
    {ρ : Nat → V} {pVals : List V} (hpFit : SpineFit ρ rb.paramAs pVals)
    (P : Nat → List V → V → Prop)
    (hStep : ∀ (c : Nat) (hc : c < w.g.cls.length)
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
        (cd.D.inj ψ cd.mc j fs)) :
    ∀ (c : Nat) (hc : c < w.g.cls.length) (is : List V) (y : V),
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is →
      y ∈ˢ app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) →
      P c is y := by
  let A := Classical.choice (nestAmb_exists u h φ rb pr hNest ρ pVals hpFit)
  obtain ⟨nodes, rootCtors, hNodesOk, hRootEdges, hAuxHasNode⟩ := extract_all_nodes A hNest
  let K := buildNestKit A nodes rootCtors hNodesOk hRootEdges
  let Kr := w.g.cls.length
  let σB := consList pVals ρ
  have hpLen : pVals.length = spec.nP := (SpineFit.length_eq hpFit).trans rb.hParamAsLen
  let IsR : Nat → V := fun c =>
    if hc : c < Kr then
      let cd := pr.cdOf c hc
      cd.D.idx (Level.substFn φ cd.cvC.levelParams cd.ci.lvls)
        (consList (cd.dsAs.map (interp V σB)) ρ) cd.mc
    else empty
  let CrR : Nat → V := fun c =>
    if hc : c < Kr then
      let cd := pr.cdOf c hc
      cd.D.carrier (Level.substFn φ cd.cvC.levelParams cd.ci.lvls)
        (consList (cd.dsAs.map (interp V σB)) ρ) cd.mc
    else empty
  let nCtR : Nat → Nat := fun c => (w.g.ctors.getD c []).length
  let injR : Nat → Nat → List V → V := fun c j fs =>
    if hc : c < Kr then
      let cd := pr.cdOf c hc
      cd.D.inj (Level.substFn φ cd.cvC.levelParams cd.ci.lvls) cd.mc j fs
    else pt
  let fitR : Nat → V → Nat → List V → Prop := fun c t j fs =>
    ∃ (hc : c < Kr) (_ : j < (w.g.ctors.getD c []).length),
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V σB)
      cd.D.HFits ψ (consList psC ρ) (cd.D.carrier ψ (consList psC ρ)) t cd.mc j fs
  let predR : Nat × Nat × List V → V := fun e =>
    if hc : e.1 < Kr then
      if hj : e.2.1 < (w.g.ctors.getD e.1 []).length then
        let ctd := pr.ctdOf e.1 hc e.2.1 hj
        unionList ((List.range ctd.x.nF).map fun i =>
          if hi : i < ctd.x.nF then
            match hkind : ctd.x.kinds[i]? with
            | some (ClassField.recursive t_cls tl) =>
              if ht : t_cls < Kr then
                let cdT := pr.cdOf t_cls ht
                let rfs := pr.rfsOf e.1 hc e.2.1 hj i t_cls tl hi ht hkind
                teleImage (consList (e.2.2.take i) σB) (rfs.xBs0.map (·.2.2)) fun xs =>
                  tagged t_cls
                    (tupW (cdT.D.u cdT.mc (Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls))
                      (rfs.idxAs0.map (interp V (consList xs (consList (e.2.2.take i) σB)))))
                    (appList (e.2.2.getD i pt) xs)
              else empty
            | _ => empty
          else empty)
      else empty
    else empty
  -- Alignment between class `c < Kr` and any node `b` with `nestRel A nodes c b`!
  have hAlign : ∀ c b (hc : c < Kr), nestRel A nodes c b →
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V σB)
      b < K.nC ∧ cd.mc < (K.cl b).N ∧
      cd.D.idx ψ (consList psC ρ) cd.mc = (K.cl b).Is cd.mc ∧
      cd.D.carrier ψ (consList psC ρ) cd.mc = (K.cl b).carrier (K.fr b) cd.mc ∧
      (∀ j fs, cd.D.inj ψ cd.mc j fs = (K.cl b).inj cd.mc j fs) ∧
      (∀ t j fs, (K.cl b).Fits (K.fr b) ((K.cl b).carrier (K.fr b)) t cd.mc j fs →
        cd.D.HFits ψ (consList psC ρ) (cd.D.carrier ψ (consList psC ρ)) t cd.mc j fs) := by
    intro c b hc hR cd ψ psC
    cases b with
    | zero =>
      have hck : c < spec.members.length := hR
      obtain ⟨hDeq, hmcEq, hψEq, hdsEq⟩ := cd.hRoot hck
      have hcN : cd.mc < rb.D₀.N := by rw [hmcEq, rb.hN, rb.hK]; exact hck
      refine ⟨Nat.zero_lt_succ _, hcN, ?_, ?_, ?_, ?_⟩
      · simp only [K, buildNestKit, nestCl, hDeq, hmcEq, ψ, hψEq, psC, hdsEq ρ pVals hpLen, σB]
      · simp only [K, buildNestKit, nestCl, SClause.carrier, LfpDatum.carrier, hDeq, hmcEq, ψ, hψEq,
          psC, hdsEq ρ pVals hpLen, σB]
      · intro j fs; simp only [K, buildNestKit, nestCl, hDeq, hmcEq, ψ, hψEq]
      · intro t j fs hf
        simpa only [K, buildNestKit, nestCl, SClause.carrier, LfpDatum.carrier, hDeq, hmcEq, ψ, hψEq,
          psC, hdsEq ρ pVals hpLen, σB] using hf
    | succ idx =>
      obtain ⟨hlt, cL, hcL, hclsRel⟩ := hR
      let nd := nodes[idx]
      let ψC := Level.substFn φ nd.cg.lpsC nd.cg.us
      obtain ⟨_, hDeq, hmcEq, hψEq, hdsEq⟩ := nd.cg.hClassEq cL c hcL hclsRel
      obtain ⟨hcD, _⟩ := nd.cg.hIdxInD cL hcL
      have hψEq' : ψ = ψC := hψEq
      have hFitSig : SpineFit ρ (nd.cg.D.params ψC) psC := by
        have h0 := (cd.hDsFit ρ pVals hpFit).2
        rwa [hDeq, hψEq] at h0
      have hInvar := lfp_tail_frame_invar u.mp.base2 nd.cg.hReads nd.cg.hCtorReads nd.cg.hClause
        nd.cg.hDlen nd.cg.hDwid nd.cg.hkPos ψC (σ₂ := nd.pfBase.frExt) hFitSig
      have hMemEq := hInvar.2.1 (nd.cg.idxInD cL) hcD
      have hHFitsIff := hInvar.2.2 (nd.cg.D.carrier ψC (consList psC nd.pfBase.frExt))
        (by
          intro m' hm'
          rw [(hInvar.2.1 m' (nd.cg.hDwid ▸ hm')).1]
          exact lfpTuple_mem _ _ _ _ m' hm')
        (nd.cg.idxInD cL) hcD
      refine ⟨by dsimp only [K, buildNestKit]; omega,
        by
          simp only [K, buildNestKit, nestCl, hlt, ↓reduceDIte]
          change cd.mc < nd.cg.D.N
          rw [hmcEq, nd.cg.hDwid]
          exact hcD, ?_, ?_, ?_, ?_⟩
      · simp only [K, buildNestKit, nestCl, hlt, ↓reduceDIte]
        change cd.D.idx ψ (consList psC ρ) cd.mc =
          nd.cg.D.idx ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt) cd.mc
        rw [hDeq, hmcEq, hψEq', ← hdsEq]
        exact hMemEq.1
      · simp only [K, buildNestKit, nestCl, nestFr, SClause.carrier, hlt, ↓reduceDIte]
        change cd.D.carrier ψ (consList psC ρ) cd.mc =
          nd.cg.D.carrier ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt) cd.mc
        rw [hDeq, hmcEq, hψEq', ← hdsEq]
        exact hMemEq.2.2
      · intro j fs
        simp only [K, buildNestKit, nestCl, hlt, ↓reduceDIte]
        change cd.D.inj ψ cd.mc j fs = nd.cg.D.inj ψC cd.mc j fs
        rw [hDeq, hmcEq, hψEq']
      · intro t j fs hf
        simp only [K, buildNestKit, nestCl, nestFr, SClause.carrier, hlt, ↓reduceDIte] at hf
        change nd.cg.D.HFits ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt)
          (nd.cg.D.carrier ψC (consList (nd.cg.pAsBase.map (interp V nd.pfBase.frExt)) nd.pfBase.frExt))
          t cd.mc j fs at hf
        have hdsEq' : psC = nd.cg.pAsBase.map (interp V nd.pfBase.frExt) := hdsEq
        rw [← hdsEq', hmcEq] at hf
        have hf1 : nd.cg.D.HFits ψC (consList psC ρ)
            (nd.cg.D.carrier ψC (consList psC nd.pfBase.frExt)) t (nd.cg.idxInD cL) j fs :=
          (hHFitsIff t j fs).mpr hf
        have hFrameEq : nd.cg.D.frame ψC (consList psC ρ)
              (nd.cg.D.carrier ψC (consList psC nd.pfBase.frExt)) =
            nd.cg.D.frame ψC (consList psC ρ)
              (nd.cg.D.carrier ψC (consList psC ρ)) := by
          unfold LfpDatum.frame
          congr 1
          apply List.map_congr_left
          intro m' hm'
          simp only [LfpDatum.holeVal, (hInvar.2.1 m' (List.mem_range.mp hm')).2.2]
        have hf2 : nd.cg.D.HFits ψC (consList psC ρ)
            (nd.cg.D.carrier ψC (consList psC ρ)) t (nd.cg.idxInD cL) j fs := by
          simpa only [LfpDatum.HFits, hFrameEq] using hf1
        rw [hDeq, hmcEq, hψEq']
        exact hf2
  have hInd := K.toNodeInd.ind_recNodesOn Kr (fun _ => True) (nestRel A nodes)
    (fun c _ => nestMOf pr c) nCtR IsR CrR injR fitR predR
    -- `hex`
    (fun c hc _ => by
      by_cases hck : c < spec.members.length
      · exact ⟨0, hck⟩
      · obtain ⟨b, nd, cL, hb1, hbLen, hget, hcL, hrel⟩ := hAuxHasNode c (Nat.le_of_not_lt hck) hc
        have hidxLt : b - 1 < nodes.length := by omega
        have hndEq : nodes[b - 1] = nd :=
          Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans hget)
        refine ⟨b, ?_⟩
        rw [show b = (b - 1) + 1 by omega]
        exact ⟨hidxLt, cL, by rwa [hndEq], by rwa [hndEq]⟩)
    -- `hb`
    (fun c b hc hR => (hAlign c b hc hR).1)
    -- `hm`
    (fun c b hc hR => by simpa [nestMOf, Kr, hc, NestKit.toNodeInd] using (hAlign c b hc hR).2.1)
    -- `hIs`
    (fun c b hc hR => by simpa [IsR, nestMOf, Kr, hc, NestKit.toNodeInd] using (hAlign c b hc hR).2.2.1)
    -- `hCr`
    (fun c b hc hR => by
      simpa [CrR, nestMOf, Kr, hc, NestNodeInd.KT, NestKit.toNodeInd] using (hAlign c b hc hR).2.2.2.1)
    -- `hinj`
    (fun c b hc hR j fs => by simpa [injR, nestMOf, Kr, hc, NestKit.toNodeInd] using (hAlign c b hc hR).2.2.2.2.1 j fs)
    -- `hnCt`
    (fun c b hc hR t j fs hf => by
      have hfD := (hAlign c b hc hR).2.2.2.2.2 t j fs (by simpa [nestMOf, Kr, hc, NestKit.toNodeInd, NestNodeInd.KT] using hf)
      simpa only [nCtR, pr.hCtorsLen c hc] using hfD.1)
    -- `hfit`
    (fun c b hc hR t j fs hf => by
      have hfD := (hAlign c b hc hR).2.2.2.2.2 t j fs (by simpa [nestMOf, Kr, hc, NestKit.toNodeInd, NestNodeInd.KT] using hf)
      have hj : j < (w.g.ctors.getD c []).length := by rw [pr.hCtorsLen c hc]; exact hfD.1
      exact ⟨hc, hj, hfD⟩)
    -- `hpredR`
    (fun c b hc hR t j fs ht hf v hv => by
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V σB)
      have hAl := hAlign c b hc hR
      have hfD := hAl.2.2.2.2.2 t j fs (by simpa [nestMOf, Kr, hc, NestKit.toNodeInd, NestNodeInd.KT] using hf)
      have hj : j < (w.g.ctors.getD c []).length := by rw [pr.hCtorsLen c hc]; exact hfD.1
      have htCD : t ∈ˢ cd.D.idx ψ (consList psC ρ) cd.mc := by
        rw [hAl.2.2.1]; simpa [nestMOf, Kr, hc, NestKit.toNodeInd] using ht
      let ctd := pr.ctdOf c hc j hj
      have hFsFit : SpineFit σB (ctd.fBs.map (·.2.2)) fs :=
        ((ctd.hSem ρ pVals hpFit).2.2.2.2 t htCD fs).mp hfD |>.1
      have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
      -- Unpack `v ∈ˢ predR (c, j, fs)`
      have hv' : v ∈ˢ unionList ((List.range ctd.x.nF).map fun i =>
          if hi : i < ctd.x.nF then
            match hkind : ctd.x.kinds[i]? with
            | some (ClassField.recursive t_cls tl) =>
              if ht : t_cls < Kr then
                let cdT := pr.cdOf t_cls ht
                let rfs := pr.rfsOf c hc j hj i t_cls tl hi ht hkind
                teleImage (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2)) fun xs =>
                  tagged t_cls
                    (tupW (cdT.D.u cdT.mc (Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls))
                      (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))))
                    (appList (fs.getD i pt) xs)
              else empty
            | _ => empty
          else empty) := by simpa only [predR, hc, hj, ↓reduceDIte] using hv
      obtain ⟨s, hsMem, hvs⟩ := mem_unionList.mp hv'
      obtain ⟨i, hiMem, rfl⟩ := List.mem_map.mp hsMem
      have hi : i < ctd.x.nF := List.mem_range.mp hiMem
      simp only [hi, ↓reduceDIte] at hvs
      split at hvs
      · rename_i t_cls tl hkind
        by_cases ht_cls : t_cls < Kr
        · simp only [ht_cls, ↓reduceDIte] at hvs
          let cdT := pr.cdOf t_cls ht_cls
          let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
          let rfs := pr.rfsOf c hc j hj i t_cls tl hi ht_cls hkind
          obtain ⟨xs, hxsFit0, hvEq⟩ := mem_teleImage.mp hvs
          have hxsLen : xs.length = tl := by rw [hxsFit0.length_eq, List.length_map, rfs.hxBsLen]
          let isT := rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))
          let t' := tupW (cdT.D.u cdT.mc ψT) isT
          let y' := appList (fs.getD i pt) xs
          refine ⟨t_cls, t', y', ht_cls, hvEq, ?_⟩
          -- Match `b = 0` vs `b = idx + 1` to find the target node `b'` and prove `nenc b' ... ∈ˢ K.pred`!
          cases b with
          | zero =>
            have hck : c < spec.members.length := hR
            obtain ⟨hDeq, hmcEq, _, _⟩ := cd.hRoot hck
            have hj0 : j < rb.D₀.nctors c := by simpa only [cd, hDeq, hmcEq] using hfD.1
            let rc := rootCtors c hck j hj0
            obtain ⟨hiLt, hcallPt, _, hMatch⟩ := rc.hRecMatch hc hj i t_cls tl hi ht_cls hkind
            obtain ⟨hxsFitIff, hiAsEq⟩ := hMatch fs hfsLen
            have hxsFitPf : SpineFit (consList (fs.take i) (rootPosFrame A).frExt)
                ((rc.calls.getD i .none).xBs.map (·.2.2)) xs := (hxsFitIff xs).mpr hxsFit0
            have hiAsEq' := hiAsEq xs hxsLen
            obtain ⟨nfI, hSynI⟩ := rc.hCallsSyn i hiLt
            have hEdgeI := hRootEdges c hck j hj0 i hiLt
            have hmNest : nestMOf pr c = c := by
              simp only [nestMOf, Kr, hc, ↓reduceDIte]; exact hmcEq
            cases hcall : rc.calls.getD i .none with
            | none =>
              rw [hcall] at hSynI; exact absurd hcallPt (hSynI t_cls)
            | hole hIdx tl' xBs iAs =>
              rw [hcall] at hSynI hxsFitPf hiAsEq'
              dsimp only [FieldCall.xBs] at hxsFitPf
              dsimp only [FieldCall.iAs] at hiAsEq'
              obtain ⟨_, hhLt, _, _, _, hclsH, _⟩ := hSynI
              have hholeT : (rootPosFrame A).holeCls hIdx t_cls := hclsH t_cls hcallPt
              have hSpec := nestHoleTarget_spec A nodes hNodesOk 0 (Nat.zero_lt_succ _) hIdx hhLt
              obtain ⟨hRel', hmOf', huEq⟩ := hSpec.2.2 t_cls hholeT
              refine ⟨(nestHoleTarget A nodes hNodesOk 0 hIdx).1, hRel', ?_⟩
              simp only [K, NestKit.toNodeInd, buildNestKit, hmNest, hck, hj0, ↓reduceDIte]
              refine mem_unionList.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hiLt, rfl⟩, ?_⟩
              dsimp only [rc] at hcall
              simp only [nestCallPred, hcall]
              refine mem_teleImage.mpr ⟨xs, hxsFitPf, ?_⟩
              simp only [hmOf', huEq ht_cls, t', y', isT, cdT, ψT, σB, rfs, hiAsEq']
            | cont childId cC tl' xBs pAs iAs =>
              rw [hcall] at hEdgeI hxsFitPf hiAsEq'
              dsimp only [FieldCall.xBs] at hxsFitPf
              dsimp only [FieldCall.iAs] at hiAsEq'
              obtain ⟨_, hch1, hchLen, ndCh, hndCh, _, _, hcCLt, _, _, hRelCh⟩ := hEdgeI
              have hclsCh : ndCh.cg.grpClsRel cC t_cls := hRelCh t_cls hcallPt
              have hchIdxLt : childId - 1 < nodes.length := by omega
              have hndChEq : nodes[childId - 1] = ndCh :=
                Option.some.inj ((List.getElem?_eq_getElem hchIdxLt).symm.trans hndCh)
              obtain ⟨_, hDeqT, hmcEqT, hψEqT, _⟩ := ndCh.cg.hClassEq cC t_cls hcCLt hclsCh
              have hchSucc : childId = (childId - 1) + 1 := by omega
              have hRel' : nestRel A nodes t_cls childId := by
                rw [hchSucc]; exact ⟨hchIdxLt, cC, by rwa [hndChEq], by rwa [hndChEq]⟩
              have hmOf' : nestMOf pr t_cls = ndCh.cg.idxInD cC := by
                simp only [nestMOf, Kr, ht_cls, ↓reduceDIte, hmcEqT]
              have huEq : nestCompU A nodes childId (ndCh.cg.idxInD cC) = cdT.D.u cdT.mc ψT := by
                rw [hchSucc]
                simp only [nestCompU, hchIdxLt, ↓reduceDIte]
                rw [hndChEq]
                simp only [hDeqT, hmcEqT, hψEqT, cdT, ψT]
              refine ⟨childId, hRel', ?_⟩
              simp only [K, NestKit.toNodeInd, buildNestKit, hmNest, hck, hj0, ↓reduceDIte]
              refine mem_unionList.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hiLt, rfl⟩, ?_⟩
              dsimp only [rc] at hcall
              simp only [nestCallPred, hcall, hch1, hchLen, and_self, ↓reduceDIte]
              rw [hndChEq]
              refine mem_teleImage.mpr ⟨xs, hxsFitPf, ?_⟩
              simp only [hmOf', huEq, t', y', isT, cdT, ψT, σB, rfs, hiAsEq']
          | succ idx =>
            obtain ⟨hlt, cL, hcL, hclsRel⟩ := hR
            let nd := nodes[idx]
            obtain ⟨_, hDeq, hmcEq, _, _⟩ := nd.cg.hClassEq cL c hcL hclsRel
            obtain ⟨hcD, _⟩ := nd.cg.hIdxInD cL hcL
            have hjD : j < nd.cg.D.nctors (nd.cg.idxInD cL) := by
              simpa only [cd, hDeq, hmcEq] using hfD.1
            have hInv : nd.cg.idxInGrp (nd.cg.idxInD cL) = cL := nd.cg.hIdxInvL cL hcL
            let cn := nd.ctorOf cL hcL j hjD
            obtain ⟨hiLt, hcallPt, _, hMatch⟩ :=
              cn.hRecMatch c hc hclsRel hj i t_cls tl hi ht_cls hkind
            obtain ⟨hxsFitIff, hiAsEq⟩ := hMatch fs hfsLen
            have hxsFitPf : SpineFit (consList (fs.take i) nd.cg.pfExt.frExt)
                ((cn.calls.getD i .none).xBs.map (·.2.2)) xs := (hxsFitIff xs).mpr hxsFit0
            have hiAsEq' := hiAsEq xs hxsLen
            obtain ⟨nfI, hSynI⟩ := cn.hCallsSyn i hiLt
            have hEntry : NodeEntryOk A nodes (idx + 1) nd := by
              have h0 := hNodesOk idx hlt; rwa [Nat.add_comm] at h0
            have hEdgeI := hEntry.2.2 cL hcL j hjD i hiLt
            have hmNest : nestMOf pr c = nd.cg.idxInD cL := by simp [nestMOf, Kr, hc, hmcEq]
            have hcnFields : ∀ (hcL' : nd.cg.idxInGrp (nd.cg.idxInD cL) < nd.cg.grpNames.length)
                (hjD' : j < nd.cg.D.nctors (nd.cg.idxInD (nd.cg.idxInGrp (nd.cg.idxInD cL)))),
                (nd.ctorOf (nd.cg.idxInGrp (nd.cg.idxInD cL)) hcL' j hjD').nFj = cn.nFj ∧
                (nd.ctorOf (nd.cg.idxInGrp (nd.cg.idxInD cL)) hcL' j hjD').calls = cn.calls := by
              have go : ∀ (cL' : Nat) (hcL' : cL' < nd.cg.grpNames.length)
                  (hjD' : j < nd.cg.D.nctors (nd.cg.idxInD cL')), cL' = cL →
                  (nd.ctorOf cL' hcL' j hjD').nFj = cn.nFj ∧
                  (nd.ctorOf cL' hcL' j hjD').calls = cn.calls :=
                fun cL' hcL' hjD' heq => by subst heq; exact ⟨rfl, rfl⟩
              exact fun hcL' hjD' => go _ hcL' hjD' hInv
            cases hcall : cn.calls.getD i .none with
            | none =>
              rw [hcall] at hSynI; exact absurd hcallPt (hSynI t_cls)
            | hole hIdx tl' xBs iAs =>
              rw [hcall] at hSynI hxsFitPf hiAsEq'
              dsimp only [FieldCall.xBs] at hxsFitPf
              dsimp only [FieldCall.iAs] at hiAsEq'
              obtain ⟨_, hhLt, _, _, _, hclsH, _⟩ := hSynI
              have hholeT : nd.cg.pfExt.holeCls hIdx t_cls := hclsH t_cls hcallPt
              have hSpec := nestHoleTarget_spec A nodes hNodesOk (idx + 1) (by omega) hIdx
                (by simpa [hlt] using hhLt)
              obtain ⟨hRel', hmOf', huEq⟩ := hSpec.2.2 t_cls (by simpa [hlt] using hholeT)
              refine ⟨(nestHoleTarget A nodes hNodesOk (idx + 1) hIdx).1, hRel', ?_⟩
              simp only [K, NestKit.toNodeInd, buildNestKit, hmNest, hlt, ↓reduceDIte]
              have hcD' : nd.cg.idxInD cL < nodes[idx].cg.D.k := hcD
              have hjD' : j < nodes[idx].cg.D.nctors (nd.cg.idxInD cL) := hjD
              simp only [hcD', hjD', ↓reduceDIte]
              change _ ∈ˢ unionList ((List.range (nd.ctorOf (nd.cg.idxInGrp (nd.cg.idxInD cL)) _ j _).nFj).map fun i' =>
                nestCallPred A nodes hNodesOk (idx + 1) nd.cg.pfExt fs i'
                  ((nd.ctorOf (nd.cg.idxInGrp (nd.cg.idxInD cL)) _ j _).calls.getD i' .none))
              rw [(hcnFields _ _).1, (hcnFields _ _).2]
              refine mem_unionList.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hiLt, rfl⟩, ?_⟩
              simp only [nestCallPred, hcall]
              refine mem_teleImage.mpr ⟨xs, hxsFitPf, ?_⟩
              simp only [hmOf', huEq ht_cls, t', y', isT, cdT, ψT, σB, rfs, hiAsEq']
            | cont childId cC tl' xBs pAs iAs =>
              rw [hcall] at hEdgeI hxsFitPf hiAsEq'
              dsimp only [FieldCall.xBs] at hxsFitPf
              dsimp only [FieldCall.iAs] at hiAsEq'
              obtain ⟨_, hch1, hchLen, ndCh, hndCh, _, _, hcCLt, _, _, hRelCh⟩ := hEdgeI
              have hclsCh : ndCh.cg.grpClsRel cC t_cls := hRelCh t_cls hcallPt
              have hchIdxLt : childId - 1 < nodes.length := by omega
              have hndChEq : nodes[childId - 1] = ndCh :=
                Option.some.inj ((List.getElem?_eq_getElem hchIdxLt).symm.trans hndCh)
              obtain ⟨_, hDeqT, hmcEqT, hψEqT, _⟩ := ndCh.cg.hClassEq cC t_cls hcCLt hclsCh
              have hchSucc : childId = (childId - 1) + 1 := by omega
              have hRel' : nestRel A nodes t_cls childId := by
                rw [hchSucc]; exact ⟨hchIdxLt, cC, by rwa [hndChEq], by rwa [hndChEq]⟩
              have hmOf' : nestMOf pr t_cls = ndCh.cg.idxInD cC := by
                simp only [nestMOf, Kr, ht_cls, ↓reduceDIte, hmcEqT]
              have huEq : nestCompU A nodes childId (ndCh.cg.idxInD cC) = cdT.D.u cdT.mc ψT := by
                rw [hchSucc]
                simp only [nestCompU, hchIdxLt, ↓reduceDIte]
                rw [hndChEq]
                simp only [hDeqT, hmcEqT, hψEqT, cdT, ψT]
              refine ⟨childId, hRel', ?_⟩
              simp only [K, NestKit.toNodeInd, buildNestKit, hmNest, hlt, ↓reduceDIte]
              have hcD' : nd.cg.idxInD cL < nodes[idx].cg.D.k := hcD
              have hjD' : j < nodes[idx].cg.D.nctors (nd.cg.idxInD cL) := hjD
              simp only [hcD', hjD', ↓reduceDIte]
              change _ ∈ˢ unionList ((List.range (nd.ctorOf (nd.cg.idxInGrp (nd.cg.idxInD cL)) _ j _).nFj).map fun i' =>
                nestCallPred A nodes hNodesOk (idx + 1) nd.cg.pfExt fs i'
                  ((nd.ctorOf (nd.cg.idxInGrp (nd.cg.idxInD cL)) _ j _).calls.getD i' .none))
              rw [(hcnFields _ _).1, (hcnFields _ _).2]
              refine mem_unionList.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hiLt, rfl⟩, ?_⟩
              simp only [nestCallPred, hcall, hch1, hchLen, and_self, ↓reduceDIte]
              rw [hndChEq]
              refine mem_teleImage.mpr ⟨xs, hxsFitPf, ?_⟩
              simp only [hmOf', huEq, t', y', isT, cdT, ψT, σB, rfs, hiAsEq']
        · simp only [ht_cls, ↓reduceDIte] at hvs; exact absurd hvs (not_mem_empty _)
      · exact absurd hvs (not_mem_empty _))
  -- Instantiate `hInd` with `Q u` reading `P c is y` at every tagged major!
  let Q : V → Prop := fun u =>
    ∀ (c : Nat) (hc : c < Kr) (is : List V) (y : V),
      let cd := pr.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      SpineFit σB (cd.idxBs.map (·.2.2)) is →
      u = tagged c (tupW (cd.D.u cd.mc ψ) is) y →
      P c is y
  have hQ : ∀ u, u ∈ˢ unionSet Kr IsR CrR →
      (∃ e : Nat × Nat × List V, (e.1 < Kr ∧ e.2.1 < nCtR e.1 ∧ ∃ t0, t0 ∈ˢ IsR e.1 ∧
          fitR e.1 t0 e.2.1 e.2.2 ∧ u = tagged e.1 t0 (injR e.1 e.2.1 e.2.2)) ∧
        ∀ v, v ∈ˢ predR e → Q v) → Q u := by
    intro u _ ⟨⟨c0, j, fs⟩, ⟨hc0, hj0, t0, ht0, hfit0, huEq⟩, hpred⟩ c hc is y cd ψ his huEq'
    obtain ⟨rfl, htEq, hyEq⟩ := tagged_inj (huEq'.symm.trans huEq)
    let psC := cd.dsAs.map (interp V σB)
    have hj : j < (w.g.ctors.getD c []).length := hj0
    let ctd := pr.ctdOf c hc j hj
    have htCD : t0 ∈ˢ cd.D.idx ψ (consList psC ρ) cd.mc := by
      simpa only [IsR, hc, ↓reduceDIte] using ht0
    obtain ⟨_, _, hfD⟩ := hfit0
    obtain ⟨hFsFit, htRes⟩ := ((ctd.hSem ρ pVals hpFit).2.2.2.2 t0 htCD fs).mp hfD
    have hSatPC : Sat V (cd.D.params ψ).reverse (consList psC ρ) :=
      sat_reverse_of_spineFit (cd.hDsFit ρ pVals hpFit).2
    have hisFitD : SpineFit (consList psC ρ) (cd.D.ids cd.mc ψ) is :=
      ((cd.hIdxOk ρ pVals hpFit).2.1 is).mp his
    have hresFitD : SpineFit (consList psC ρ) (cd.D.ids cd.mc ψ)
        (ctd.resIdxAs.map (interp V (consList fs σB))) :=
      ((ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit).2.1
    have hisEq : is = ctd.resIdxAs.map (interp V (consList fs σB)) :=
      (tupW_eq_iff_of_spineFit (cd.hClause.idxOk ψ (consList psC ρ) hSatPC cd.mc (cd.hDwid ▸ cd.hmc))
        hisFitD hresFitD).mp (htEq.trans htRes)
    have hyEq' : y = cd.D.inj ψ cd.mc j fs := by
      simpa only [injR, hc, ↓reduceDIte] using hyEq
    rw [hisEq, hyEq']
    refine hStep c hc j hj fs hFsFit fun i t_cls tl hi ht_cls hkind xs hXsFit => ?_
    let cdT := pr.cdOf t_cls ht_cls
    let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
    let rfs := pr.rfsOf c hc j hj i t_cls tl hi ht_cls hkind
    have hFsTakeFit : SpineFit σB ((ctd.fBs.take i).map (·.2.2)) (fs.take i) := by
      have := spineFit_take (i := i) hFsFit (by rw [List.length_map, ctd.hfBsLen]; exact Nat.le_of_lt hi)
      rwa [← List.map_take] at this
    have hisTFit := (recFieldSem_idx_fit rfs hi hpFit hFsTakeFit hXsFit).1
    have hPredMem : tagged t_cls
        (tupW (cdT.D.u cdT.mc ψT) (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB)))))
        (appList (fs.getD i pt) xs) ∈ˢ predR (c, j, fs) := by
      simp only [predR, hc, hj, ↓reduceDIte]
      refine mem_unionList.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
      simp only [hi, ↓reduceDIte]
      have hkind' : (pr.ctdOf c hc j hj).x.kinds[i]? = some (.recursive t_cls tl) := hkind
      split
      · rename_i t' tl' hk'
        rw [hkind'] at hk'
        obtain ⟨rfl, rfl⟩ := ClassField.recursive.inj (Option.some.inj hk')
        rw [dif_pos ht_cls]
        exact mem_teleImage.mpr ⟨xs, hXsFit, rfl⟩
      · rename_i hne
        exact absurd hkind' (hne _ _)
    exact hpred _ hPredMem t_cls ht_cls _ _ hisTFit rfl
  intro c hc is y cd ψ psC his hy
  have hKr : c < Kr := hc
  have hisD : SpineFit (consList psC ρ) (cd.D.ids cd.mc ψ) is :=
    ((cd.hIdxOk ρ pVals hpFit).2.1 is).mp his
  have htMem : tupW (cd.D.u cd.mc ψ) is ∈ˢ IsR c := by
    simp only [IsR, hKr, ↓reduceDIte]; exact tupW_mem hisD
  have hyMem : y ∈ˢ app (CrR c) (tupW (cd.D.u cd.mc ψ) is) := by
    simp only [CrR, hKr, ↓reduceDIte]; exact hy
  exact hInd Q hQ c hKr trivial _ htMem y hyMem c hKr is y his rfl


end NestedInductionSection

end Ix.Kernel.Model.Uniform
