import IxCCCorrect.VerifySoundStdinA

/-!
# The grounding of array programs at `Nat` arguments (`IxCCCorrect.GroundArrayL`)

The soundness of production `groundShapeCheckSrcA` (`IxCC.Ground.Pipeline`): the Route M + F6a
array check (`groundCheckArrL`, `headRegimeSBL`, `arrOkCtorPB`, as on the standard-input route)
at a root of `Nat` parameters gives `GroundOkS`, the grounding interface the Tier1 composition
reads; with `certOkT` and `shapeRootB` it gives canonical results (`returnsCanon_of_shapeT`).

* `rootCanon_coreFaith`: `rootCanon_coreWK` over `FaithWithK` and `NatBasis`.
* `GroundedNatAL`, the decided hypotheses on `selEnv`, and `GroundedNatAL.same`.
* `GroundOkRAL`, `GroundOkRAL.toS`.
* `groundCheckA_sound`, `groundShapeCheckSrcA_sound`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Result)
open IxCC.Grounding

universe u w

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **`rootCanon_coreWK` from the faithfulness facts and the `Nat` basis alone** (the two of
`GroundFactsWithK` its proof reads), so that the Route M array check, which gives `FaithWithK`
and `NatBasis` through `coreFacts_of_sansKS` rather than a whole `GroundFactsWithK`, reaches it. -/
theorem rootCanon_coreFaith {M : Model V env} (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTy} {res : FoTy} {R Wd : Prop} {Kd : CId → Prop}
    (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl)) (hN : NatBasis env)
    (hR : RootFacts p env κ ann (· ∈ Sl) root args res)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    {k : Nat} {xs : List Value} {es : List KExpr} {v : Value}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hcan : CanonAt p res v) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hF0 := natFacts M hN φ
  have hAll := hAllK k
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  -- δ on the root
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i q h; simp at h
  have hrelf := hAll.evalConst [] root f φ hf hR.mem hOkR hlv
  -- the arguments
  obtain ⟨F, Es, hFd, hEs, rfl⟩ := (den_mkAppN es).mp hX
  obtain rfl : F = M.cval (κ root) φ := (den_const0 hfr hlr).mp hFd
  have hargs : ∀ {ts : List FoTy} {xs : List Value} {es : List KExpr} {Es : List V},
      (∀ D, FoTy.enum D ∈ ts → FoTy.enum D ∈ args) → FoArgs p κ ts xs es →
      DenotesList M.cval env φ ρ es Es →
      RelSlots M p κ lpsOf (· ∈ Sl) Ok' (xs.map .val) Es ∧
        ∀ (E : BVarIdx → V), Fits M.cval env φ E
          (piTele (ts.map fun t => (t.kexpr κ, { pw := PropWhen.never })) (res.kexpr κ)) Es
          (pushAll Es E) (res.kexpr κ) := by
    intro ts xs es Es hsub hA hEs
    induction hA generalizing Es with
    | nil => cases hEs; exact ⟨.nil, fun E => by rw [pushAll_nil]; exact .nil⟩
    | @cons t ts x xs e es hv _ ih =>
      cases hEs with
      | @cons _ _ Y Ys hY hYs =>
      obtain ⟨ih1, ih2⟩ := ih (fun D h => hsub D (List.mem_cons_of_mem _ h)) hYs
      have hYrel : RelV M p κ lpsOf (· ∈ Sl) Ok' x Y ∧
          ∀ ρ' Z, Denotes M.cval env φ ρ' (t.kexpr κ) Z → Y ∈ˢ Z := by
        cases hv with
        | nat n =>
          rw [(lit_den M hF0 ρ n Y).mp hY]
          exact ⟨relV_lit_intro hN φ n, fun ρ' Z hZ => by
            rw [(hF0.natD ρ' Z).mp hZ]; exact lit_mem M hF0 n⟩
        | @enum D c i safe cs ty hd hc =>
          have hE := hR.enums D (Or.inl (hsub D (List.mem_cons_self ..)))
          obtain ⟨hrel, hden, hmem⟩ := enum_argWK (M := M) (Ok' := Ok') hfaith hE hd hc φ
          rw [(hden ρ Y).mp hY]
          exact ⟨hrel, fun ρ' Z hZ => hmem ρ' Z hZ⟩
      refine ⟨.cons (.val hYrel.1) ih1, fun E => ?_⟩
      obtain ⟨Z, hZ⟩ : ∃ Z, Denotes M.cval env φ E (t.kexpr κ) Z := by
        cases t with
        | nat => exact ⟨_, (hF0.natD E _).mpr rfl⟩
        | enum D =>
          obtain ⟨_, _, _, _, ⟨ciD, hfD, hlD⟩, _⟩ := hR.enums D (Or.inl (hsub D (List.mem_cons_self ..)))
          exact ⟨_, (den_const0 hfD hlD).mpr rfl⟩
      have h2 := ih2 (push Y E)
      rw [← pushAll_cons] at h2
      exact .cons hZ (hYrel.2 E Z hZ) (by simpa using h2)
  obtain ⟨hrelEs, hfitEs⟩ := hargs (fun D h => h) hA hEs
  -- the chain of applications, at graph-regime sites
  obtain ⟨TT, hTT, hmem⟩ := mem_key M hfr φ ρ
  rw [htr] at hTT
  have hchain : AppChain (M.cval (κ root) φ) Es :=
    appChain_of_fits _ _ hTT hmem (hfitEs ρ) (by
      have := denotesList_length hEs
      have hl := foArgs_length hA
      simp; omega) (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        simp [regime])
  have hrelv := hAll.applyAll f (xs.map .val) v _ Es happ hrelf hrelEs hchain
  -- the canonical form
  cases res with
  | nat =>
    obtain ⟨w, rfl⟩ := hcan
    rw [relV_lit_eq hL hN φ hrelv]
    exact (lit_den M hF0 ρ w _).mpr rfl
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, tyc, rfl, hdc⟩ := hcan
    have hE := hR.enums D (Or.inr rfl)
    obtain ⟨safe, ty, cs, hd, -, hctors, hback⟩ := hR.enums D (Or.inr rfl)
    generalize hXv : Es.foldl app (M.cval (κ root) φ) = Xv at hrelv ⊢
    cases hrelv with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc hSc _ hfc' hPl hFl _ hfs _ =>
    have hc : cs[i]? = some c := hback c hSc s lv i 0 0 tyc hdc
    obtain ⟨_, hden, _⟩ := enum_argWK (M := M) (Ok' := Ok') hfaith hE hd hc φ
    obtain ⟨_, _, cvc, hfc, hlc, _⟩ := hctors i c hc
    obtain rfl := List.eq_nil_of_length_eq_zero (relVs_length hfs)
    have hnf : nf = 0 := by simpa using hFl.symm
    subst hnf
    rw [hfc] at hfc'
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
    obtain ⟨rfl, rfl, -⟩ := hfc'
    obtain rfl := List.eq_nil_of_length_eq_zero hPl
    rw [List.nil_append, List.foldl_nil,
      hL.cval_params _ _ hfc ψ φ (by simp [ConstantInfo.toConstantVal, hlc])]
    exact (hden ρ _).mpr rfl

/-- **The decided hypotheses of the Route M + F6a array root theorem at `Nat` arguments**, on
`selEnv` of the reading and the closure `Sl`. -/
structure GroundedNatAL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (Inst : List (CId × Levels))
    (aux : ArrayAuxKeys) (root : CId) (args : List FoTy) (res : FoTy) : Prop where
  check : groundCheckArrL p (selEnv p env κ Sl) κ lpsOf ann Sl aux = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSBL p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  arrOk : arrOkCtorPB p ann Inst = true
  root : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res

/-- **The root on literals and its canonical result denote the same set** (as `GroundedA.same`,
over the Route M array check). -/
theorem GroundedNatAL.same {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {root : CId} {res : FoTy} {ns : List Nat}
    (h : GroundedNatAL p env κ lpsOf ann Sl Inst aux root (List.replicate ns.length FoTy.nat) res)
    (M : Model V env) {k : Nat} {v : Value}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v) (hcan : CanonAt p res v)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
      Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check h.inst
  have hLD := litDefs_of_check h.litDefs
  have hLN := lawsNoCanon_of_model M' hLD
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb h.check
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hF0 := natFacts M' hN φ
  obtain ⟨ci, hfr, hlr, -⟩ := h.root.stored
  have hApp' : Denotes M'.cval (selEnv p env κ Sl) φ ρ
      (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr)))
      ((ns.map (litSet M' φ)).foldl app (M'.cval (κ root) φ)) :=
    (den_mkAppN _).mpr ⟨_, _, (den_const0 hfr hlr).mpr rfl, denotesList_lits M' hF0 ρ ns, rfl⟩
  have hRes' := rootCanon_coreFaith (M := M') hLN.core hfaith hN h.root
    (allPK_of_groundCheckArrL_ctor (M := M') h.check h.noCanon h.litDefs h.inst h.headRegime
      h.arrOk)
    ⟨h.root.ok.1, .inl h.root.ok, hroot⟩ (foArgs_nats p κ ns) hrun hcan φ ρ _ hApp'
  rw [hc, hden] at hApp' hRes'
  exact ⟨_, hApp', hRes'⟩

end Sem

/-- **`GroundOkR` over the Route M array check**: the reading's grounding facts at the claim's
target, with `GroundedNatAL` in place of `Grounded`. -/
def GroundOkRAL (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (target : Ixon.Address) (abi : Abi) : Prop :=
  ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
      (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    abi.params = List.replicate (arityOf src root) ArgTy.nat ∧
    GroundedNatAL src r.kenv κ lpsOf ann Sl Inst aux root
      (List.replicate (arityOf src root) FoTy.nat) res ∧
    ResultOk src I view r.keyAt κ res abi.result

theorem GroundOkRAL.toS {r : EnvReading} {src : Program} {I : Lam.Erase.Input} {view : View}
    {target : Ixon.Address} {abi : Abi} (h : GroundOkRAL r src I view target abi) :
    GroundOkS.{u} r src I view target abi := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, aux, root, res, hroot, hres, hkey, hparams, hG, hRes⟩ := h
  refine ⟨κ, root, res, hroot, hres, hkey, hparams, ?_, hRes⟩
  intro ns harity V _ M k val hrun hcan φ ρ
  rw [harity] at hG
  exact hG.same M hrun hcan φ ρ

/-- **Soundness of production `groundCheckA`**: acceptance establishes `GroundOkRAL` on the
kernel's reading of the admitted environment. -/
theorem groundCheckA_sound {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {target : Ixon.Address} {abi : Abi}
    (h : groundCheckA k src checked ann view target = .ok abi) :
    GroundOkRAL k.acc src (Lam.Erase.Input.ofProgram src checked) view target abi := by
  unfold groundCheckA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h; dsimp only at h
      split at h
      · split at h
        · rename_i hbud hok
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := groundOkBAL_sound hok
          subst h8
          unfold GroundOkRAL
          have hkey : (EnvReading.ofAccepted k.acc).keyAt =
              fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption := keyOf_eq k.acc
          rw [hkey]
          exact ⟨keyMap k.rd, lpsMap k.acc.env (keyMap k.rd), ann,
            slWithArraysP src (closureOf src root),
            instWithArraysP src ((instWalk src [root] instFuel).getD []),
            (arrayAuxOfEnv? k.acc.env
              (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD arrayAuxDummy,
            root, res, hr, hres, h9, rfl,
            ⟨h2, h3, h4, h5, h6, h7, rootFacts_of_check h1⟩, resultOk_sound h10⟩
        · cases h
      · cases h

/-- **Soundness of production `groundShapeCheckSrcA`**: `GroundOkRAL`, the trap-allowing shape
decision, and root 0's shape at its first-order result type. -/
theorem groundShapeCheckSrcA_sound {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckSrcA k src checked ann view sc target = .ok abi) :
    GroundOkRAL k.acc src (Lam.Erase.Input.ofProgram src checked) view target abi ∧
    SrcShape.certOkT src sc = true ∧
    ∃ (root : CId) (res : FoTy), src.roots.head? = some (target, root) ∧
      resTy src root = some res ∧ shapeRootB src sc root (arityOf src root) res = true := by
  unfold groundShapeCheckSrcA at h
  cases hg : groundCheckA k src checked ann view target with
  | error e => rw [hg] at h; cases h
  | ok abi' =>
    rw [hg] at h; dsimp only at h
    have hok := groundCheckA_sound hg
    obtain ⟨-, -, -, -, -, -, root0, -, hroot0, -⟩ := groundCheckA_sound hg
    cases hr : src.roots.head? with
    | none => rw [hr] at h; cases h
    | some ar =>
      obtain ⟨addr, root⟩ := ar
      rw [hr] at h; dsimp only at h
      cases hres : resTy src root with
      | none => rw [hres] at h; cases h
      | some res =>
        rw [hres] at h; dsimp only at h
        cases hc : SrcShape.certOkT src sc with
        | false => simp [hc] at h
        | true =>
          cases hs : shapeRootB src sc root (arityOf src root) res with
          | false => simp [hc, hs] at h
          | true =>
            simp only [hc, hs, ↓reduceIte, Except.ok.injEq] at h
            subst h
            have h1 := hr.symm.trans hroot0
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            refine ⟨hok, ?_, root, res, ?_, ?_, ?_⟩
            · first | rfl | exact hc
            · first | rfl | exact hr
            · first | rfl | exact hres
            · first | rfl | exact hs

end IxCC.Correct
