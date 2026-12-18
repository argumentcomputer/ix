module

import IxCK.Kernel.Model.Inductives.BlockModel
public import IxCK.Kernel.Model.Inductives.BlockStageCtors
import IxCK.Kernel.Model.Inductives.BlockHoleFold
import IxCK.Kernel.Model.Inductives.FixKit
public section

/-!
# `BlockModelAt` from the stages' three records

`blockModelAt_of_records`: the block's representation, built from the
three records the uniform install's constructors' stage produces
(`BlockNamesOk`, `BlockCtorsStage`, `BlockCtorsCore`).  The environment
invariant's lfp clause is recorded by the install itself (`declBlock`,
`EnvModelM.addLfp`), upstream of the recursor stage.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Name Level ConstantVal ConstantInfo openPisAtFvars)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-! ## `BlockModelAt` from the stages' three records

`declBlock` hands the recursor stage the block data `dR` with the three
records `blockModelAt_of_stages` consumes (`BlockNamesOk`,
`BlockCtorsStage`, `BlockCtorsCore`) rather than the representation
itself.  The members' leaves are the block operator at the HOLE chains
(`BlockCtorsStage.leaf`), whose operator IS the datum's.

`blockModelAt_of_stages`'s per-component clauses (`hlenPps`, `hparams`,
`hparamsC`) are bounded by `d.N` — at `c ≥ d.N` they are not facts
about the block — so the records suffice and only the operator's and
the injections' identification stay premises (both `rfl` at
`blockDataOf`), beside `d.nInst = 0` and `0 < d.k`. -/

/-- **The members' index telescopes are graded** at every parameter
frame, from the constructors' stage. -/
theorem BlockCtorsStage.idxOkAt {envI : (Env md)} {d : BlockData md V}
    {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool}
    {J : Judgements md} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {ctorsOf : Key md → List (Key md)}
    (hS : BlockCtorsStage (V := V) J d lps cvTas p₁ isRec A envI ctorsOf) (hk0 : 0 < d.k) :
    ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
      ∀ c, c < d.N → IdxOk (d.uM c ψ) ρp (d.IdsM c ψ) := by
  intro ψ ρp hs c hc
  have hNk : d.N = d.k := by rw [BlockData.N, hS.inst]; rfl
  exact hS.idxOk 0 hk0 ψ ρp hs c (by rw [← hNk]; exact hc)

/-- **The operator's fibre is the hole fit**, from the stages' records:
the datum's operator is the hole operator (`hPhi`), whose fibre is the
hole fit (`LfpDatum.holeOp_fibre`). -/
theorem blockHoleFib_of_records {envC envI : (Env md)} {mo : EnvModel V envC} {d : BlockData md V}
    {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool}
    {J : Judgements md} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {ctorsOf : Key md → List (Key md)}
    (hN : BlockNamesOk (V := V) d cvTas)
    (hS : BlockCtorsStage (V := V) J d lps cvTas p₁ isRec A envI ctorsOf)
    (hcore : BlockCtorsCore mo d lps cvTas p₁ isRec A d.k)
    (hk0 : 0 < d.k)
    (hPhi : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), d.Φ ψ ρp = d.toLfp.holeOp ψ ρp)
    (hinj : ∀ (ψ : LevelParam → Nat) (c j : Nat) (fs : List V),
      d.inj ψ c j fs = if d.w ψ = 0 then (pt : V) else inj j (mkTower (fs ++ [pt]))) :
    ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
      ∀ X, InTupleSpace (d.w ψ) d.N (d.idx ψ ρp) X → ∀ c, c < d.N →
      ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ x,
        x ∈ˢ app (d.Φ ψ ρp X c) t ↔ ∃ j fs, d.toLfp.HFits ψ ρp X t c j fs ∧ x = d.inj ψ c j fs := by
  intro ψ ρp hs X _ c hc t ht x
  have hH : BlockHoleFacts mo d lps := blockHoleFacts_of_stage hN hS hcore hk0
  have hidxOk := hS.idxOkAt hk0
  have hok : d.toLfp.HoleTmOk ψ ρp := fun m hm _ =>
    (hidxOk ψ ρp hs m (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _))).2
  have hres : ∀ j, j < d.toLfp.nctors c →
      (d.toLfp.resIdx ψ c j).length = (d.toLfp.ids c ψ).length := by
    intro j hj
    show (d.absE ψ c j).length = (d.IdsM c ψ).length
    simp only [BlockData.absE, List.length_map]
    exact hH.lenE ψ c hc j hj
  rw [hPhi, LfpDatum.holeOp_fibre hok (Nat.le_add_right _ _) X hres ht x]
  refine exists_congr fun j => exists_congr fun fs => and_congr_right fun _ => ?_
  rw [hinj]
  rfl

/-- **The block's representation, from the stages' three records.** -/
theorem blockModelAt_of_records {envC envI : (Env md)} {mo : EnvModel V envC} {d : BlockData md V}
    {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool}
    {J : Judgements md} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {ctorsOf : Key md → List (Key md)}
    (hN : BlockNamesOk (V := V) d cvTas)
    (hS : BlockCtorsStage (V := V) J d lps cvTas p₁ isRec A envI ctorsOf)
    (hcore : BlockCtorsCore mo d lps cvTas p₁ isRec A d.k)
    (hinst : d.nInst = 0) (hk0 : 0 < d.k)
    (hPhi : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), d.Φ ψ ρp = d.toLfp.holeOp ψ ρp)
    (hinj : ∀ (ψ : LevelParam → Nat) (c j : Nat) (fs : List V),
      d.inj ψ c j fs = if d.w ψ = 0 then (pt : V) else inj j (mkTower (fs ++ [pt]))) :
    BlockModelAt mo d.memberNames d := by
  have hNk : d.N = d.k := by rw [BlockData.N, hinst]; rfl

  have hcAof : ∀ (c j : Nat) (hj : j < (d.ctorsM c).length),
      (d.ctorsM c)[j]? = some (d.ctorsM c)[j] := fun _ _ hj => List.getElem?_eq_getElem hj
  -- the field chains' shape, off the data
  have hlenC : ∀ (ψ : LevelParam → Nat) (c : Nat), (d.Fss c ψ).length = (d.ctorsM c).length := by
    intro ψ c
    show (fssOfR _ _).length = _
    rw [fssOfR_length]
    exact fixCtorDataList_length _ _ _ _ _ _ _ _
  have hFssD : ∀ (ψ : LevelParam → Nat) (c j : Nat) (cA : (ConstantVal md) × Nat),
      (d.ctorsM c)[j]? = some cA →
      (d.Fss c ψ).getD j [] = ((d.dsF c j ψ).drop d.nP).map (·.2.2) :=
    fun _ _ _ _ hj => fssOfR_fixCtorDataList_getD hj
  have hdsLenA : ∀ (ψ : LevelParam → Nat) (c j : Nat) (cA : (ConstantVal md) × Nat),
      (d.ctorsM c)[j]? = some cA → (d.dsF c j ψ).length = d.nP + cA.2 :=
    fun ψ c j cA hj => (hcore.2.2.1 c j cA hj).2.2.1.len ψ
  have hnF : ∀ (ψ : LevelParam → Nat) (c j : Nat) (cA : (ConstantVal md) × Nat),
      (d.ctorsM c)[j]? = some cA → ((d.Fss c ψ).getD j []).length = cA.2 := by
    intro ψ c j cA hj
    rw [hFssD ψ c j cA hj, List.length_map, List.length_drop, hdsLenA ψ c j cA hj]
    omega
  -- the parameter frame, at every component and every constructor
  have hlenPps : ∀ (ψ : LevelParam → Nat) (c : Nat), c < d.N →
      (d.ppsM c ψ).length = d.nP + (d.IdsM c ψ).length :=
    fun ψ c hc => hS.lenPps c ψ (by rw [← hNk]; exact hc)
  have hparams : ∀ (ψ : LevelParam → Nat) (c : Nat), c < d.N → ∀ ρ : Nat → V,
      Sat V (d.params ψ).reverse ρ ↔
        Sat V (((d.ppsM c ψ).take d.nP).map (·.2.2)).reverse ρ := by
    intro ψ c hc ρ
    have hck : c < d.k := by rw [← hNk]; exact hc
    exact ⟨fun h => hS.paramsOf 0 hk0 ψ ρ h c hck, fun h => hS.paramsOf c hck ψ ρ h 0 hk0⟩
  have hparamsC : ∀ (ψ : LevelParam → Nat) (c j : Nat), c < d.N → j < (d.ctorsM c).length →
      ∀ ρ : Nat → V,
      Sat V (d.params ψ).reverse ρ ↔
        Sat V (((d.dsF c j ψ).take d.nP).map (·.2.2)).reverse ρ := by
    intro ψ c j hc hj ρ
    exact (hparams ψ c hc ρ).trans
      ((hS.frames c (by rw [← hNk]; exact hc) j _ (hcAof c j hj)).1 ψ ρ)
  have hH : BlockHoleFacts mo d lps := blockHoleFacts_of_stage hN hS hcore hk0
  have hidxOk := hS.idxOkAt hk0
  have hfib := blockHoleFib_of_records hN hS hcore hk0 hPhi hinj
  -- the formers' leaves: closed, and the members' values at the carrier
  have hcvOf : ∀ c, c < d.k → ∃ cvTb, cvTas[c]? = some cvTb :=
    fun c hc => ⟨_, List.getElem?_eq_getElem (by rw [hN.2.2]; exact hc)⟩
  have hacv : ∀ c, c < d.k → ∀ ψ : LevelParam → Nat, mo.acval (d.memberName c) ψ = A c ψ := by
    intro c hc ψ
    obtain ⟨cvTb, hcvTb⟩ := hcvOf c hc
    rw [hN.1 c cvTb hcvTb]
    exact (hcore.1 c cvTb hcvTb).2.2.1 ψ
  -- at the least tuple the hole fit is the stored fit (the override law)
  have hcarrier : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
      ∀ c, c < d.N → ∀ t, t ∈ˢ d.idx ψ ρp c → ∀ (j : Nat) (fs : List V),
        d.toLfp.HFits ψ ρp (lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)) t c j fs ↔
          d.StoredFit ψ ρp t c j fs := by
    intro ψ ρp hs c hc t _ j fs
    have hck : c < d.k := by rw [← hNk]; exact hc
    have hfam : lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp)
        = blockFamG d.k (d.w ψ) ρp (fun c => d.uM c ψ) (fun c => d.IdsM c ψ)
            (d.toLfp.holeChains ψ) := by
      rw [hPhi]
      show lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (blockPhiG d.N (d.w ψ) ρp (fun c => d.uM c ψ)
          (fun c => d.IdsM c ψ) (d.toLfp.holeChains ψ))
        = lfpTuple (d.w ψ) d.k (blockIdx (fun c => d.uM c ψ) ρp fun c => d.IdsM c ψ)
          (blockPhiG d.k (d.w ψ) ρp (fun c => d.uM c ψ) (fun c => d.IdsM c ψ)
            (d.toLfp.holeChains ψ))
      rw [hNk]
      rfl
    rw [hfam]
    exact blockHFits_lfp_iff hH hinst (fun c _ => hS.leaf c ψ) hs (fun c hc => hS.lenPps c ψ hc)
      (fun c hc => hidxOk ψ ρp hs c (by rw [hNk]; exact hc)) (hS.holeOk ψ ρp hs) hck
      (fun j' hj' => blockOverride hH (fun t ht => hacv t ht ψ) ρp hs hc hj') t j fs
  have hmaps : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp →
      MapsTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) := by
    intro ψ ρp hs
    rw [hPhi]
    show MapsTuple (d.w ψ) d.N (blockIdx (fun c => d.uM c ψ) ρp fun c => d.IdsM c ψ)
      (blockPhiG d.N (d.w ψ) ρp (fun c => d.uM c ψ) (fun c => d.IdsM c ψ) (d.toLfp.holeChains ψ))
    rw [hNk]
    exact blockPhi_maps_of (hS.holeOk ψ ρp hs)
  refine blockModelAt_of_stages mo rfl hinj hlenC (by rw [hNk]; exact hk0) hlenPps
    hidxOk hfib hmaps (fun ψ ρp hs => (hS.holeFun ψ ρp hs).2) hcarrier (fun ψ => d.toLfp.holeChains ψ) ?_ ?_
    hparams ?_
    (fun ψ c j hj => hFssD ψ c j _ (hcAof c j hj)) ?_ hparamsC ?_ ?_
  -- the members' leaves: the block operator at the HOLE chains
  · intro mm hmm ψ
    obtain ⟨hnameOf, -, hlenCv⟩ := hN
    have hmmlt : mm < cvTas.length := by rw [hlenCv]; exact hmm
    have hcv : cvTas[mm]? = some cvTas[mm] := List.getElem?_eq_getElem hmmlt
    rw [hnameOf mm _ hcv, (hcore.1 mm _ hcv).2.2.1 ψ, hS.leaf mm ψ, hNk]
  -- the hole chains are graded, and their operator IS the datum's
  · intro ψ ρp hs
    refine ⟨by rw [hNk]; exact hS.holeOk ψ ρp hs, fun X _ c _ => ?_⟩
    rw [hPhi]
    rfl
  -- the constructors' leaves
  · intro c hc j cA hj ψ
    exact (hcore.2.2.2 c (by rw [← hNk]; exact hc) j cA hj).2.2 ψ
  -- the field lists' lengths against the constructors' binder data
  · intro ψ c j hj
    rw [hdsLenA ψ c j _ (hcAof c j hj), hnF ψ c j _ (hcAof c j hj)]
  -- the field chains are graded at every parameter frame
  · intro ψ ρ hsat c hc
    refine SumFieldsOkB_uChains fun Fs hFs => ?_
    obtain ⟨j, hjget⟩ := List.getElem?_of_mem hFs
    have hjlt : j < (d.Fss c ψ).length := (List.getElem?_eq_some_iff.mp hjget).1
    have hjc : j < (d.ctorsM c).length := by rw [← hlenC ψ c]; exact hjlt
    have hFsEq : Fs = ((d.dsF c j ψ).drop d.nP).map (·.2.2) := by
      rw [← hFssD ψ c j _ (hcAof c j hjc), List.getD_eq_getElem?_getD, hjget]
      rfl
    rw [hFsEq]
    have hfr := hS.frames c (by rw [← hNk]; exact hc) j _ (hcAof c j hjc)
    exact (hfr.2 ψ ρ ((hfr.1 ψ ρ).mp ((hparams ψ c hc ρ).mp hsat))).1
  -- the constructors' RESULT index readings fit the component's telescope
  · intro ψ ρ hsat c hc j hj fs hfs
    have hjc := hcAof c j hj
    have hfr := hS.frames c (by rw [← hNk]; exact hc) j _ hjc
    have hFs : SpineFit ρ (((d.dsF c j ψ).drop d.nP).map (·.2.2)) fs := by
      rw [← hFssD ψ c j _ hjc]; exact hfs
    have hq := (hfr.2 ψ ρ ((hfr.1 ψ ρ).mp ((hparams ψ c hc ρ).mp hsat))).2.2 fs hFs
    rw [show (d.Ess c ψ).getD j [] = d.esF c j ψ from essOfR_fixCtorDataList_getD hjc]
    exact hq


/-! ## The block's LFP CLAUSE from the stages' records

The clause the install records (`EnvModelM.addLfp`) is the
representation's (`BlockModelAt.toLfp`, `BlockLfpHoles.lean`), whose
hole form reads the constructors' facts the records carry
(`BlockHoleFacts`). -/

/-- **The constructors' result indices fit, at the carrier**: the
carrier is the least tuple of the hole chains, where the result index
readings are the stored ones (`blockResIdxFit_lfp`), which the constructors' typing puts
in the member's index telescope (`BlockModelAt.resIdxFit`). -/
theorem blockResIdxFit_of_records {envC envI : (Env md)} {mo : EnvModel V envC} {d : BlockData md V}
    {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool}
    {J : Judgements md} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {ctorsOf : Key md → List (Key md)}
    (hN : BlockNamesOk (V := V) d cvTas)
    (hS : BlockCtorsStage (V := V) J d lps cvTas p₁ isRec A envI ctorsOf)
    (hcore : BlockCtorsCore mo d lps cvTas p₁ isRec A d.k)
    (hinst : d.nInst = 0) (hk0 : 0 < d.k)
    (hPhi : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), d.Φ ψ ρp = d.toLfp.holeOp ψ ρp)
    (hM : BlockModelAt mo d.memberNames d) :
    LfpResIdxFit d.toLfp := by
  have hNk : d.N = d.k := by rw [BlockData.N, hinst]; rfl
  have hH : BlockHoleFacts mo d lps := blockHoleFacts_of_stage hN hS hcore hk0
  have hidxOk := hS.idxOkAt hk0
  have hacv : ∀ c, c < d.k → ∀ ψ : LevelParam → Nat, mo.acval (d.memberName c) ψ = A c ψ := by
    intro c hc ψ
    obtain ⟨cvTb, hcvTb⟩ : ∃ cvTb, cvTas[c]? = some cvTb :=
      ⟨_, List.getElem?_eq_getElem (by rw [hN.2.2]; exact hc)⟩
    rw [hN.1 c cvTb hcvTb]
    exact (hcore.1 c cvTb hcvTb).2.2.1 ψ
  intro ψ ρp hs c hc j hj fs hfit
  have hfam : d.toLfp.carrier ψ ρp
      = blockFamG d.k (d.w ψ) ρp (fun c => d.uM c ψ) (fun c => d.IdsM c ψ)
          (d.toLfp.holeChains ψ) := by
    show lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (d.Φ ψ ρp) = _
    rw [hPhi]
    show lfpTuple (d.w ψ) d.N (d.idx ψ ρp) (blockPhiG d.N (d.w ψ) ρp (fun c => d.uM c ψ)
        (fun c => d.IdsM c ψ) (d.toLfp.holeChains ψ))
      = lfpTuple (d.w ψ) d.k (blockIdx (fun c => d.uM c ψ) ρp fun c => d.IdsM c ψ)
        (blockPhiG d.k (d.w ψ) ρp (fun c => d.uM c ψ) (fun c => d.IdsM c ψ)
          (d.toLfp.holeChains ψ))
    rw [hNk]
    rfl
  rw [hfam] at hfit ⊢
  exact blockResIdxFit_lfp hH (fun c _ => hS.leaf c ψ) hs (fun c hc => hS.lenPps c ψ hc)
    (fun c hc => hidxOk ψ ρp hs c (by rw [hNk]; exact hc)) (hS.holeOk ψ ρp hs) hc
    (fun j' hj' => blockOverride hH (fun t ht => hacv t ht ψ) ρp hs hc hj')
    (fun j' hj' fs' hf' => hM.resIdxFit ψ ρp hs c hc j' hj' fs' hf') j hj fs hfit

/-- **The block's lfp clause, in hole form, from the stages' records.** -/
theorem blockLfpClause_of_records {envC envI : (Env md)} {mo : EnvModel V envC} {d : BlockData md V}
    {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : Ix.Kernel.BlockShape md} {isRec : Bool}
    {J : Judgements md} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {ctorsOf : Key md → List (Key md)}
    (hN : BlockNamesOk (V := V) d cvTas)
    (hS : BlockCtorsStage (V := V) J d lps cvTas p₁ isRec A envI ctorsOf)
    (hcore : BlockCtorsCore mo d lps cvTas p₁ isRec A d.k)
    (hinst : d.nInst = 0) (hk0 : 0 < d.k)
    (hPhi : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), d.Φ ψ ρp = d.toLfp.holeOp ψ ρp)
    (hinj : ∀ (ψ : LevelParam → Nat) (c j : Nat) (fs : List V),
      d.inj ψ c j fs = if d.w ψ = 0 then (pt : V) else inj j (mkTower (fs ++ [pt])))
    (hfok : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V), Sat V (d.params ψ).reverse ρp → d.w ψ ≠ 0 →
      ∀ X, InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
      ∀ c, c < d.toLfp.N → ∀ j, j < d.toLfp.nctors c →
        FieldsOkB (d.toLfp.w ψ) (d.toLfp.frame ψ ρp X) (d.toLfp.fields ψ c j)) :
    LfpClause mo.acval d.toLfp :=
  have hM := blockModelAt_of_records hN hS hcore hinst hk0 hPhi hinj
  hM.toLfp (lps := lps) (blockHoleFacts_of_stage hN hS hcore hk0)
    (blockResIdxFit_of_records hN hS hcore hinst hk0 hPhi hM)
    (fun ψ hw c j fs h => by
      rw [hinj, if_neg hw] at h
      exact pt_ne_kpair _ _ (h.symm.trans (spair_eq_kpair _ _)))
    hfok

end Ix.Kernel.Model
