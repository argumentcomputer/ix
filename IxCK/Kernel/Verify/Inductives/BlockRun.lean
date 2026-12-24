module

public import IxCK.Kernel.Verify.Inductives.BlockRunPos
public import IxCK.Kernel.Verify.Inductives.BlockRunRec
public import IxCK.Kernel.Semantics.Inductives.DeclUniformRunJ

set_option linter.unusedSectionVars false

@[expose] public section

/-!
# Soundness of the uniform checked inductive installer (`BlockRun`)

`checkBlock_sound`: every block the uniform installer `checkBlock`
(`IxCK/Kernel/Inductives/BlockTail.lean`) accepts, from an environment
satisfying the env invariant `P`, yields the complete rules-tier record
`DeclUniformRunJ J W env block nP env₂` of `IxCK/Kernel/Semantics/Inductives/
DeclUniformRunJ.lean` and preserves `P`. It is generic over the monad (observed
by `X : ExcObs md m`) and the soundness bundle `hO : OpsPackW X ops J W P` of the
checker operations, and is assembled from the stage inversions of
`BlockRunInds` (formers, constructors, index sorts, tables, plumbing),
`BlockRunPos` (positivity and the walked normal-form table) and `BlockRunRec`
(classes, generated and stream recursors).
-/

namespace Ix.Kernel.BlockRun

open Ix.Kernel
open Ix.Kernel.Semantics

section Sound

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

/-- **Soundness of the uniform installer**: an accepted block run is a
`DeclUniformRunJ` record, and the env invariant `P` is preserved. -/
theorem checkBlock_sound (hO : OpsPackW X ops J W P) {env env₂ : Env md} (hP : P env)
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hparts : blockParts? nP block = some p₀)
    (h : checkBlock ops env block p₀ = X.ok env₂) :
    DeclUniformRunJ J W env block nP env₂ ∧ P env₂ := by
  obtain ⟨hcn, hmn, hbt, hbf, q, hpass, htail⟩ := checkBlock_inv h
  obtain ⟨p₁, ctx, holes, pos, st, hInds, hCtors, hNest, hCls, hPos, hSeeds, hparams, htbl, hp⟩ :=
    checkBlockPass_inv hpass
  obtain ⟨isortss, out, feR, cvRis, hIdx, hRec, hStream, hTables⟩ := checkBlockTail_inv htail
  have hpc : (p₀.complete p₁).toBlockShape = p₁ := rfl
  rw [hp, hpc] at hIdx hRec hStream hTables
  rw [hpc] at hCtors hNest hCls
  rw [hparams, htbl] at hRec
  -- formers
  obtain ⟨⟨sorts, hIR⟩, hP₁, _⟩ := checkBlockInds_inv hO hP hInds
  have hmem : p₁.members = p₀.members := by rw [hIR.head_sort]; rfl
  have hlen : q.cvTas.length = p₁.members.length := by rw [hmem]; exact hIR.len_eq
  -- constructors
  obtain ⟨hCR, hcclosed⟩ := checkBlockCtors_inv hO hP₁ hlen hCtors
  have hPC : P (consBlockCtors p₁.nP q.ctorsAs q.env₁) :=
    pred_consBlockCtors hO.pred p₁.nP q.ctorsAs q.env₁ hP₁ hcclosed
  -- the walk context
  obtain ⟨cvTa0, rest, hcv0, hopen, hce, hholes⟩ := blockNestCtx_inv hNest
  -- positivity
  obtain ⟨ctx', holes', hNest', _, hfind', hpl', hraw, hann, hroot, hst, _⟩ :=
    checkBlockPositivity_inv hO hP₁ hPos
  rw [hpc] at hNest'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (X.ok_inj (hNest.symm.trans hNest'))
  obtain ⟨hstS, hsubS, _, hseedsS⟩ := nestSeeds_inv hO hP₁ hfind' hpl' hst hSeeds
  -- index sorts
  have hIS := checkBlockIdxSorts_inv hO hP₁ hlen hIdx
  -- recursors
  obtain ⟨g, cvGs, hUR, _, _, hoclosed⟩ := uniformRecs_inv hO hP₁ hPC hCls hRec hStream
  -- tables
  have hPR : P (consBlockRecsT (consBlockCtors p₁.nP q.ctorsAs q.env₁).find?
      (·.constsResolve (consBlockCtors p₁.nP q.ctorsAs q.env₁)) p₁ 0 out
      (consBlockCtors p₁.nP q.ctorsAs q.env₁)) :=
    pred_consBlockRecsT hO.pred _ _ p₁ 0 out _ hPC hoclosed
  obtain ⟨hTR, hPT⟩ := checkBlockTables_inv (m := m) (X := X) hO.pred hTables
  -- the walk context's fields
  have hnames : ctx.names = p₁.memberNames := by rw [hce]; rfl
  have hlps : ctx.lps = p₁.lps := by rw [hce]; rfl
  have hhi0 : ctx.hiAt 0 = (posCtxOf ctx).hi := by simp [NestCtx.hiAt, PosCtxJ.hi, posCtxOf]
  have hposC : posCtxOf ctx = ⟨p₁.memberNames, p₁.nP, p₁.nIdxs, p₁.resSort⟩ := by
    rw [hce]; rfl
  rw [hce] at hholes hraw hann hstS
  have hkeysOk : ∀ M ∈ q.cls, M.member = none →
      let key := (Ix.Kernel.nestSeedOf (p₁.nestCtx ctx.params q.env₁.find?) holes M.ind M.lvls
        M.ds M.nPc).1
      (∀ d ∈ key.ds, d.bvarB = 0 ∧ d.fvarB ≤ (⟨p₁.memberNames, p₁.nP, p₁.nIdxs, p₁.resSort⟩ : PosCtxJ md).hi ∧
        d.memberFree p₁.memberNames = true) ∧
      ContKeyPayload J W q.env₁ ⟨p₁.memberNames, p₁.nP, p₁.nIdxs, p₁.resSort⟩
        (rootHoleImgs p₁.memberNames p₁.lps ctx.params) (· ∈ st.ctorNfs.toList) key := by
    intro M hM hnone
    have hmemS : Ix.Kernel.nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc ∈
        classSeeds ctx holes q.cls := by
      unfold classSeeds
      exact List.mem_filterMap.mpr ⟨M, hM, by simp [hnone]⟩
    obtain ⟨hds, hkmem⟩ := hseedsS _ hmemS
    have hcp := hstS.1 _ hkmem
    rw [hhi0, hposC, hnames] at hds
    rw [hce] at hds hcp
    exact ⟨hds, hcp⟩
  let w : DeclUniformWitness md := {
    p₀ := p₀
    env₁ := q.env₁
    cvTas := q.cvTas
    sorts := sorts
    p₁ := p₁
    ctorsAs := q.ctorsAs
    sortsss := q.sortsss
    singleCtorSub := q.singleCtorSub
    params := ctx.params
    holes := holes
    posCtx := ⟨p₁.memberNames, p₁.nP, p₁.nIdxs, p₁.resSort⟩
    isortss := isortss
    out := out
    kinds := q.kinds
    rd := q.rd
    Ms := q.cls
    auxList := q.auxList
    tbl := st.ctorNfs.toList
    g := g
    cvGs := cvGs
    cvRis := cvRis }
  refine ⟨⟨w, ?_⟩, hPT hPR⟩
  exact {
    parts_ok := hparts
    ctors_nodup := hcn
    members_nodup := hmn
    no_bool_true := hbt
    no_bool_false := hbf
    inds_ok := hIR
    ctors_ok := hCR
    params_ok := ⟨cvTa0, rest, hcv0, hopen⟩
    holes_ok := hholes
    nest_raw_ok := hraw
    nest_ann_ok := hann
    posCtx_eq := rfl
    ctors_pos := fun mi csA hcs ci cA hc => by
      obtain ⟨oc, tyC, sC, ords, dns, idx, hty, ras, hcr, hinf, hsr, hpt, hdm, hrm,
        absBms, xqAbs, absSorts, hbl, hop, hbfs⟩ :=
        hroot mi csA hcs ci cA hc
      have hsort : ctx.sort = p₁.resSort := by rw [hce]; rfl
      have hisProp : (Level.isEquiv p₁.resSort .zero == some true) = p₁.isProp := by
        rw [hIR.head_sort]; exact (BlockShape.withSort_isProp _ _).symm
      rw [hposC] at hinf hsr hpt hop hbfs
      rw [hsort, hisProp] at hbfs
      rw [hnames, hlps] at hcr hpt
      rw [hnames] at hdm hrm
      exact ⟨oc, tyC, sC, ords, dns, idx, hty, ras, hcr, hinf, hsr, hpt.monoTbl hsubS, hdm, hrm,
        absBms, xqAbs, absSorts, hbl, hop, hbfs⟩
    idxSorts_ok := hIS
    recs_ok := hUR
    tbl_ok := hstS.2
    keys_ok := hkeysOk
    tables_ok := hTR }

end Sound

end Ix.Kernel.BlockRun
