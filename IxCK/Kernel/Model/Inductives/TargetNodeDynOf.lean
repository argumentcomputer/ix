module

public import IxCK.Kernel.Model.Inductives.TargetNodeAdm
public import IxCK.Kernel.Model.Inductives.TargetNodeSem
import IxCK.Kernel.Model.Inductives.TargetNodeDyn
import IxCK.Kernel.Model.Inductives.ContSem
import IxCK.Kernel.Model.Inductives.ContFrame
import IxCK.Kernel.Model.Inductives.PosDerivMono
import IxCK.Kernel.Verify.Inductives.NestContInv
import IxCK.Kernel.Model.Inductives.BlockHoleGrade
import IxCK.Kernel.Verify.Level
import IxCK.Kernel.Model.Inductives.StructRecKit
import IxCK.Kernel.Model.Inductives.ContLeaf
import IxCK.Kernel.Model.Inductives.SumKit
import IxCK.Kernel.Model.Inductives.LfpCover
import IxCK.Kernel.Verify.Inductives.PositivityInv
import IxCK.Kernel.Verify.Inductives.PosAnn
import IxCK.Kernel.Model.Annot.LfpFormer
import IxCK.Kernel.Model.Inductives.TargetCallEntry

public section

/-!
# The node presentation's dynamic part: `hAdm`, `top`, `trans`

At the admissible frames `nodeAdm` (`TargetNodeAdm.lean`):

* `hAdm` — an admissible frame satisfies the node's parameter telescope
  (K.52, `nodeKeyFit`) and reads the true frame's index sets (N2: the
  valuations agree off the holes, `grp_idx_eq`);
* `top` — the TRUE valuation (the holes' constants) is admissible once the
  shallower nodes' true elements satisfy `G`: a constant applied at full
  arity at its owner's parameters is the owner's true carrier (`leaf`);
* `trans` — an admissible valuation is below the true one along a hole
  relation once `G`'s elements are true, so the frame's monotonicity
  (`FrameMono`, `posD_mono` at the node's derivation) moves a fit to the
  true frame (`trans_of_frameConcl`).

Node `0` (the block) is visited at its true frame only (`lfp_trans_self`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel (NestCtorNf)

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantInfo ConstantVal IndCaps CheckM NestCtx NestHole
  BlockParts BlockShape fueledOps PosTree PosNodeOk PosD)

universe w

variable {V : Type w} [SetTheory V] {μ : Ix.Kernel.CheckMode}

/-! ## Readings -/

/-! ## The true valuation -/

section True

variable {envC : (Env md)} (mpC : EnvModelM V μ envC) (ctx : (NestCtx md)) (ψ : LevelParam → Nat) (ρ : Nat → V)
  (xs : List V)

/-- **The true valuation of a stack grown by holes on top**: the new
holes' read-backs' values consed on the old stack's. -/
theorem trueVal_append (hs prog : List (NestHole md)) :
    trueVal mpC ctx ψ ρ xs (hs ++ prog)
      = consList (((List.range hs.length).map fun j =>
          (denoteMeta mpC.base2.acval envC ψ xs.length
            (nodeImg ctx (hs ++ prog) (ctx.hiAt prog.length + j))).getD .prf).map
            (interp V (consList xs ρ))) (trueVal mpC ctx ψ ρ xs prog) := by
  unfold trueVal nodeTrueVal nodeHv
  rw [← consList_append, List.append_assoc, ← List.map_append]
  congr 3
  have hl : ctx.hiAt (hs ++ prog).length - ctx.nP
      = (ctx.hiAt prog.length - ctx.nP) + hs.length := by
    simp only [NestCtx.hiAt, List.length_append]; omega
  rw [hl, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [nodeImg_suffix ctx hs prog (by simp only [NestCtx.hiAt] at hi' ⊢; omega)]
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [show ctx.nP + (ctx.hiAt prog.length - ctx.nP + j) = ctx.hiAt prog.length + j by
      simp only [NestCtx.hiAt]; omega]

end True

/-! ## The context, bundled -/

/-- **What the dynamic part reads** (`nestedClassNodes`' node context,
bundled): the constructors' model `mpC` covered and recording the block;
the formers' model `mk` covering the walk's context, its blocks among
`mpC`'s (and `mpC`'s the block's or `mk`'s), its readings `mpC`'s; the
list's nodes, owned, closed under kids and parents, read in their stack
contexts; the class tie's node facts; the walk's context the block's. The
nodes are derived at the operations `O`. -/
structure DynCtxAt (O : RulesOps md) {envI envC : (Env md)} (mk : EnvModelM V μ envI)
    (mpC : EnvModelM V μ envC)
    (ctx : (NestCtx md)) (R : NestCtorNf md → Prop) (d : BlockData md V) (ns : List (PosTree md)) : Prop where
  hcovC : LfpCover mpC []
  hd0 : d.toLfp ∈ mpC.lfpBlocks
  hcov : ContCover mk ctx
  hsub : ∀ D ∈ mk.lfpBlocks, D ∈ mpC.lfpBlocks
  hag : ∀ n, (envI.find? n).isSome = true → mpC.base2.acval n = mk.base2.acval n
  hsubC : ∀ D ∈ mpC.lfpBlocks, D = d.toLfp ∨ D ∈ mk.lfpBlocks
  htr : ∀ (ψ : LevelParam → Nat) (dd : Nat) (e : (Expr md)) {ea : AnnotTerm},
    denoteMeta mk.base2.acval envI ψ dd e = some ea → denoteMeta mpC.base2.acval envC ψ dd e = some ea
  henvC : ∃ (nP : Nat) (ctorsAs : List (List ((ConstantVal md) × Nat))),
    envC = Ix.Kernel.consBlockCtors nP ctorsAs envI
  hok : ∀ t ∈ ns, PosNodeOk (Ix.Kernel.opsJ O.ops) envI ctx R t
  hkids : ∀ t ∈ ns, ∀ k ∈ t.kids, k ∈ ns
  hpar : ∀ t ∈ ns, t.occ ≠ [] → ∃ p ∈ ns, t ∈ p.kids
  hsem : ∀ t ∈ ns, ∀ ψ, NodeSemAt mk.base2 ψ ctx (d.holeCtx ψ).reverse t
  hF : NodeListFacts mpC ctx ns
  hnP : ctx.nP = d.nP
  /-- the canonical parameters: the variables `0 ..< nP`, closed below -/
  hparF : ctx.params.length = ctx.nP ∧ ∀ (i : Nat) (x : (Expr md)), ctx.params[i]? = some x →
    ∃ ty, x = .fvar i ty
  hparS : ∀ x ∈ ctx.params, Ix.Kernel.ScB ctx.nP x
  hnames : ctx.names = d.toLfp.names
  hΔ0 : ∀ ψ, ((d.holeCtx ψ).reverse).length = ctx.hiAt 0
  hlpsM : ∀ n ∈ ctx.names, ∃ cv caps, envI.find? n = some (.indInfo cv caps) ∧
    cv.levelParams = ctx.lps
  hformers : ∃ (cvTas : List (ConstantVal md)) (p : (BlockShape md)) (isRec : Bool),
    BlockNamesOk (V := V) d cvTas ∧
    ∀ (c : Nat) (cvTb : (ConstantVal md)), cvTas[c]? = some cvTb →
      envI.find? cvTb.name = some (.indInfo cvTb (Ix.Kernel.blockCapsAt p c isRec)) ∧
      FormerData mk.base2 cvTb (d.nP + d.nIdxAt c) d.resSort (d.ppsM c) ∧
      ∃ bs s, cvTb.type.stripPis (d.nP + d.nIdxAt c) = some (bs, .sort s)

/-- **What the dynamic part reads**, its nodes derived at the kernel's fueled runs. -/
abbrev DynCtx (F : Nat) {envI envC : (Env md)} (mk : EnvModelM V μ envI) (mpC : EnvModelM V μ envC)
    (ctx : (NestCtx md)) (R : NestCtorNf md → Prop) (d : BlockData md V) (ns : List (PosTree md)) : Prop :=
  DynCtxAt (runOps F) mk mpC ctx R d ns

/-! ## A listed node's recorded block -/

/-- **A derived frame's group, its constructors and its walk**
(`PosD.frame`, inverted). -/
theorem posD_frame_full {J : Judgements md} {R : NestCtorNf md → Prop} {env : (Env md)} {ctx : (NestCtx md)}
    {prog : List (NestHole md)} {us : List Level} {ds : List (Expr md)} {grp : List (Key md × (Expr md))}
    {ts : List (PosTree md)} (h : PosD J env ctx R (.frame prog us ds grp) ts) :
    (grp.map (·.1)).Nodup ∧
    grp.map (·.1) = (grp.headD default).1 :: Ix.Kernel.nestFrameMates ctx (grp.headD default).1 ∧
    ∃ ctors, Ix.Kernel.groupCtors ctx ds.length (grp.map (·.1)) = some ctors ∧
      PosD J env ctx R (.ctors ((Ix.Kernel.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
        (Ix.Kernel.grpHoles (ctx.hiAt prog.length) grp) ctors) ts := by
  cases h with
  | frame _ _ _ hnd _ _ hgrp hctors _ hwalk => exact ⟨hnd, hgrp, _, hctors, hwalk⟩

/-- **A listed node's recorded block** (`nlDb` at the node): the block
`lfpSel` selects for the key's container is the formers' model's, as wide
as its members, every member in the frame's group (N2), the group's
head one of them, all at the head's level parameters (distinct), the
key's parameters its parameter count, the group well formed. -/
theorem dyn_nodeBlock {R : NestCtorNf md → Prop} {O : RulesOps md} {envI envC : (Env md)}
    {mk : EnvModelM V μ envI}
    {mpC : EnvModelM V μ envC} {ctx : (NestCtx md)} {d : BlockData md V} {ns : List (PosTree md)}
    (H : DynCtxAt O mk mpC ctx R d ns) {t : (PosTree md)} (ht : t ∈ ns) :
    lfpSel mpC d.toLfp t.key.cname ∈ mk.lfpBlocks ∧
    (lfpSel mpC d.toLfp t.key.cname).N = (lfpSel mpC d.toLfp t.key.cname).k ∧
    (lfpSel mpC d.toLfp t.key.cname).names.Nodup ∧
    (lfpSel mpC d.toLfp t.key.cname).names.length = (lfpSel mpC d.toLfp t.key.cname).k ∧
    (∀ c, c < (lfpSel mpC d.toLfp t.key.cname).k → InGrp (lfpSel mpC d.toLfp t.key.cname) t.grp c) ∧
    ∃ mm, mm < (lfpSel mpC d.toLfp t.key.cname).k ∧
      (lfpSel mpC d.toLfp t.key.cname).member mm = (t.grp.headD default).1 ∧
    ∃ cv caps, envI.find? ((lfpSel mpC d.toLfp t.key.cname).member mm) = some (.indInfo cv caps) ∧
      (∀ mm', mm' < (lfpSel mpC d.toLfp t.key.cname).k → ∃ cv' caps',
        envI.find? ((lfpSel mpC d.toLfp t.key.cname).member mm') = some (.indInfo cv' caps') ∧
        cv'.levelParams = cv.levelParams) ∧
      lpsOf envC t.key.cname = cv.levelParams ∧ cv.levelParams.Nodup ∧
      t.key.lvls.length = cv.levelParams.length ∧
      (∀ ψ', ((lfpSel mpC d.toLfp t.key.cname).params ψ').length = t.key.ds.length) ∧
      ((∃ nP' L, Ix.Kernel.nestContainer ctx ((lfpSel mpC d.toLfp t.key.cname).member mm)
          = some (nP', L) ∧ L ≠ []) ∨ cv.levelParams.Nodup) ∧
      GrpWf ctx (lfpSel mpC d.toLfp t.key.cname) (ctx.hiAt t.anc.length) t.key.lvls t.key.ds
        t.grp := by
  have hok := H.hok t ht
  obtain ⟨hne, ⟨hnm, hquot⟩, ⟨L, hq⟩, hinst, hblk⟩ := posD_frame_inv hok.1
  obtain ⟨hnd, hgrp, ctors, hctors, hwalk⟩ := posD_frame_full hok.1
  -- the head and the key's container lie in one block of `mk`
  have hheadG : (t.grp.headD default).1 ∈ t.grp.map (·.1) := by
    obtain ⟨p₀, ps, hp⟩ := List.exists_cons_of_ne_nil hne
    rw [hp]; simp
  obtain ⟨D'', hD'', hC'', hH''⟩ := posNodeOk_blk H.hcov hok _ hheadG
  have hD''C := H.hsub D'' hD''
  obtain ⟨i, hi, hiC⟩ := exists_member_of_mem_names (lfp_namesLen mk hD'') hC''
  obtain ⟨cvC, capsC, hfC⟩ := LfpCover.member_find (mp := mpC) hD''C hi
  rw [hiC] at hfC
  obtain ⟨hDC, hDnames, hCD⟩ := lfpSel_spec H.hcovC d.toLfp hD''C hC'' hfC
  have hD''n := lfp_names_all H.hcovC hD''C hC'' hfC
  generalize hDdef : lfpSel mpC d.toLfp t.key.cname = D at *
  have hnames : D.names = D''.names := by rw [hDnames, hD''n]
  -- `D` is not the block itself: its head is no member
  have hD : D ∈ mk.lfpBlocks := by
    rcases H.hsubC D hDC with rfl | hD
    · exfalso
      have : (t.grp.headD default).1 ∈ ctx.names := by rw [H.hnames, hnames]; exact hH''
      rw [← List.contains_iff_mem] at this
      rw [hnm] at this
      exact Bool.false_ne_true this
    · exact hD
  have hkN := lfp_namesLen mk hD
  have hblkD := H.hcov.block D hD
  obtain ⟨mm, hmm, hmmH⟩ := exists_member_of_mem_names hkN (by rw [hnames]; exact hH'')
  -- the head's former
  obtain ⟨cv, caps, hfc⟩ := nestContainer_find hq
  rw [H.hcov.find] at hfc
  rw [← hmmH] at hfc hq
  obtain ⟨lps, hlps, hlenP0, hcvl, hnL⟩ := contBlock_facts mk H.hcov hD hmm hfc hq
  subst hcvl
  have hndl : cv.levelParams.Nodup :=
    frame_lps_nodup mk H.hcov hD hmm hlps (by rw [hmmH]; exact hheadG) hctors
      (posD_ctors_nodup hwalk) (hnL.imp (fun ⟨L', hL', hne'⟩ => ⟨_, L', hL', hne'⟩) id)
  -- the group's names are the block's (N2)
  have hall : Ix.Kernel.nestBlockOf ctx ((t.grp.headD default).1) = D.names := by
    unfold Ix.Kernel.nestBlockOf
    rw [← hmmH, H.hcov.find, hfc]
    exact hblkD.all mm hmm cv caps hfc
  have hgrpN : ∀ n ∈ t.grp.map (·.1), n ∈ D.names := by
    intro n hn
    rw [hgrp] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · rw [← hmmH]; exact getD_mem _ (by rw [hkN]; exact hmm)
    · unfold Ix.Kernel.nestFrameMates at hn
      rw [hall] at hn
      exact List.mem_eraseDups.mp (List.mem_filter.mp hn).1
  -- the key's levels: at the head's count (K.51)
  obtain ⟨p₀, ps, hp⟩ := List.exists_cons_of_ne_nil hne
  have hp₀ : p₀ ∈ t.grp := by rw [hp]; exact List.mem_cons_self
  have hp₀H : p₀.1 = (t.grp.headD default).1 := by rw [hp]; rfl
  obtain ⟨nI, hnI⟩ := hinst p₀ hp₀
  obtain ⟨cvI, capsI, hfI, hul⟩ := hnI.lvls
  rw [H.hcov.find, hp₀H, ← hmmH, hfc] at hfI
  obtain ⟨rfl, rfl⟩ : cv = cvI ∧ caps = capsI := by simpa using hfI
  -- the key's container's level parameters, at the constructors' environment
  obtain ⟨nPc, ctorsAs, henvC⟩ := H.henvC
  have hlpsC := posNodeOk_lps H.hcov H.hsub henvC hok _ hheadG
  obtain ⟨lps', hl'⟩ := blk_lps_envC H.hcov H.hsub henvC hD
  obtain ⟨cv', caps', hfC', hfI', hcl'⟩ := hl' mm hmm
  rw [hfc] at hfI'
  obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hfI'
  refine ⟨hD, H.hcovC.wid D hDC, hblkD.nodup, hkN, fun c hc => ⟨hc, ?_⟩, mm, hmm, hmmH, cv, caps,
    hfc, hlps, ?_, hndl, hul, fun ψ' => hlenP0 ψ',
    hnL.imp (fun ⟨L', hL', hne'⟩ => ⟨_, L', hL', hne'⟩) id,
    (frame_grpOk mk H.hcov hne hnd hinst hgrp hD hmm hmmH hlps).2⟩
  · -- every member is in the group
    have hmem : D.member c ∈ D.names := getD_mem _ (by rw [hkN]; exact hc)
    rw [List.contains_iff_mem, hgrp]
    by_cases hc0 : D.member c = (t.grp.headD default).1
    · rw [hc0]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      unfold Ix.Kernel.nestFrameMates
      rw [hall]
      exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hmem, by simpa using hc0⟩
  · rw [hlpsC]
    unfold lpsOf
    rw [← hmmH, hfC']
    rfl

/-! ## The true valuation's holes -/

section Pos

variable {envC : (Env md)} (mpC : EnvModelM V μ envC) (ctx : (NestCtx md)) (ψ : LevelParam → Nat) (ρ : Nat → V)
  (xs : List V)

theorem trueVal_pos (prog : List (NestHole md)) {k : Nat} (hk : k < ctx.names.length + prog.length)
    (hxs : ctx.nP ≤ xs.length) :
    trueVal mpC ctx ψ ρ xs prog (ctx.hiAt prog.length - 1 - (ctx.nP + k))
      = interp V (consList xs ρ) ((denoteMeta mpC.base2.acval envC ψ xs.length
          (nodeImg ctx prog (ctx.nP + k))).getD .prf) := by
  unfold trueVal nodeTrueVal
  have hlv : (nodeHv mpC.base2.acval envC ctx ψ prog xs.length).length
      = ctx.names.length + prog.length := by
    simp only [nodeHv, List.length_map, List.length_range, NestCtx.hiAt]; omega
  have hlen : (xs.take ctx.nP ++ (nodeHv mpC.base2.acval envC ctx ψ prog xs.length).map
      (interp V (consList xs ρ))).length = ctx.hiAt prog.length := by
    rw [List.length_append, List.length_take, List.length_map, hlv]
    simp only [Ix.Kernel.NestCtx.hiAt]; omega
  rw [consList_apply_lt _ _ _ (by rw [hlen]; simp only [Ix.Kernel.NestCtx.hiAt]; omega), hlen,
    show ctx.hiAt prog.length - 1 - (ctx.hiAt prog.length - 1 - (ctx.nP + k)) = ctx.nP + k by
      simp only [Ix.Kernel.NestCtx.hiAt]; omega,
    List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
    show ctx.nP + k - min ctx.nP xs.length = k by omega, List.getElem?_map]
  unfold nodeHv
  rw [List.getElem?_map, List.getElem?_range (by simp only [NestCtx.hiAt]; omega)]
  simp

/-- **A member hole's read-back, read at the prefix**: the member applied to
the block's parameters (the prefix's). -/
theorem memberImg_val (hpar : ctx.params.length = ctx.nP ∧ ∀ (i : Nat) (x : (Expr md)),
      ctx.params[i]? = some x → ∃ ty, x = .fvar i ty)
    (hxs : ctx.nP ≤ xs.length) (prog : List (NestHole md)) {t : Nat} (ht : t < ctx.names.length)
    (hc : denoteMeta mpC.base2.acval envC ψ xs.length
      (.const (ctx.names[t]'ht) (ctx.lps.map Level.param))
        = some (mpC.base2.acval (ctx.names[t]'ht) ψ)) :
    interp V (consList xs ρ) ((denoteMeta mpC.base2.acval envC ψ xs.length
        (nodeImg ctx prog (ctx.nP + t))).getD .prf)
      = (xs.take ctx.nP).foldl app (interp V ρ (mpC.base2.acval (ctx.names[t]'ht) ψ)) := by
  have himg : nodeImg ctx prog (ctx.nP + t)
      = Expr.mkAppN (.const (ctx.names[t]'ht) (ctx.lps.map Level.param)) ctx.params := by
    unfold nodeImg
    rw [if_neg (by omega)]
    have := Ix.Kernel.nestHoleImg_suffix (ctx := ctx) prog [] (v := ctx.nP + t)
      (by simp only [NestCtx.hiAt, List.length_nil]; omega)
    rw [List.append_nil] at this
    rw [this]
    simp only [Ix.Kernel.nestHoleImg]
    rw [if_pos ⟨by omega, by simp only [NestCtx.hiAt]; omega⟩,
      show ctx.nP + t - ctx.nP = t by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht, Option.getD_some]
    rfl
  have hsp := denoteMetaSpine_fvars (acval := mpC.base2.acval) (env := envC) (φ := ψ)
    xs.length ctx.params 0 (fun i x hx => by simpa using hpar.2 i x hx)
  rw [himg, denoteMeta_mkAppN hsp hc, Option.getD_some, interp_mkAppN_foldl,
    acval_interp_closedC mpC.base2 _ ψ _ ρ, List.map_map]
  congr 1
  rw [hpar.1]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_take,
    Nat.zero_add]
  rw [interp_bvar, consList_getD_of_lt _ _ _ (by simp at h1; omega),
    show xs.length - 1 - (xs.length - 1 - i) = i by simp at h1; omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega), Option.getD_some]

/-- **A member hole of the true valuation** holds the member applied to the
block's parameters (the prefix's). -/
theorem trueVal_member (hpar : ctx.params.length = ctx.nP ∧ ∀ (i : Nat) (x : (Expr md)),
      ctx.params[i]? = some x → ∃ ty, x = .fvar i ty)
    (hxs : ctx.nP ≤ xs.length) (prog : List (NestHole md)) {t : Nat} (ht : t < ctx.names.length)
    (hc : denoteMeta mpC.base2.acval envC ψ xs.length
      (.const (ctx.names[t]'ht) (ctx.lps.map Level.param))
        = some (mpC.base2.acval (ctx.names[t]'ht) ψ)) :
    trueVal mpC ctx ψ ρ xs prog (ctx.hiAt prog.length - 1 - (ctx.nP + t))
      = (xs.take ctx.nP).foldl app (interp V ρ (mpC.base2.acval (ctx.names[t]'ht) ψ)) := by
  rw [trueVal_pos mpC ctx ψ ρ xs prog (by omega) hxs]
  exact memberImg_val mpC ctx ψ ρ xs hpar hxs prog ht hc

end Pos

/-! ## Owners -/

/-- **Every hole of a listed node's stack has a listed OWNER above it**,
whose group and frames are a suffix of the stack. -/
theorem dyn_owner {R : NestCtorNf md → Prop} {O : RulesOps md} {envI envC : (Env md)}
    {mk : EnvModelM V μ envI}
    {mpC : EnvModelM V μ envC} {ctx : (NestCtx md)} {d : BlockData md V} {ns : List (PosTree md)}
    (H : DynCtxAt O mk mpC ctx R d ns) :
    ∀ (n : Nat) (t : (PosTree md)), t ∈ ns → nlDd ns - t.height ≤ n → ∀ hk ∈ t.anc,
      ∃ u ∈ ns, t.height < u.height ∧
        hk ∈ Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp ∧
        ∃ X, t.anc = X ++ (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length)
          u.grp).reverse ++ u.anc
  | 0, t, ht, hn, hk, hkm => by
    have := height_le_nlDd ht
    have := PosTree.height_pos t
    omega
  | n + 1, t, ht, hn, hk, hkm => by
    obtain ⟨-, -, -, -, -, hanc⟩ := H.hok t ht
    rcases hanc with ⟨hao, -⟩ | ⟨han, -⟩
    · have hne : t.occ ≠ [] := by
        intro h; rw [hao, h] at hkm; exact nomatch hkm
      obtain ⟨p, hp, htp⟩ := H.hpar t ht hne
      have hocc := (H.hok p hp).2.2.1 t htp
      have hlt := PosTree.height_kid htp
      rw [hao, hocc, List.mem_append, List.mem_reverse] at hkm
      rcases hkm with hkm | hkm
      · exact ⟨p, hp, hlt, hkm, [], by rw [hao, hocc, List.nil_append]⟩
      · have hpd := height_le_nlDd hp
        obtain ⟨u, hu, hlt', hmem, X, hX⟩ := dyn_owner H n p hp (by omega) hk hkm
        refine ⟨u, hu, Nat.lt_trans hlt hlt', hmem,
          (Ix.Kernel.grpNews p.key.lvls p.key.ds (ctx.hiAt p.anc.length) p.grp).reverse ++ X, ?_⟩
        rw [hao, hocc, hX]
        simp only [List.append_assoc]
    · rw [han] at hkm; exact nomatch hkm

/-! ## A listed node's true frame -/

section Frames

variable {O : RulesOps md} {envI envC : (Env md)} {mk : EnvModelM V μ envI} {mpC : EnvModelM V μ envC}
  {ctx : (NestCtx md)} {d : BlockData md V} {ns : List (PosTree md)}

/-- A listed node's key is read where its frame is derived: `nodeDsaI`. -/
theorem dyn_dsaI {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) {t : (PosTree md)} (ht : t ∈ ns) (ψ : LevelParam → Nat) :
    DenoteMetaSpine mk.base2.acval envI ψ (ctx.hiAt t.anc.length) t.key.ds (nodeDsaI mk ctx ψ t) := by
  obtain ⟨dsa, hdsa⟩ := (H.hsem t ht ψ).1
  rw [nodeDsaI, DenoteMetaSpine.getD_eq hdsa]
  exact hdsa

/-- **A listed node's TRUE frame** (`nlFr`) is its key read where its frame
is derived (`nodeDsaI`, the formers' model) at the true valuation of those
frames. -/
theorem dyn_nlFr {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) {b : Nat} (hb : b ≠ 0)
    (ht : ns.getD (b - 1) default ∈ ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V) :
    nlFr mpC ctx d ns ψ ρ xs b
      = keyFrame (nodeDsaI mk ctx ψ (ns.getD (b - 1) default))
          (ctx.hiAt (ns.getD (b - 1) default).anc.length)
          (trueVal mpC ctx ψ ρ xs (ns.getD (b - 1) default).anc) := by
  unfold nlFr
  rw [if_neg hb]
  generalize ns.getD (b - 1) default = t at ht ⊢
  obtain ⟨dsa, hdsa⟩ := (H.hsem t ht ψ).1
  have hI : nodeDsaI mk ctx ψ t = dsa := by rw [nodeDsaI, DenoteMetaSpine.getD_eq hdsa]
  rw [hI]
  unfold nodeFr
  obtain ⟨-, -, -, -, -, hanc⟩ := H.hok t ht
  rcases hanc with ⟨hao, -⟩ | ⟨han, hds⟩
  · rw [hao] at hdsa ⊢
    rw [DenoteMetaSpine.getD_eq (DenoteMetaSpine.transport (fun e _ he => H.htr ψ _ e he) hdsa)]
    rfl
  · rw [han] at hdsa ⊢
    have hlift := DenoteMetaSpine.lift (m := mk.base2) (φ := ψ) (h := ctx.hiAt 0)
      (D := ctx.hiAt t.occ.length) (by simp only [NestCtx.hiAt]; omega) (fun x hx => (hds x hx).2)
      hdsa
    rw [DenoteMetaSpine.getD_eq (DenoteMetaSpine.transport (fun e _ he => H.htr ψ _ e he) hlift)]
    have htv : nodeTrueVal ctx.nP (nodeHv mpC.base2.acval envC ctx ψ t.occ xs.length) xs ρ
        = trueVal mpC ctx ψ ρ xs (t.occ ++ []) := by rw [List.append_nil]; rfl
    rw [htv, trueVal_append]
    generalize hvs : (List.map (interp V (consList xs ρ)) (List.map (fun j =>
      (denoteMeta mpC.base2.acval envC ψ xs.length
        (nodeImg ctx (t.occ ++ []) (ctx.hiAt ([] : List (NestHole md)).length + j))).getD .prf)
        (List.range t.occ.length))) = vs
    have hvl : vs.length = t.occ.length := by rw [← hvs]; simp
    have e1 : ctx.hiAt t.occ.length - ctx.hiAt 0 = vs.length := by
      rw [hvl]; simp only [NestCtx.hiAt]; omega
    have e2 : ctx.hiAt t.occ.length = ctx.hiAt 0 + vs.length := by
      rw [hvl]; simp only [NestCtx.hiAt]; omega
    rw [e1, e2, keyFrame_lift]
    rfl

/-- **`hAdm`**: an admissible frame satisfies the node's parameter
telescope (node `0`: the prefix's parameters fit; a derived node: K.52,
`nodeKeyFit`) and reads the true frame's index sets below the width (N2:
the valuations agree off the holes, `grp_idx_eq`, every member in the
frame's group). -/
theorem dyn_hAdm {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V)
    (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (par : Nat → Nat) :
    ∀ b, b < ns.length + 1 → ∀ G ρ', nodeAdm mk mpC ctx d ns ψ ρ xs par b G ρ' →
      Sat V ((nlDb mpC d ns b).params (nlψ envC ns ψ b)).reverse ρ' ∧
      ∀ c, c < (nlDb mpC d ns b).N → (nlDb mpC d ns b).idx (nlψ envC ns ψ b) ρ' c
        = (nlDb mpC d ns b).idx (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b) c := by
  intro b hb G ρ' hadm
  by_cases hb0 : b = 0
  · subst hb0
    unfold nodeAdm at hadm
    rw [if_pos rfl] at hadm
    subst hadm
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [nlDb, nlψ, nlFr, if_true]
    have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hparams
    rw [List.append_nil] at this
    exact this
  · have ht := getD_mem_of_lt (ns := ns) (b := b) (by omega) (by omega)
    unfold nodeAdm at hadm
    rw [if_neg hb0] at hadm
    obtain ⟨σ, hσ, rfl⟩ := hadm
    rw [dyn_nlFr H hb0 ht ψ ρ xs,
      show nlDb mpC d ns b = lfpSel mpC d.toLfp (ns.getD (b - 1) default).key.cname by
        unfold nlDb; rw [if_neg hb0],
      show nlψ envC ns ψ b = nodeψ envC ψ (ns.getD (b - 1) default) by
        unfold nlψ; rw [if_neg hb0]]
    generalize ns.getD (b - 1) default = t at ht hσ ⊢
    obtain ⟨hD, hwid, hnN, hkN, hall, mm, hmm, hmmH, cv, caps, hfc, hlps, hlpsOf, hndl, hul, hlenP,
      -, hg⟩ := dyn_nodeBlock H ht
    have hψ : nodeψ envC ψ t = Level.substFn ψ cv.levelParams t.key.lvls := by
      unfold nodeψ; rw [hlpsOf]
    rw [hψ]
    have hws := posNodeOk_dsAnc (H.hok t ht)
    have hdsa := dyn_dsaI H ht ψ
    refine ⟨nodeKeyFitO mk (H.hΔ0 ψ) (H.hok t ht) (H.hsem t ht ψ) hD hmm hmmH hfc (hlenP _).symm
      hdsa σ hσ.sat, fun c hc => ?_⟩
    rw [hwid] at hc
    exact grp_idx_eq mk hD hnN hkN H.hcov.find hlps hndl hul hws hdsa (hlenP _) hg (hall c hc)
      hσ.agree

/-- **A frame hole of the true valuation** (the `i`-th of a stack whose
suffix below it ends in its owner `o`'s frames) holds its owner's hole
value at the owner's true frame and carrier: its read-back is its container
applied to the owner's key read back, which reads as the key at the owner's
true valuation (`readback_spine`), and a recorded former applied to its
block's parameters is its hole value at the carrier (`former_app_eq`, the
key fitting by K.52). -/
theorem trueVal_frameVal {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V)
    (xs : List V) (hxs : ctx.nP ≤ xs.length) {o : (PosTree md)} (ho : o ∈ ns)
    (hsat : Sat V (stackCtx mk.base2 ψ ctx o.anc (d.holeCtx ψ).reverse)
      (trueVal mpC ctx ψ ρ xs o.anc))
    {prog : List (NestHole md)} {i : Nat} {hk : (NestHole md)} (hi : prog.reverse[i]? = some hk)
    (hsuf : ∃ Y, prog.drop (prog.length - i) = Y ++ o.anc)
    (hkm : hk ∈ Ix.Kernel.grpNews o.key.lvls o.key.ds (ctx.hiAt o.anc.length) o.grp) :
    trueVal mpC ctx ψ ρ xs prog (ctx.hiAt prog.length - 1 - (ctx.hiAt 0 + i))
      = (lfpSel mpC d.toLfp o.key.cname).holeVal (nodeψ envC ψ o)
          (keyFrame (nodeDsaI mk ctx ψ o) (ctx.hiAt o.anc.length) (trueVal mpC ctx ψ ρ xs o.anc))
          ((lfpSel mpC d.toLfp o.key.cname).carrier (nodeψ envC ψ o)
            (keyFrame (nodeDsaI mk ctx ψ o) (ctx.hiAt o.anc.length)
              (trueVal mpC ctx ψ ρ xs o.anc)))
          ((lfpSel mpC d.toLfp o.key.cname).names.idxOf hk.key.cname) := by
  have hil : i < prog.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
  obtain ⟨hD, -, hnN, hkN, -, mm, hmm, hmmH, cv, caps, hfc, hlps, hlpsOf, -, hul, hlenP, -, hg⟩ :=
    dyn_nodeBlock H ho
  generalize lfpSel mpC d.toLfp o.key.cname = D at *
  have hψ : nodeψ envC ψ o = Level.substFn ψ cv.levelParams o.key.lvls := by
    unfold nodeψ; rw [hlpsOf]
  rw [hψ]
  -- the hole's member
  simp only [Ix.Kernel.grpNews, List.mem_map] at hkm
  obtain ⟨p, hp, rfl⟩ := hkm
  obtain ⟨mm', hmm', hpm⟩ := (hg.2.2 p hp).1
  simp only
  rw [hpm, idxOf_member hnN hkN hmm']
  obtain ⟨cv', caps', hf', hl'⟩ := hlps mm' hmm'
  -- its position and read-back
  have e : ctx.hiAt 0 + i = ctx.nP + (ctx.names.length + i) := by
    simp only [NestCtx.hiAt]; omega
  rw [e, trueVal_pos mpC ctx ψ ρ xs prog (by omega) hxs]
  have himg : nodeImg ctx prog (ctx.nP + (ctx.names.length + i))
      = Expr.mkAppN (.const (D.member mm') o.key.lvls) (o.key.ds.map (nodeRb ctx o.anc)) := by
    unfold nodeImg
    rw [if_neg (by omega)]
    have hfi := Ix.Kernel.nestHoleImg_frame (ctx := ctx) hi
    rw [show ctx.hiAt i = ctx.nP + (ctx.names.length + i) by simp only [NestCtx.hiAt]; omega]
      at hfi
    rw [hfi, Option.getD_some]
    simp only
    rw [hpm]
    obtain ⟨Y, hY⟩ := hsuf
    rw [hY]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    unfold nodeRb
    exact replaceFVars_congr_below (fun v hv => Ix.Kernel.nestHoleImg_suffix Y o.anc hv) x
      (posNodeOk_dsAnc (H.hok o ho) x hx).1.fvarsBelow
  -- the read-back key, read
  have hrd : NodeHolesRead mpC.base2.acval envC ctx o.anc := by
    have h := H.hF.read o ho
    obtain ⟨-, -, -, -, -, hanc⟩ := H.hok o ho
    rcases hanc with ⟨hao, -⟩ | ⟨han, -⟩
    · rwa [hao]
    · rw [han]
      have h' : NodeHolesRead mpC.base2.acval envC ctx (o.occ ++ []) := by
        rwa [List.append_nil]
      exact h'.suffix
  obtain ⟨dsa, hdsa⟩ := (H.hsem o ho ψ).1
  have hdsaC := DenoteMetaSpine.transport (fun e _ he => H.htr ψ _ e he) hdsa
  obtain ⟨ebs, hebs, hmap⟩ := readback_spine mpC.base2 (hrd.hs ψ hxs) (consList xs ρ)
    (fun x hx => (posNodeOk_dsAnc (H.hok o ho) x hx).1) hdsaC
  have hlen' : o.key.lvls.length = cv'.levelParams.length := by rw [hl', hul]
  have hc := H.htr ψ xs.length _ (denoteMeta_const (acval := mk.base2.acval) (φ := ψ)
    (d := xs.length) hf' hlen')
  rw [himg, denoteMeta_mkAppN hebs hc, Option.getD_some, interp_mkAppN_foldl, hmap,
    substE_nodeImgX_trueVal mpC.base2 ψ ρ hxs]
  have hI : nodeDsaI mk ctx ψ o = dsa := by rw [nodeDsaI, DenoteMetaSpine.getD_eq hdsa]
  rw [hI]
  -- the recorded former at its block's parameters is the hole value
  have hkey := nodeKeyFitO mk (H.hΔ0 ψ) (H.hok o ho) (H.hsem o ho ψ) hD hmm hmmH hfc
    (hlenP _).symm hdsa _ hsat
  have hfe := former_app_eq mpC (H.hsub D hD) hmm' hkey (consList xs ρ)
  have hdl : (D.params (Level.substFn ψ cv.levelParams o.key.lvls)).length
      = (dsa.map (interp V (trueVal mpC ctx ψ ρ xs o.anc))).length := by
    rw [List.length_map, hlenP, DenoteMetaSpine.length_eq hdsa]
  rw [hdl] at hfe
  unfold keyFrame at hfe
  rw [frameIdx_consList'] at hfe
  unfold keyFrame
  rw [← hfe, show (ConstantInfo.indInfo cv' caps').toConstantVal = cv' from rfl, hl',
    ← H.hag _ (by rw [hf']; rfl)]
  rfl

/-- **The true valuation satisfies the stack context** at every listed
node's frames: the block's parameters, then each member's hole value
(`blockHoleCtx_sat`), then each frame's group — its owner's hole values at
the owner's true frame and carrier, which inhabit the group's hole types
(`grpVals_fit`) — by induction along the parents. -/
theorem dyn_trueVal_sat {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V)
    (xs : List V) (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hxs : d.nP ≤ xs.length) :
    ∀ (n : Nat) (t : (PosTree md)), t ∈ ns → t.anc.length ≤ n →
      Sat V (stackCtx mk.base2 ψ ctx t.anc (d.holeCtx ψ).reverse) (trueVal mpC ctx ψ ρ xs t.anc) := by
  have hxs' : ctx.nP ≤ xs.length := by rw [H.hnP]; exact hxs
  have base : Sat V (stackCtx mk.base2 ψ ctx [] (d.holeCtx ψ).reverse)
      (trueVal mpC ctx ψ ρ xs []) := by
    obtain ⟨cvTas, p, isRec, hN, hF⟩ := H.hformers
    have hkN : d.toLfp.names.length = d.k := lfp_namesLen mpC H.hd0
    obtain ⟨hC, -, -, -⟩ := mpC.lfp_ok _ H.hd0
    rw [stackCtx_nil]
    unfold trueVal nodeTrueVal
    rw [consList_append]
    have hlenP : (d.params ψ).length = d.nP := by
      have := hparams.length_eq; rw [List.length_take] at this; omega
    have hρp : Sat V (d.params ψ).reverse (consList (xs.take d.nP) ρ) := by
      have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hparams
      rwa [List.append_nil] at this
    have hρp' : Sat V (d.params ψ).reverse (consList (xs.take ctx.nP) ρ) := by
      rw [H.hnP]; exact hρp
    refine blockHoleCtx_sat mk hN hF (fun t' ht' ψ' ρ' h => hC.parsSat t' ht' ψ' ρ' h) ψ _
      hρp' _ ?_ ?_
    · simp only [nodeHv, List.length_map, List.length_range, NestCtx.hiAt, List.length_nil,
        H.hnames]
      rw [hkN]; omega
    · intro t' ht'
      have htn : t' < ctx.names.length := by rw [H.hnames, hkN]; exact ht'
      obtain ⟨cv, caps, hf, hlps⟩ := H.hlpsM _ (List.getElem_mem htn)
      have hc : denoteMeta mpC.base2.acval envC ψ xs.length
          (.const (ctx.names[t']'htn) (ctx.lps.map Level.param))
            = some (mpC.base2.acval (ctx.names[t']'htn) ψ) := by
        have h1 := H.htr ψ xs.length _ (denoteMeta_const (acval := mk.base2.acval) (φ := ψ)
          (d := xs.length) hf
          (show (ctx.lps.map Level.param).length = cv.levelParams.length by
            rw [List.length_map, hlps]))
        rw [h1, show (ConstantInfo.indInfo cv caps).toConstantVal = cv from rfl, hlps,
          Ix.Kernel.Level.substFn_param_self, H.hag _ (by rw [hf]; rfl)]
      have hv := memberImg_val mpC ctx ψ ρ xs H.hparF hxs' [] htn hc
      have hlt : t' < ctx.hiAt ([] : List (NestHole md)).length - ctx.nP := by
        simp only [NestCtx.hiAt, List.length_nil, H.hnames]; rw [hkN]; omega
      show ((nodeHv mpC.base2.acval envC ctx ψ [] xs.length).map
        (interp V (consList xs ρ))).getD t' pt = _
      unfold nodeHv
      rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, Function.comp_apply]
      rw [hv, show d.memberName t' = ctx.names[t']'htn by
        show d.memberNames.getD t' default = _
        rw [List.getD_eq_getElem?_getD, ← show d.toLfp.names = d.memberNames from rfl,
          ← H.hnames, List.getElem?_eq_getElem htn, Option.getD_some],
        acval_interp_closedC mpC.base2 _ ψ ρ (consList (xs.take ctx.nP) ρ),
        H.hag _ (by rw [hf]; rfl), ← H.hnP]
      have hfi := frameIdx_consList' (xs.take ctx.nP) ρ
      rw [List.length_take, Nat.min_eq_left hxs'] at hfi
      rw [hfi]
  intro n
  induction n with
  | zero =>
    intro t ht hn
    rw [List.length_eq_zero_iff.mp (by omega : t.anc.length = 0)]
    exact base
  | succ n ihn =>
    intro t ht hn
    by_cases hanc0 : t.anc = []
    · rw [hanc0]; exact base
    · -- a frame's group over its parent's frames
      obtain ⟨-, -, -, -, -, hanc⟩ := H.hok t ht
      have hao : t.anc = t.occ := by
        rcases hanc with ⟨hao, -⟩ | ⟨han, -⟩
        · exact hao
        · exact absurd han hanc0
      obtain ⟨u, hu, htu⟩ := H.hpar t ht (by rw [← hao]; exact hanc0)
      have hocc := (H.hok u hu).2.2.1 t htu
      obtain ⟨hne, -, -, -, -⟩ := posD_frame_inv (H.hok u hu).1
      have hgl : 0 < u.grp.length := List.length_pos_iff.mpr hne
      have hta : t.anc = (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length)
          u.grp).reverse ++ u.anc := by rw [hao, hocc]
      have hlt : u.anc.length < t.anc.length := by
        rw [hta]; simp [Ix.Kernel.grpNews]; omega
      have ih := ihn u hu (by omega)
      obtain ⟨hD, -, hnN, hkN, -, mm, hmm, hmmH, cv, caps, hfc, hlps, hlpsOf, hndl, hul, hlenP,
        -, hg⟩ := dyn_nodeBlock H hu
      have hdsa := dyn_dsaI H hu ψ
      rw [hta]
      -- the stack: the group's hole types on top
      rw [stackCtx_frame H.hcov.find (grpWf_ty mk hD hnN hkN H.hcov.find hlps hndl hul
        (posNodeOk_dsAnc (H.hok u hu)) hdsa (hlenP _) hg) u.anc]
      -- the true valuation: the group's hole values on top
      have hψ : nodeψ envC ψ u = Level.substFn ψ cv.levelParams u.key.lvls := by
        unfold nodeψ; rw [hlpsOf]
      have htv : trueVal mpC ctx ψ ρ xs ((Ix.Kernel.grpNews u.key.lvls u.key.ds
            (ctx.hiAt u.anc.length) u.grp).reverse ++ u.anc)
          = consList (grpVals (lfpSel mpC d.toLfp u.key.cname)
              (Level.substFn ψ cv.levelParams u.key.lvls) u.grp
              (keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length)
                (trueVal mpC ctx ψ ρ xs u.anc))
              ((lfpSel mpC d.toLfp u.key.cname).carrier
                (Level.substFn ψ cv.levelParams u.key.lvls)
                (keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length)
                  (trueVal mpC ctx ψ ρ xs u.anc))))
            (trueVal mpC ctx ψ ρ xs u.anc) := by
        generalize hG : Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp = G
        have hGl : G.length = u.grp.length := by rw [← hG]; simp [Ix.Kernel.grpNews]
        have hvl : (grpVals (lfpSel mpC d.toLfp u.key.cname)
            (Level.substFn ψ cv.levelParams u.key.lvls) u.grp
            (keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length)
              (trueVal mpC ctx ψ ρ xs u.anc))
            ((lfpSel mpC d.toLfp u.key.cname).carrier
              (Level.substFn ψ cv.levelParams u.key.lvls)
              (keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length)
                (trueVal mpC ctx ψ ρ xs u.anc)))).length = G.length := by
          simp [grpVals, hGl]
        funext q
        by_cases hq : q < G.length
        · -- a group hole
          rw [consList_getD_of_lt _ _ _ (by rw [hvl]; exact hq), hvl]
          have hj : G.length - 1 - q < G.length := by omega
          have hi : (G.reverse ++ u.anc).reverse[u.anc.length + (G.length - 1 - q)]?
              = some G[G.length - 1 - q] := by
            rw [List.reverse_append, List.reverse_reverse,
              List.getElem?_append_right (by simp), List.length_reverse,
              show u.anc.length + (G.length - 1 - q) - u.anc.length = G.length - 1 - q by omega,
              List.getElem?_eq_getElem hj]
          have hsuf : ∃ Y, (G.reverse ++ u.anc).drop ((G.reverse ++ u.anc).length
              - (u.anc.length + (G.length - 1 - q))) = Y ++ u.anc :=
            ⟨_, by rw [List.drop_append_of_le_length
              (by simp only [List.length_append, List.length_reverse]; omega)]⟩
          have hkm : G[G.length - 1 - q] ∈ Ix.Kernel.grpNews u.key.lvls u.key.ds
              (ctx.hiAt u.anc.length) u.grp := by rw [hG]; exact List.getElem_mem _
          have hpos : q = ctx.hiAt (G.reverse ++ u.anc).length - 1
              - (ctx.hiAt 0 + (u.anc.length + (G.length - 1 - q))) := by
            simp only [NestCtx.hiAt, List.length_append, List.length_reverse]; omega
          have hfv := trueVal_frameVal H ψ ρ xs hxs' hu ih hi hsuf hkm
          rw [← hpos] at hfv
          rw [hfv, ← hψ]
          simp only [grpVals, List.getD_eq_getElem?_getD, List.getElem?_map]
          have hj' : G.length - 1 - q < u.grp.length := by omega
          rw [List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
          congr 1
          have : G[G.length - 1 - q] = ⟨⟨u.grp[G.length - 1 - q].1, u.key.lvls, u.key.ds⟩,
              ctx.hiAt u.anc.length⟩ := by
            subst hG; simp [Ix.Kernel.grpNews]
          rw [this]
        · -- below the group: the parent's frames
          obtain ⟨r, rfl⟩ : ∃ r, q = r + G.length := ⟨q - G.length, by omega⟩
          rw [← hvl, consList_apply_add, hvl, trueVal_append]
          have hl2 : ((List.map (interp V (consList xs ρ)) (List.map (fun j =>
              (denoteMeta mpC.base2.acval envC ψ xs.length
                (nodeImg ctx (G.reverse ++ u.anc) (ctx.hiAt u.anc.length + j))).getD .prf)
              (List.range G.reverse.length)))).length = G.length := by simp
          rw [← hl2, consList_apply_add]
      rw [htv, ← hψ]
      exact sat_of_spineFit ih (by
        rw [hψ]
        exact grpVals_fit mk hD hnN hkN H.hcov.find hlps hndl hul (posNodeOk_dsAnc (H.hok u hu))
          hdsa (hlenP _) hg _ _ (lfpTuple_mem _ _ _ _))

/-! ## The true valuation's holes, read at full arity -/

/-- **A member hole of the true valuation at full arity**, at a fitting
index spine, is node `0`'s true carrier there: the member applied to the
block's parameters is its hole value at the carrier (`former_app_eq`). -/
theorem dyn_memberLeaf {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V)
    (xs : List V) (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hxs : d.nP ≤ xs.length)
    (prog : List (NestHole md)) {t : Nat} (ht : t < ctx.names.length) {is : List V}
    (hfit : SpineFit (consList (xs.take ctx.nP) ρ) (d.toLfp.ids t ψ) is) :
    is.foldl app (trueVal mpC ctx ψ ρ xs prog (ctx.hiAt prog.length - 1 - (ctx.nP + t)))
      = app (d.toLfp.carrier ψ (consList (xs.take d.nP) ρ) t) (tupW (d.toLfp.u t ψ) is) := by
  have hkN := lfp_namesLen mpC H.hd0
  have htk : t < d.toLfp.k := by rw [← hkN, ← H.hnames]; exact ht
  have hxs' : ctx.nP ≤ xs.length := by rw [H.hnP]; exact hxs
  obtain ⟨cv, caps, hf, hlps⟩ := H.hlpsM _ (List.getElem_mem ht)
  have hc : denoteMeta mpC.base2.acval envC ψ xs.length
      (.const (ctx.names[t]'ht) (ctx.lps.map Level.param))
        = some (mpC.base2.acval (ctx.names[t]'ht) ψ) := by
    have h1 := H.htr ψ xs.length _ (denoteMeta_const (acval := mk.base2.acval) (φ := ψ)
      (d := xs.length) hf
      (show (ctx.lps.map Level.param).length = cv.levelParams.length by
        rw [List.length_map, hlps]))
    rw [h1, show (ConstantInfo.indInfo cv caps).toConstantVal = cv from rfl, hlps,
      Ix.Kernel.Level.substFn_param_self, H.hag _ (by rw [hf]; rfl)]
  rw [trueVal_member mpC ctx ψ ρ xs H.hparF hxs' prog ht hc]
  have hmem : d.toLfp.member t = ctx.names[t] := by
    unfold LfpDatum.member
    rw [List.getD_eq_getElem?_getD, ← H.hnames, List.getElem?_eq_getElem ht, Option.getD_some]
  have hsP : Sat V (d.toLfp.params ψ).reverse (consList (xs.take ctx.nP) ρ) := by
    have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hparams
    rw [List.append_nil] at this
    rw [H.hnP]; exact this
  have hlP : (d.toLfp.params ψ).length = (xs.take ctx.nP).length := by
    have := hparams.length_eq
    rw [List.length_take] at this ⊢; rw [H.hnP]; exact this.symm
  have hfe := former_app_eq mpC H.hd0 htk hsP ρ
  rw [hlP, frameIdx_consList', hmem] at hfe
  rw [hfe, LfpDatum.holeVal_app hfit, H.hnP]

/-- **An owner's frame is its hole's key at the true valuation**: a listed
owner's group and frames a suffix of the stack. -/
theorem dyn_ownerFrame {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V)
    {o : Nat} (ho : o ≠ 0) (hu : ns.getD (o - 1) default ∈ ns) {prog X : List (NestHole md)}
    (hX : prog = X ++ (Ix.Kernel.grpNews (ns.getD (o - 1) default).key.lvls
      (ns.getD (o - 1) default).key.ds (ctx.hiAt (ns.getD (o - 1) default).anc.length)
      (ns.getD (o - 1) default).grp).reverse ++ (ns.getD (o - 1) default).anc)
    {hk : (NestHole md)}
    (hk_mem : hk ∈ Ix.Kernel.grpNews (ns.getD (o - 1) default).key.lvls
      (ns.getD (o - 1) default).key.ds (ctx.hiAt (ns.getD (o - 1) default).anc.length)
      (ns.getD (o - 1) default).grp)
    {dsa : List AnnotTerm}
    (hdsa : DenoteMetaSpine mk.base2.acval envI ψ (ctx.hiAt prog.length) hk.key.ds dsa) :
    keyFrame dsa (ctx.hiAt prog.length) (trueVal mpC ctx ψ ρ xs prog)
      = nlFr mpC ctx d ns ψ ρ xs o := by
  rw [dyn_nlFr H ho hu ψ ρ xs]
  generalize ns.getD (o - 1) default = u at hu hX hk_mem ⊢
  have hds : hk.key.ds = u.key.ds := by
    simp only [Ix.Kernel.grpNews, List.mem_map] at hk_mem
    obtain ⟨p, -, rfl⟩ := hk_mem
    rfl
  rw [hds] at hdsa
  subst hX
  generalize hG : (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp) = G at hdsa ⊢
  rw [trueVal_append]
  generalize hvs : List.map (interp V (consList xs ρ)) (List.map (fun j =>
    (denoteMeta mpC.base2.acval envC ψ xs.length
      (nodeImg ctx (X ++ G.reverse ++ u.anc) (ctx.hiAt u.anc.length + j))).getD .prf)
      (List.range (X ++ G.reverse).length)) = vs
  have hvl : vs.length = X.length + G.length := by rw [← hvs]; simp
  have hlen : ctx.hiAt (X ++ G.reverse ++ u.anc).length = ctx.hiAt u.anc.length + vs.length := by
    rw [hvl]; simp only [List.length_append, List.length_reverse, Ix.Kernel.NestCtx.hiAt]; omega
  rw [hlen] at hdsa ⊢
  have hlift := DenoteMetaSpine.lift (m := mk.base2) (φ := ψ) (h := ctx.hiAt u.anc.length)
    (D := ctx.hiAt u.anc.length + vs.length) (by omega)
    (fun x hx => (posNodeOk_dsAnc (H.hok u hu) x hx).1) (dyn_dsaI H hu ψ)
  rw [DenoteMetaSpine.unique hdsa hlift, Nat.add_sub_cancel_left, keyFrame_lift]

omit [SetTheory V] in
/-- A stack ending in its owner's group and frames has, below any of the
group's holes, a suffix ending in the owner's frames. -/
theorem stack_suffix {X G A prog : List (NestHole md)} (hX : prog = X ++ G ++ A) {i : Nat}
    (hle : A.length ≤ i) (hi : i ≤ prog.length) :
    ∃ Y, prog.drop (prog.length - i) = Y ++ A :=
  ⟨_, by subst hX; rw [List.drop_append_of_le_length (by simp at hi ⊢; omega)]⟩

/-- **A frame hole of the true valuation at full arity**, at an index spine
fitting its owner `o`'s telescope, is `o`'s true carrier there: its value
is `o`'s hole value at `o`'s true frame and carrier (`trueVal_frameVal`). -/
theorem dyn_ownerLeaf {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V)
    (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hxs : d.nP ≤ xs.length)
    {o : Nat} (ho : o ≠ 0) (hu : ns.getD (o - 1) default ∈ ns) {prog : List (NestHole md)}
    {i : Nat} {hk : (NestHole md)} (hi : prog.reverse[i]? = some hk)
    (hsuf : ∃ Y, prog.drop (prog.length - i) = Y ++ (ns.getD (o - 1) default).anc)
    (hk_mem : hk ∈ Ix.Kernel.grpNews (ns.getD (o - 1) default).key.lvls
      (ns.getD (o - 1) default).key.ds (ctx.hiAt (ns.getD (o - 1) default).anc.length)
      (ns.getD (o - 1) default).grp) {is : List V}
    (hfit : SpineFit (nlFr mpC ctx d ns ψ ρ xs o)
      ((nlDb mpC d ns o).ids (nlComp mpC d ns o hk.key.cname) (nlψ envC ns ψ o)) is) :
    nlComp mpC d ns o hk.key.cname < (nlDb mpC d ns o).N ∧
    is.foldl app (trueVal mpC ctx ψ ρ xs prog (ctx.hiAt prog.length - 1 - (ctx.hiAt 0 + i)))
      = app ((nlDb mpC d ns o).carrier (nlψ envC ns ψ o) (nlFr mpC ctx d ns ψ ρ xs o)
          (nlComp mpC d ns o hk.key.cname))
        (tupW ((nlDb mpC d ns o).u (nlComp mpC d ns o hk.key.cname) (nlψ envC ns ψ o)) is) := by
  have hxs' : ctx.nP ≤ xs.length := by rw [H.hnP]; exact hxs
  have hfrU := dyn_nlFr H ho hu ψ ρ xs
  unfold nlComp at hfit ⊢
  rw [show nlDb mpC d ns o = lfpSel mpC d.toLfp (ns.getD (o - 1) default).key.cname by
      unfold nlDb; rw [if_neg ho],
    show nlψ envC ns ψ o = nodeψ envC ψ (ns.getD (o - 1) default) by
      unfold nlψ; rw [if_neg ho]] at hfit ⊢
  rw [hfrU] at hfit ⊢
  generalize ns.getD (o - 1) default = u at hu hk_mem hfit hfrU hsuf ⊢
  have hsat := dyn_trueVal_sat H ψ ρ xs hparams hxs _ u hu (Nat.le_refl _)
  have hval := trueVal_frameVal H ψ ρ xs hxs' hu hsat hi hsuf hk_mem
  obtain ⟨hD, hwid, hnN, hkN, -, -, -, -, -, -, -, -, -, -, -, -, -, hg⟩ := dyn_nodeBlock H hu
  simp only [Ix.Kernel.grpNews, List.mem_map] at hk_mem
  obtain ⟨p, hp, rfl⟩ := hk_mem
  obtain ⟨mm', hmm', hpm⟩ := (hg.2.2 p hp).1
  simp only at hval hfit ⊢
  refine ⟨by rw [hpm, idxOf_member hnN hkN hmm', hwid]; exact hmm', ?_⟩
  rw [hval, LfpDatum.holeVal_app hfit]

/-- A listed node's position in the list. -/
theorem exists_pos {ns : List (PosTree md)} {u : (PosTree md)} (hu : u ∈ ns) :
    ∃ o, o ≠ 0 ∧ o ≤ ns.length ∧ ns.getD (o - 1) default = u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  refine ⟨i + 1, by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- The owner at any fuel beyond the position. -/
theorem holeOwnerF_fuel {ns : List (PosTree md)} {par : Nat → Nat} :
    ∀ (f f' b i : Nat), b < f → b < f' → holeOwnerF ns par f b i = holeOwnerF ns par f' b i
  | 0, _, b, _, hb, _ => absurd hb (Nat.not_lt_zero _)
  | _ + 1, 0, b, _, _, hb' => absurd hb' (Nat.not_lt_zero _)
  | f + 1, f' + 1, b, i, hb, hb' => by
    simp only [holeOwnerF]
    split
    · rename_i h
      exact holeOwnerF_fuel f f' (par b) i (by omega) (by omega)
    · rfl

/-- **The owner of a stack hole**, along the parent pointers: a listed
node, higher than the stack's node, whose group holds the hole, its group
and frames a suffix of the stack. -/
theorem dyn_holeOwner {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) {par : Nat → Nat} (hPP : ParentPtrs ns par) :
    ∀ (f b : Nat), b ≤ f → 0 < b → b ≤ ns.length → ∀ (i : Nat) (hk : (NestHole md)),
      (ns.getD (b - 1) default).anc.reverse[i]? = some hk →
      0 < holeOwnerF ns par f b i ∧ holeOwnerF ns par f b i ≤ ns.length ∧
      hk ∈ Ix.Kernel.grpNews (ns.getD (holeOwnerF ns par f b i - 1) default).key.lvls
        (ns.getD (holeOwnerF ns par f b i - 1) default).key.ds
        (ctx.hiAt (ns.getD (holeOwnerF ns par f b i - 1) default).anc.length)
        (ns.getD (holeOwnerF ns par f b i - 1) default).grp ∧
      (ns.getD (b - 1) default).height < (ns.getD (holeOwnerF ns par f b i - 1) default).height ∧
      (ns.getD (holeOwnerF ns par f b i - 1) default).anc.length ≤ i ∧
      ∃ X, (ns.getD (b - 1) default).anc = X ++ (Ix.Kernel.grpNews
        (ns.getD (holeOwnerF ns par f b i - 1) default).key.lvls
        (ns.getD (holeOwnerF ns par f b i - 1) default).key.ds
        (ctx.hiAt (ns.getD (holeOwnerF ns par f b i - 1) default).anc.length)
        (ns.getD (holeOwnerF ns par f b i - 1) default).grp).reverse ++
        (ns.getD (holeOwnerF ns par f b i - 1) default).anc
  | 0, b, hb, hb0, _, _, _, _ => by omega
  | f + 1, b, hb, hb0, hbl, i, hk, hi => by
    have ht := getD_mem_of_lt (ns := ns) (b := b) hb0 hbl
    generalize htb : ns.getD (b - 1) default = t at ht hi ⊢
    -- the hole's node occurs at a frame: its parent
    obtain ⟨-, -, -, -, -, hanc⟩ := H.hok t ht
    have hne : t.anc ≠ [] := by
      intro h; rw [h] at hi; simp at hi
    have hao : t.anc = t.occ := by
      rcases hanc with ⟨hao, -⟩ | ⟨han, -⟩
      · exact hao
      · exact absurd han hne
    have hocc : t.occ ≠ [] := by rw [← hao]; exact hne
    obtain ⟨hq0, hqb, hkid⟩ := hPP.1 b hb0 hbl (by rw [htb]; exact hocc)
    rw [htb] at hkid
    have hp := getD_mem_of_lt (ns := ns) (b := par b) hq0 (by omega)
    generalize hpb : ns.getD (par b - 1) default = p at hp hkid
    have hkocc := (H.hok p hp).2.2.1 t hkid
    have hta : t.anc = (Ix.Kernel.grpNews p.key.lvls p.key.ds (ctx.hiAt p.anc.length) p.grp).reverse
        ++ p.anc := by rw [hao, hkocc]
    have hlt := PosTree.height_kid hkid
    rw [hta, List.reverse_append, List.reverse_reverse] at hi
    simp only [holeOwnerF]
    rw [hpb]
    by_cases hin : i < p.anc.length
    · rw [if_pos ⟨hin, hqb⟩]
      rw [List.getElem?_append_left (by simpa using hin)] at hi
      obtain ⟨h1, h2, h3, h4, h5, X, hX⟩ := dyn_holeOwner H hPP f (par b) (by omega) hq0 (by omega) i
        hk (by rw [hpb]; exact hi)
      rw [hpb] at h4 hX
      refine ⟨h1, h2, h3, Nat.lt_trans hlt h4, h5,
        (Ix.Kernel.grpNews p.key.lvls p.key.ds (ctx.hiAt p.anc.length) p.grp).reverse ++ X, ?_⟩
      rw [hta, hX]
      simp only [List.append_assoc]
    · rw [if_neg (fun h => hin h.1), hpb]
      rw [List.getElem?_append_right (by simpa using hin)] at hi
      exact ⟨hq0, by omega, List.mem_of_getElem? hi, hlt, by omega, [],
        by rw [hta, List.nil_append]⟩

/-- **`top`**: the TRUE frame is admissible once the shallower nodes' true
elements satisfy `G` — node `0` by definition; a derived node at the true
valuation of its frames, whose member holes at the block's parameters are
node `0`'s true carrier and whose frame holes at their keys are their
(shallower) owners' true carriers (`leaf`). -/
theorem dyn_top {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V)
    (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hxs : d.nP ≤ xs.length)
    {par : Nat → Nat} (hPP : ParentPtrs ns par) :
    ∀ b, b < ns.length + 1 → ∀ G : Nat → Nat → V → V → Prop,
      (∀ b' c t y, b' < ns.length + 1 → nlDp ns b' < nlDp ns b → c < (nlDb mpC d ns b').N →
        t ∈ˢ (nlDb mpC d ns b').idx (nlψ envC ns ψ b') (nlFr mpC ctx d ns ψ ρ xs b') c →
        y ∈ˢ app ((nlDb mpC d ns b').carrier (nlψ envC ns ψ b') (nlFr mpC ctx d ns ψ ρ xs b') c) t →
        G b' c t y) →
      nodeAdm mk mpC ctx d ns ψ ρ xs par b G (nlFr mpC ctx d ns ψ ρ xs b) := by
  intro b hb G hG
  unfold nodeAdm
  by_cases hb0 : b = 0
  · rw [if_pos hb0]; subst hb0; rfl
  rw [if_neg hb0]
  have ht := getD_mem_of_lt (ns := ns) (b := b) (by omega) (by omega)
  refine ⟨_, ?_, dyn_nlFr H hb0 ht ψ ρ xs⟩
  have hdpb : nlDp ns b = nlDd ns - (ns.getD (b - 1) default).height := by
    unfold nlDp; rw [if_neg hb0]
  have hdd := height_le_nlDd ht
  have hown := dyn_holeOwner H hPP (b + 1) b (by omega) (by omega) (by omega)
  unfold holeOwner
  generalize ns.getD (b - 1) default = t at ht hdpb hdd hown ⊢
  refine ⟨dyn_trueVal_sat H ψ ρ xs hparams hxs _ t ht (Nat.le_refl _), fun _ _ => rfl,
    fun t' ht' is his y hy => ⟨fun hfit => ?_, fun _ => hy⟩, fun i hk hi => ?_⟩
  · -- a member hole: node `0`'s true carrier
    rw [dyn_memberLeaf H ψ ρ xs hparams hxs t.anc ht' hfit] at hy
    have hkN := lfp_namesLen mpC H.hd0
    have htk : t' < d.toLfp.k := by rw [← hkN, ← H.hnames]; exact ht'
    have h0 : nlDp ns 0 = 0 := by unfold nlDp; rw [if_pos rfl]
    refine hG 0 t' _ y (by omega) (by rw [h0, hdpb]; have := PosTree.height_pos t; omega)
      ?_ ?_ ?_
    · show t' < d.toLfp.N
      exact Nat.lt_of_lt_of_le htk (mpC.lfpClause_of_mem H.hd0).kN
    · simp only [nlDb, nlψ, nlFr, if_pos]
      rw [← H.hnP]
      exact tupW_mem hfit
    · simp only [nlDb, nlψ, nlFr, if_pos]
      exact hy
  · -- a frame hole: its owner's true carrier
    obtain ⟨ho0, hol, hmem, hlt, hle, X, hX⟩ := hown i hk hi
    generalize hoe : holeOwnerF ns par (b + 1) b i = o at ho0 hol hmem hlt hle hX ⊢
    have ho : o ≠ 0 := by omega
    have hu' : ns.getD (o - 1) default ∈ ns := getD_mem_of_lt ho0 hol
    have hud := height_le_nlDd hu'
    have hil : i < t.anc.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
    have hsuf := stack_suffix hX hle (Nat.le_of_lt hil)
    refine ⟨ho0, hol, hmem, hsuf, fun dsa hdsa => dyn_ownerFrame H ψ ρ xs ho hu' hX hmem hdsa,
      fun is _ y hy => ⟨fun hfit => ?_, fun _ => hy⟩⟩
    obtain ⟨hmo, heq⟩ := dyn_ownerLeaf H ψ ρ xs hparams hxs ho hu' hi hsuf hmem hfit
    rw [heq] at hy
    refine hG _ _ _ y (by omega) ?_ hmo (tupW_mem hfit) hy
    rw [hdpb]
    unfold nlDp
    rw [if_neg ho]
    omega

/-- **An admissible valuation is below the true one** along a hole
relation of the node's frames, once `G`'s elements are true: at a member
hole where `G 0` holds, node `0`'s true carrier is the member constant
applied (`dyn_memberLeaf`); at a frame hole where `G o` holds, `o`'s true
carrier is its constant applied at the key (`dyn_ownerLeaf`); elsewhere
the value is below the true one by admissibility. -/
theorem dyn_holeRel {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V)
    (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hxs : d.nP ≤ xs.length)
    (own : Nat → Nat) {G : Nat → Nat → V → V → Prop}
    (hG : ∀ b' c t y, G b' c t y →
      y ∈ˢ app ((nlDb mpC d ns b').carrier (nlψ envC ns ψ b') (nlFr mpC ctx d ns ψ ρ xs b') c) t)
    {t : (PosTree md)} (ht : t ∈ ns) :
    HoleRel mk.base2 ψ ctx t.anc (ctx.hiAt t.anc.length)
      (stackCtx mk.base2 ψ ctx t.anc (d.holeCtx ψ).reverse)
      (fun σ₁ σ₂ => AdmVal mk mpC ctx d ns ψ ρ xs own G t.anc σ₁ ∧
        σ₂ = trueVal mpC ctx ψ ρ xs t.anc) where
  dom := by
    rintro σ₁ σ₂ ⟨hA, rfl⟩
    exact ⟨hA.sat, dyn_trueVal_sat H ψ ρ xs hparams hxs _ t ht (Nat.le_refl _)⟩
  agree := by
    rintro σ₁ σ₂ ⟨hA, rfl⟩
    exact hA.agree
  member := by
    intro t' ht'
    rintro σ₁ σ₂ ⟨hA, rfl⟩ is his y hy
    obtain ⟨g1, g2⟩ := hA.member t' ht' is his y hy
    by_cases hc : SpineFit (consList (xs.take ctx.nP) ρ) (d.toLfp.ids t' ψ) is
    · have hy' := hG _ _ _ _ (g1 hc)
      simp only [nlDb, nlψ, nlFr, if_pos] at hy'
      rw [dyn_memberLeaf H ψ ρ xs hparams hxs t.anc ht' hc]
      exact hy'
    · exact g2 hc
  frame := by
    rintro i hk hki ni har σ₁ σ₂ ⟨hA, rfl⟩ is his y hy
    obtain ⟨ho0, hol, hmem, hsuf, -, hrest2⟩ := hA.frame i hk hki
    generalize own i = o at ho0 hol hmem hsuf hrest2
    obtain ⟨g1, g2⟩ := hrest2 is (by omega) y hy
    by_cases hfit : SpineFit (nlFr mpC ctx d ns ψ ρ xs o)
        ((nlDb mpC d ns o).ids (nlComp mpC d ns o hk.key.cname) (nlψ envC ns ψ o)) is
    · rw [(dyn_ownerLeaf H ψ ρ xs hparams hxs (by omega)
        (getD_mem_of_lt (ns := ns) (b := o) ho0 hol) hki hsuf hmem hfit).2]
      exact hG _ _ _ _ (g1 hfit)
    · exact g2 hfit
  dsScoped := (H.hok t ht).2.2.2.1

/-- **`trans`**: node `0` by its clause's `fitsMono` (its only admissible
frame is its true one); a derived node by the frame's monotonicity
(`FrameMono`, `posD_mono` at the node's own derivation) along the hole
relation from the admissible valuation to the true one (`dyn_holeRel`),
then `trans_of_frameConcl`. -/
theorem dyn_trans {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) (ψ : LevelParam → Nat) (ρ : Nat → V) (xs : List V)
    (hparams : SpineFit ρ (d.params ψ) (xs.take d.nP)) (hxs : d.nP ≤ xs.length)
    (par : Nat → Nat) :
    ∀ b, b < ns.length + 1 → ∀ G : Nat → Nat → V → V → Prop,
      (∀ b' c t y, G b' c t y →
        y ∈ˢ app ((lfpSClause (nlDb mpC d ns b') (nlψ envC ns ψ b')
          ((nlDb mpC d ns b').idx (nlψ envC ns ψ b') (nlFr mpC ctx d ns ψ ρ xs b'))).carrier
          (nlFr mpC ctx d ns ψ ρ xs b') c) t) →
      ∀ ρ', nodeAdm mk mpC ctx d ns ψ ρ xs par b G ρ' → ∀ Y,
      InTupleSpace ((nlDb mpC d ns b).w (nlψ envC ns ψ b)) (nlDb mpC d ns b).N
        ((nlDb mpC d ns b).idx (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b)) Y →
      TupleLe (nlDb mpC d ns b).N
        ((nlDb mpC d ns b).idx (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b)) Y
        ((nlDb mpC d ns b).carrier (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b)) →
      ∀ t c j fs, c < (nlDb mpC d ns b).N →
        (nlDb mpC d ns b).HFits (nlψ envC ns ψ b) ρ' Y t c j fs →
        (nlDb mpC d ns b).HFits (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b)
          ((nlDb mpC d ns b).carrier (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b)) t c j fs := by
  intro b hb G hG ρ' hadm Y hY hle t c j fs hc hf
  have hG' : ∀ b' c t y, G b' c t y →
      y ∈ˢ app ((nlDb mpC d ns b').carrier (nlψ envC ns ψ b') (nlFr mpC ctx d ns ψ ρ xs b') c) t :=
    fun b' c t y h => by have := hG b' c t y h; rwa [lfpSClause_carrier rfl] at this
  have hsat := dyn_hAdm H ψ ρ xs hparams par b hb G ρ' hadm
  unfold nodeAdm at hadm
  by_cases hb0 : b = 0
  · rw [if_pos hb0] at hadm
    subst hb0
    subst hadm
    have hcl : LfpClause mpC.base2.acval (nlDb mpC d ns 0) := by
      simp only [nlDb, if_pos]; exact mpC.lfpClause_of_mem H.hd0
    exact lfp_trans_self hcl hsat.1 hY hle hc hf
  rw [if_neg hb0] at hadm
  obtain ⟨σ, hσ, rfl⟩ := hadm
  have ht := getD_mem_of_lt (ns := ns) (b := b) (by omega) (by omega)
  have hsat' := hsat
  rw [dyn_nlFr H hb0 ht ψ ρ xs] at hY hle hsat' ⊢
  have e1 : nlDb mpC d ns b = lfpSel mpC d.toLfp (ns.getD (b - 1) default).key.cname := by
    unfold nlDb; rw [if_neg hb0]
  have e2 : nlψ envC ns ψ b = nodeψ envC ψ (ns.getD (b - 1) default) := by
    unfold nlψ; rw [if_neg hb0]
  rw [e1, e2] at hY hle hf hsat' ⊢
  rw [e1] at hc
  generalize ns.getD (b - 1) default = u at ht hσ hY hle hc hf hsat' ⊢
  obtain ⟨hD, hwid, hnN, hkN, hall, mm, hmm, hmmH, cv, caps, hfc, hlps, hlpsOf, hndl, hul, hlenP,
    hnL, hg⟩ := dyn_nodeBlock H ht
  generalize lfpSel mpC d.toLfp u.key.cname = D at *
  have hψ : nodeψ envC ψ u = Level.substFn ψ cv.levelParams u.key.lvls := by
    unfold nodeψ; rw [hlpsOf]
  rw [hψ] at hY hle hf hsat' ⊢
  -- the frame's monotonicity at the node's own derivation
  have hR := dyn_holeRel H ψ ρ xs hparams hxs (holeOwner ns par b) hG' ht
  have hmono : FrameMono mk ψ ctx u.anc u.key.lvls u.key.ds u.grp :=
    posD_mono (O := O) mk (fun ψ => Rules.RulesInputs.ofSem mk ψ) (H.hok u ht).1
  have hdsa := dyn_dsaI H ht ψ
  obtain ⟨-, -, -, hconcl⟩ := hmono H.hcov hD hmm hmmH hlps hul (posNodeOk_dsAnc (H.hok u ht))
    hdsa (hlenP _) hnL hR (stackCtx_length_hi (H.hΔ0 ψ) _) (H.hsem u ht ψ).2.1 (H.hsem u ht ψ).2.2
  refine trans_of_frameConcl (mk.lfpClause_of_mem hD) hwid hall
    (hconcl σ (trueVal mpC ctx ψ ρ xs u.anc) ⟨hσ, rfl⟩) hsat'.1 ?_ hY hle hc hf
  intro c' hc'
  rw [hwid] at hc'
  exact grp_idx_eq mk hD hnN hkN H.hcov.find hlps hndl hul (posNodeOk_dsAnc (H.hok u ht)) hdsa
    (hlenP _) hg (hall c' hc') hσ.agree

end Frames

/-! ## The dynamic part's context -/

/-- **The dynamic part's context from the stage's** (`nestedClassNodes`'
node context), its nodes derived at the operations `O`. -/
theorem dynCtx_ofO {O : RulesOps md} {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {J' : Judgements md} {R : NestCtorNf md → Prop}
    {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))} {mpC : EnvModelM V μ envC}
    {dR : BlockData md V} {isRecR : Bool} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : (Ix.Kernel.NestState md)}
    {eqLvl : Level → Level → Ix.Kernel.CheckM md Bool} {rootFuel : Expr md → Nat}
    (hPos : Ix.Kernel.checkBlockPositivityAt eqLvl rootFuel ops envI envI.find? pp cvTasR ctorsAsR
      = .ok (kindsR, nfsR, posR))
    (henvC : envC = Ix.Kernel.consBlockCtors pp.nP ctorsAsR envI)
    (hN : BlockNamesOk (V := V) dR cvTasR)
    (hS : BlockCtorsStage (V := V) J' dR pp.lps cvTasR pp.toBlockShape isRecR A envI pp.ctorNamesAt)
    (hdR : ∃ (pk : Nat → BlockMemberPick md) (uOfD : Nat → (LevelParam → Nat) → Nat)
      (ppsOf : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)),
      dR = blockDataOf V pp.toBlockShape ctorsAsR pk uOfD ppsOf)
    (hlfp : dR.toLfp ∈ mpC.lfpBlocks) (hcovC : LfpCover mpC [])
    {mk : EnvModelM V μ envI} (hmkC : LfpCover mk pp.toBlockShape.memberNames)
    (hmk : ∀ D ∈ mk.lfpBlocks, D ∈ mpC.lfpBlocks)
    (hag : ∀ n, (envI.find? n).isSome = true → mpC.base2.acval n = mk.base2.acval n)
    (hsubC : ∀ D ∈ mpC.lfpBlocks, D = dR.toLfp ∨ D ∈ mk.lfpBlocks)
    (htr : ∀ (ψ : LevelParam → Nat) (dd : Nat) (e : (Expr md)) {ea : AnnotTerm},
      denoteMeta mk.base2.acval envI ψ dd e = some ea →
        denoteMeta mpC.base2.acval envC ψ dd e = some ea)
    (hcoreK : BlockHoleCtxFacts mk.base2 dR pp.lps cvTasR pp.toBlockShape isRecR)
    {fvsP : List (Expr md)} {ns : List (PosTree md)}
    (hok : ∀ t ∈ ns, PosNodeOk (Ix.Kernel.opsJ O.ops) envI (pp.nestCtx fvsP envI.find?) R t)
    (hkids : ∀ t ∈ ns, ∀ k ∈ t.kids, k ∈ ns)
    (hpar : ∀ t ∈ ns, t.occ ≠ [] → ∃ p ∈ ns, t ∈ p.kids)
    (hsem : ∀ t ∈ ns, ∀ ψ, NodeSemAt mk.base2 ψ (pp.nestCtx fvsP envI.find?)
      (dR.holeCtx ψ).reverse t)
    (hF : NodeListFacts mpC (pp.nestCtx fvsP envI.find?) ns)
    (hparF : fvsP.length = pp.nP ∧ ∀ (i : Nat) (x : (Expr md)), fvsP[i]? = some x →
      ∃ ty, x = .fvar i ty)
    (hparS : ∀ x ∈ fvsP, Ix.Kernel.ScB pp.nP x) :
    DynCtxAt O mk mpC (pp.nestCtx fvsP envI.find?) R dR ns := by
  obtain ⟨cvTa0, -, -, -, h0, -⟩ := Ix.Kernel.checkBlockPositivityAt_m2 hPos
  obtain ⟨pk, uOfD, ppsOf, rfl⟩ := hdR
  have hkN := lfp_namesLen mpC hlfp
  refine ⟨hcovC, hlfp, contCover_of hmkC (fun _ => rfl), hmk, hag, hsubC, htr,
    ⟨pp.nP, ctorsAsR, henvC⟩, hok, hkids, hpar, hsem, hF, rfl, hparF, hparS, rfl,
    fun ψ => ?_,
    fun n hn => ?_, ⟨cvTasR, pp.toBlockShape, isRecR, hN, hcoreK.1⟩⟩
  · -- the hole context: the parameters, then one hole per member
    have h0' : cvTasR[0]? = some cvTa0 := by rw [List.head?_eq_getElem?] at h0; exact h0
    obtain ⟨-, hFD0, -⟩ := hcoreK.1 0 cvTa0 h0'
    rw [List.length_reverse, BlockData.holeCtx, List.length_append, List.length_map,
      List.length_range, BlockData.params, List.length_map, List.length_take, hFD0.len ψ]
    show min _ _ + _ = pp.nP + pp.memberNames.length + 0
    have : (blockDataOf V pp.toBlockShape ctorsAsR pk uOfD ppsOf).k = pp.memberNames.length := by
      simp [blockDataOf, blockDataPre, BlockData.withPhi, Ix.Kernel.BlockShape.k,
        Ix.Kernel.BlockShape.memberNames]
    rw [this]
    have : (blockDataOf V pp.toBlockShape ctorsAsR pk uOfD ppsOf).nP = pp.nP := rfl
    rw [this]
    omega
  · -- the members are stored at the block's level parameters
    change n ∈ pp.toBlockShape.memberNames at hn
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hn
    have hck : c < (blockDataOf V pp.toBlockShape ctorsAsR pk uOfD ppsOf).k := by
      change c < pp.toBlockShape.members.length
      simpa [Ix.Kernel.BlockShape.memberNames] using hc
    obtain ⟨cvTb, hcvb⟩ : ∃ cvTb, cvTasR[c]? = some cvTb :=
      ⟨_, List.getElem?_eq_getElem (by rw [hN.2.2]; exact hck)⟩
    have hname := hN.1 c cvTb hcvb
    obtain ⟨hf, -⟩ := hcoreK.1 c cvTb hcvb
    rw [← hname] at hf
    unfold BlockData.memberName at hf
    change envI.find? (pp.toBlockShape.memberNames.getD c default) = _ at hf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hf
    exact ⟨_, _, hf, hS.lpsT c cvTb hck hcvb⟩

/-- **The dynamic part's context from the stage's**, at the kernel's fueled runs. -/
theorem dynCtx_of {F : Nat} {R : NestCtorNf md → Prop}
    {envC envI : (Env md)} {pp : (BlockParts md)} {cvTasR : List (ConstantVal md)}
    {ctorsAsR : List (List ((ConstantVal md) × Nat))} {mpC : EnvModelM V μ envC}
    {dR : BlockData md V} {isRecR : Bool} {A : Nat → (LevelParam → Nat) → AnnotTerm}
    {kindsR : List (List (List Ix.Kernel.NestFieldKind))} {nfsR : List (List (Expr md))}
    {posR : (Ix.Kernel.NestState md)}
    (hctx : RecCtxBase V μ F envC envI pp cvTasR ctorsAsR mpC dR isRecR A kindsR nfsR posR)
    {mk : EnvModelM V μ envI} (hmkC : LfpCover mk pp.toBlockShape.memberNames)
    (hmk : ∀ D ∈ mk.lfpBlocks, D ∈ mpC.lfpBlocks)
    (hag : ∀ n, (envI.find? n).isSome = true → mpC.base2.acval n = mk.base2.acval n)
    (hsubC : ∀ D ∈ mpC.lfpBlocks, D = dR.toLfp ∨ D ∈ mk.lfpBlocks)
    (htr : ∀ (ψ : LevelParam → Nat) (dd : Nat) (e : (Expr md)) {ea : AnnotTerm},
      denoteMeta mk.base2.acval envI ψ dd e = some ea →
        denoteMeta mpC.base2.acval envC ψ dd e = some ea)
    (hcoreK : BlockHoleCtxFacts mk.base2 dR pp.lps cvTasR pp.toBlockShape isRecR)
    {fvsP : List (Expr md)} {ns : List (PosTree md)}
    (hok : ∀ t ∈ ns, PosNodeOk (runJ .verified F) envI (pp.nestCtx fvsP envI.find?) R t)
    (hkids : ∀ t ∈ ns, ∀ k ∈ t.kids, k ∈ ns)
    (hpar : ∀ t ∈ ns, t.occ ≠ [] → ∃ p ∈ ns, t ∈ p.kids)
    (hsem : ∀ t ∈ ns, ∀ ψ, NodeSemAt mk.base2 ψ (pp.nestCtx fvsP envI.find?)
      (dR.holeCtx ψ).reverse t)
    (hF : NodeListFacts mpC (pp.nestCtx fvsP envI.find?) ns)
    (hparF : fvsP.length = pp.nP ∧ ∀ (i : Nat) (x : (Expr md)), fvsP[i]? = some x →
      ∃ ty, x = .fvar i ty)
    (hparS : ∀ x ∈ fvsP, Ix.Kernel.ScB pp.nP x) :
    DynCtx F mk mpC (pp.nestCtx fvsP envI.find?) R dR ns := by
  obtain ⟨hPos, henvC, -, -, hN, hS, -, -, hdR, hlfp, hcovC, -⟩ := hctx
  exact dynCtx_ofO (O := runOps F) (by rwa [Ix.Kernel.checkBlockPositivity_eq_at] at hPos) henvC hN hS hdR hlfp hcovC hmkC hmk hag hsubC htr hcoreK hok
    hkids hpar hsem hF hparF hparS

omit [SetTheory V] in
/-- **The canonical parameters**, opened off a closed former type: the
variables `0 ..< n`, closed below `n` (`DynCtx.hparF`, `DynCtx.hparS`). -/
theorem canonPars_of_open {n : Nat} {e : (Expr md)} {fvs : List (Expr md)} {rest : (Expr md)}
    (h : Ix.Kernel.openPisAtFvars n e 0 = some (fvs, rest)) (he : Ix.Kernel.ScB 0 e) :
    (fvs.length = n ∧ ∀ (i : Nat) (x : (Expr md)), fvs[i]? = some x → ∃ ty, x = .fvar i ty) ∧
    ∀ x ∈ fvs, Ix.Kernel.ScB n x := by
  obtain ⟨hl, hfv, -⟩ := Ix.Kernel.ScB.openPis h he
  refine ⟨⟨hl, fun i x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨ty, rfl, -⟩ := hfv i x hx
    exact ⟨ty, by rw [Nat.zero_add]⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨ty, rfl, hty⟩ := hfv i x hi
    have hil : i < n := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp hi).1
    exact Ix.Kernel.ScB.fvar (by omega) hty

end Ix.Kernel.Model
