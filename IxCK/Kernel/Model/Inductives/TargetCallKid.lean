module

public import IxCK.Kernel.Model.Inductives.TargetNodeDynOf
import IxCK.Kernel.Model.Inductives.TargetCallLand
import IxCK.Kernel.Model.Inductives.ContFrame
import IxCK.Kernel.Model.Inductives.ContN2
import IxCK.Kernel.Model.Inductives.ContWalk
import IxCK.Kernel.Model.Inductives.ContAccRel
import IxCK.Kernel.Semantics.Tower.FixTower
import IxCK.Kernel.Verify.Level

public section

/-!
# The walked kid's admissible valuation

A container field of a derived node `u`'s constructor lands at a kid `u'`
of `u` (the parent pointer of `u'`'s occurrence is `u`'s, `ParentPtrs`),
whose frame stack is `u`'s group's holes on top of `u`'s stack.  At an
admissible visit `(G, ρ')` of `u` (`ρ'` the key read at an admissible
valuation `σ`) and a hole tuple `Y`, the walk valuation — `u`'s group
holes at `Y`'s hole values on top of `σ` — is ADMISSIBLE for `u'` at the
visit's hypotheses extended by the caller's tuple (`addOwn G b … Y`):

* `holeOwner_kid` — a kid's hole owners: its parent's below the parent's
  stack, the parent itself on the parent's group;
* `admVal_kid` — the admissible valuation.
-/

namespace Ix.Kernel.Model

open Ix.Kernel (NestCtorNf)

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantInfo ConstantVal IndCaps CheckM NestCtx NestHole
  BlockParts BlockShape fueledOps PosTree)

universe w

variable {V : Type w} [SetTheory V] {μ : Ix.Kernel.CheckMode}

/-- **A kid's hole owners** (`par b' = b`, an earlier position): below its
parent's stack, the parent's owner; on the parent's group, the parent. -/
theorem holeOwner_kid {ns : List (PosTree md)} {par : Nat → Nat} {b b' : Nat} (hpar : par b' = b)
    (hlt : b < b') {u : (PosTree md)} (hub : ns.getD (b - 1) default = u) (i : Nat) :
    holeOwner ns par b' i = if i < u.anc.length then holeOwner ns par b i else b := by
  unfold holeOwner
  show (if i < (ns.getD (par b' - 1) default).anc.length ∧ par b' < b' then
      holeOwnerF ns par b' (par b') i else par b') = _
  rw [hpar, hub]
  by_cases hi : i < u.anc.length
  · rw [if_pos ⟨hi, hlt⟩, if_pos hi]
    exact holeOwnerF_fuel _ _ _ _ hlt (by omega)
  · rw [if_neg (fun h => hi h.1), if_neg hi]

section Kid

variable {O : RulesOps md} {envI envC : (Env md)} {mk : EnvModelM V μ envI} {mpC : EnvModelM V μ envC}
  {ctx : (NestCtx md)} {d : BlockData md V} {ns : List (PosTree md)}

set_option maxHeartbeats 4000000 in
/-- **The walked kid's admissible valuation** (see the module docstring), at
any owner function that is the parent's below its stack and the parent on
its group (`holeOwner_kid`: a kid's `holeOwner`; the parent's own
constructor stack's owners). -/
theorem admVal_kid {R : NestCtorNf md → Prop} (H : DynCtxAt O mk mpC ctx R d ns) {ψ : LevelParam → Nat} {ρ : Nat → V} {xs : List V}
    {par : Nat → Nat} {b : Nat} (hb0 : 0 < b) (hbl : b ≤ ns.length) {u : (PosTree md)}
    (hub : ns.getD (b - 1) default = u)
    {G : Nat → Nat → V → V → Prop} {σ : Nat → V}
    (hσ : AdmVal mk mpC ctx d ns ψ ρ xs (holeOwner ns par b) G u.anc σ) {Y : Nat → V}
    (hsatN : Sat V ((grpTys mk.base2 ψ (ctx.hiAt u.anc.length) u.grp).reverse
        ++ stackCtx mk.base2 ψ ctx u.anc (d.holeCtx ψ).reverse)
      (consList (grpVals (lfpSel mpC d.toLfp u.key.cname) (nodeψ envC ψ u) u.grp
        (keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length) σ) Y) σ))
    {own' : Nat → Nat}
    (hown : ∀ i, own' i = if i < u.anc.length then holeOwner ns par b i else b) {u' : (PosTree md)}
    (hanc : u'.anc = (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp).reverse
      ++ u.anc) :
    AdmVal mk mpC ctx d ns ψ ρ xs own'
      (addOwn G b (nlDb mpC d ns b).N
        ((nlDb mpC d ns b).idx (nlψ envC ns ψ b) (nlFr mpC ctx d ns ψ ρ xs b)) Y) u'.anc
      (consList (grpVals (lfpSel mpC d.toLfp u.key.cname) (nodeψ envC ψ u) u.grp
        (keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length) σ) Y) σ) := by
  classical
  have hu : u ∈ ns := hub ▸ getD_mem_of_lt hb0 hbl
  have hb00 : b ≠ 0 := by omega
  have hok := H.hok u hu
  obtain ⟨hD, hwid, hnN, hkN, hall, mm, hmm, hmmH, cv0, caps0, hfc0, hlps, hlpsOf, hndl, hul,
    hlenP, -, hg⟩ := dyn_nodeBlock H hu
  have hψ : nodeψ envC ψ u = Level.substFn ψ cv0.levelParams u.key.lvls := by
    unfold nodeψ; rw [hlpsOf]
  have hds := posNodeOk_dsAnc hok
  have hdsa := dyn_dsaI H hu ψ
  have hps : Ix.Kernel.ProgScoped ctx u.anc := hok.2.2.2.1
  have hnlDb : nlDb mpC d ns b = lfpSel mpC d.toLfp u.key.cname := by
    unfold nlDb; rw [if_neg hb00, hub]
  have hnlψ : nlψ envC ns ψ b = nodeψ envC ψ u := by
    unfold nlψ; rw [if_neg hb00, hub]
  have hnlFr : nlFr mpC ctx d ns ψ ρ xs b
      = keyFrame (nodeDsaI mk ctx ψ u) (ctx.hiAt u.anc.length) (trueVal mpC ctx ψ ρ xs u.anc) := by
    rw [dyn_nlFr H hb00 (hub ▸ getD_mem_of_lt hb0 hbl) ψ ρ xs, hub]
  rw [hnlDb, hnlψ, hnlFr]
  have hGl := grpNews_length u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp
  generalize hdsaE : nodeDsaI mk ctx ψ u = dsaU at hdsa hsatN ⊢
  generalize hρ' : keyFrame dsaU (ctx.hiAt u.anc.length) σ = ρ' at hsatN ⊢
  generalize hDdef : lfpSel mpC d.toLfp u.key.cname = D at *
  rw [hψ] at hsatN ⊢
  generalize hψu : Level.substFn ψ cv0.levelParams u.key.lvls = ψu at *
  have hVl := grpVals_length D ψu u.grp ρ' Y
  generalize hGV : grpVals D ψu u.grp ρ' Y = GV at hsatN hVl ⊢
  -- the kid's true valuation and depth
  have hhi' : ctx.hiAt u'.anc.length = ctx.hiAt u.anc.length + u.grp.length := by
    rw [hanc, List.length_append, List.length_reverse, hGl]
    simp only [Ix.Kernel.NestCtx.hiAt]; omega
  obtain ⟨VS, hVSl, htv⟩ : ∃ VS : List V, VS.length = u.grp.length ∧
      trueVal mpC ctx ψ ρ xs u'.anc = consList VS (trueVal mpC ctx ψ ρ xs u.anc) := by
    have h0 := trueVal_append mpC ctx ψ ρ xs
      (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp).reverse u.anc
    rw [← hanc] at h0
    exact ⟨_, by simp [hGl], h0⟩
  have hσN : ∀ q, consList GV σ (q + u.grp.length) = σ q := fun q => by
    rw [← hVl]; exact consList_apply_add GV σ q
  have htvq : ∀ q, trueVal mpC ctx ψ ρ xs u'.anc (q + u.grp.length)
      = trueVal mpC ctx ψ ρ xs u.anc q := fun q => by
    rw [htv, ← hVSl]; exact consList_apply_add VS _ q
  have hnh : ctx.nP ≤ ctx.hiAt 0 := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
  have hA0 : ctx.hiAt 0 ≤ ctx.hiAt u.anc.length := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the stack context
    rw [hanc, stackCtx_frame H.hcov.find
      (grpWf_ty mk hD hnN hkN H.hcov.find hlps hndl hul hds hdsa (hlenP _) hg)]
    exact hsatN
  · -- off the holes: the parameters and the frame below
    intro p hp
    rw [hhi'] at hp
    by_cases hpg : p < u.grp.length
    · exfalso; exact hp ⟨by omega, by omega, by omega⟩
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + u.grp.length := ⟨p - u.grp.length, by omega⟩
      rw [hσN, htvq]
      exact hσ.agree q fun h => hp ⟨by have := h.1; omega, by have := h.2.1; omega,
        by have := h.2.2; omega⟩
  · -- a member hole: the parent's
    intro t ht as has y hy
    have hlt0 : ctx.nP + t < ctx.hiAt 0 := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
    have hidx : ctx.hiAt u'.anc.length - 1 - (ctx.nP + t)
        = (ctx.hiAt u.anc.length - 1 - (ctx.nP + t)) + u.grp.length := by
      rw [hhi']; omega
    rw [hidx, hσN] at hy
    obtain ⟨h1, h2⟩ := hσ.member t ht as has y hy
    refine ⟨fun a => Or.inl (h1 a), fun hn => ?_⟩
    rw [hidx, htvq]; exact h2 hn
  · -- a frame hole
    intro i hk hi
    rw [hanc, List.reverse_append, List.reverse_reverse] at hi
    rw [hown i]
    by_cases hin : i < u.anc.length
    · -- below the parent's group: the parent's owner
      rw [if_pos hin]
      rw [List.getElem?_append_left (by simpa using hin)] at hi
      obtain ⟨h0, hl, hm, ⟨Ys, hYs⟩, hkf, hland⟩ := hσ.frame i hk hi
      have hGl' : (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length)
          u.grp).reverse.length = u.grp.length := by rw [List.length_reverse, hGl]
      refine ⟨h0, hl, hm, ⟨Ys, ?_⟩, fun dsa' hdsa' => ?_, fun is his y hy => ?_⟩
      · have hle : (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length)
            u.grp).reverse.length ≤ (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length)
            u.grp).reverse.length + u.anc.length - i := by omega
        rw [hanc, List.length_append, List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append,
          show (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp).reverse.length
            + u.anc.length - i - (Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length)
              u.grp).reverse.length = u.anc.length - i by omega, hYs]
      · have hws : ∀ x ∈ hk.key.ds, Expr.WScoped (ctx.hiAt u.anc.length) x := hps i hk hi
        obtain ⟨dsa, hdsaA, rfl⟩ := DenoteMetaSpine.unlift (m := mk.base2) (by rw [hhi']; omega)
          hws hdsa'
        have hlen' : ctx.hiAt u'.anc.length - ctx.hiAt u.anc.length = VS.length := by
          rw [hhi', hVSl]; omega
        rw [htv, hlen', show ctx.hiAt u'.anc.length = ctx.hiAt u.anc.length + VS.length by
          rw [hhi', hVSl], keyFrame_lift]
        exact hkf dsa hdsaA
      · have hlt1 : ctx.hiAt 0 + i < ctx.hiAt u.anc.length := by
          simp only [Ix.Kernel.NestCtx.hiAt] at hA0 ⊢; omega
        have hidx : ctx.hiAt u'.anc.length - 1 - (ctx.hiAt 0 + i)
            = (ctx.hiAt u.anc.length - 1 - (ctx.hiAt 0 + i)) + u.grp.length := by
          rw [hhi']; omega
        rw [hidx, hσN] at hy
        obtain ⟨g1, g2⟩ := hland is his y hy
        refine ⟨fun f => Or.inl (g1 f), fun nf => ?_⟩
        rw [hidx, htvq]
        exact g2 nf
    · -- on the parent's group: the parent
      rw [if_neg hin]
      have hge : u.anc.length ≤ i := Nat.le_of_not_lt hin
      have hilt : i ≤ u'.anc.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_reverse] at this
        rw [hanc]; simp only [List.length_append, List.length_reverse]; omega
      rw [List.getElem?_append_right (by simpa using hge), List.length_reverse] at hi
      have hkmem : hk ∈ Ix.Kernel.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp :=
        List.mem_of_getElem? hi
      have hil : i - u.anc.length < u.grp.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; rwa [hGl] at this
      have hpi : u.grp[i - u.anc.length] ∈ u.grp := List.getElem_mem _
      have hkeq : hk = NestHole.mk ⟨(u.grp[i - u.anc.length]).1, u.key.lvls, u.key.ds⟩
          (ctx.hiAt u.anc.length) := by
        simp only [Ix.Kernel.grpNews, List.getElem?_map, List.getElem?_eq_getElem hil,
          Option.map_some, Option.some.injEq] at hi
        exact hi.symm
      have hsuf := stack_suffix (prog := u'.anc) (X := []) (by rw [hanc, List.nil_append])
        hge hilt
      refine ⟨hb0, hbl, by rw [hub]; exact hkmem, by rw [hub]; exact hsuf,
        fun dsa' hdsa' => ?_, fun is his y hy => ?_⟩
      · exact dyn_ownerFrame H ψ ρ xs hb00 (hub ▸ hu) (prog := u'.anc) (X := [])
          (by rw [hub, hanc, List.nil_append]) (by rw [hub]; exact hkmem) hdsa'
      rw [hnlFr, hdsaE]
      -- the hole's value: the group's
      obtain ⟨mm', hmm', hpm, hidx, -, -, -, -, -, -, hte⟩ :=
        grpMember mk hD hnN hkN H.hcov.find hlps hndl hul hds hdsa (hlenP _) hg hpi
      rw [hψu] at hte
      have hkk : ctx.hiAt u'.anc.length - 1 - (ctx.hiAt 0 + i) < GV.length := by
        rw [hhi', hVl]; simp only [Ix.Kernel.NestCtx.hiAt] at hA0 ⊢; omega
      have hval : consList GV σ (ctx.hiAt u'.anc.length - 1 - (ctx.hiAt 0 + i))
          = D.holeVal ψu ρ' Y mm' := by
        rw [consList_apply_lt GV σ _ hkk,
          show GV.length - 1 - (ctx.hiAt u'.anc.length - 1 - (ctx.hiAt 0 + i))
            = i - u.anc.length by rw [hhi', hVl]; simp only [Ix.Kernel.NestCtx.hiAt]; omega,
          ← hGV]
        simp only [grpVals, List.getElem?_map, List.getElem?_eq_getElem hil, Option.map_some,
          Option.getD_some, hidx]
      rw [hval] at hy
      have hpl := (mk.lfpClause_of_mem hD).parsLen mm' hmm' ψu
      have hdl := DenoteMetaSpine.length_eq hdsa
      have hlenP' := hlenP ψu
      rw [← hψu] at hlenP'
      rw [hψu] at hlenP'
      -- the arity
      have harity := grp_arity mk hD hnN hkN H.hcov.find hg ψu _ hpi
      rw [hidx] at harity
      have hisl : is.length = (D.ids mm' ψu).length := by
        rw [hkeq] at his; simp only at his; omega
      obtain ⟨hfitA, hyY⟩ := holeVal_foldl_mem hisl hy
      -- the fit at the TRUE frame (the index telescope sees no hole)
      have hfitT : SpineFit (keyFrame dsaU (ctx.hiAt u.anc.length)
          (trueVal mpC ctx ψ ρ xs u.anc)) (D.ids mm' ψu) is := by
        rw [← (hte σ (trueVal mpC ctx ψ ρ xs u.anc) hσ.agree).spineFit is, hρ']
        exact hfitA
      have hcomp : nlComp mpC d ns b hk.key.cname = mm' := by
        unfold nlComp; rw [hnlDb, hkeq]; exact hidx
      rw [hcomp, hnlDb, hnlψ, hψ]
      refine ⟨fun _ => Or.inr ⟨rfl, Nat.lt_of_lt_of_le hmm' (mk.lfpClause_of_mem hD).kN,
        tupW_mem hfitT, hyY⟩, fun hnf => absurd hfitT hnf⟩

/-- **Below the frames**: an admissible valuation of a stack, its frame
holes dropped, is admissible for the empty stack (a cache hit's). -/
theorem AdmVal.drop {ψ : LevelParam → Nat} {ρ : Nat → V} {xs : List V} {own : Nat → Nat}
    {G : Nat → Nat → V → V → Prop} {prog : List (NestHole md)} {σ : Nat → V}
    (hσ : AdmVal mk mpC ctx d ns ψ ρ xs own G prog σ) (own' : Nat → Nat) :
    AdmVal mk mpC ctx d ns ψ ρ xs own' G [] (fun q => σ (q + prog.length)) := by
  obtain ⟨VS, hVSl, htv⟩ : ∃ VS : List V, VS.length = prog.length ∧
      trueVal mpC ctx ψ ρ xs prog = consList VS (trueVal mpC ctx ψ ρ xs []) := by
    have := trueVal_append mpC ctx ψ ρ xs prog []
    rw [List.append_nil] at this
    exact ⟨_, by simp, this⟩
  have htvq : ∀ q, trueVal mpC ctx ψ ρ xs prog (q + prog.length)
      = trueVal mpC ctx ψ ρ xs [] q := fun q => by
    rw [htv, ← hVSl]; exact consList_apply_add VS _ q
  have hhi : ctx.hiAt prog.length = ctx.hiAt 0 + prog.length := by
    simp only [Ix.Kernel.NestCtx.hiAt]; omega
  refine ⟨?_, ?_, ?_, fun i hk hi => by simp at hi⟩
  · have := Sat_drop hσ.sat prog.length
    rwa [stackCtx_drop] at this
  · intro p hp
    show σ (p + prog.length) = _
    rw [← htvq]
    simp only [List.length_nil] at hp
    refine hσ.agree _ fun h => hp ?_
    obtain ⟨h1, h2, h3⟩ := h
    rw [hhi] at h1 h2 h3
    exact ⟨by omega, by omega, by omega⟩
  · intro t ht as has y hy
    have hlt0 : ctx.nP + t < ctx.hiAt 0 := by simp only [Ix.Kernel.NestCtx.hiAt]; omega
    have hidx : ctx.hiAt ([] : List (NestHole md)).length - 1 - (ctx.nP + t) + prog.length
        = ctx.hiAt prog.length - 1 - (ctx.nP + t) := by
      simp only [List.length_nil]; omega
    rw [hidx] at hy
    obtain ⟨h1, h2⟩ := hσ.member t ht as has y hy
    refine ⟨h1, fun hn => ?_⟩
    rw [← htvq, hidx]
    exact h2 hn

end Kid

end Ix.Kernel.Model
