module

public import IxCK.Kernel.Verify.Frontend.InModelGenNestedKit
import IxCK.Kernel.Verify.Frontend.InModelGenNestedUnpack
import IxCK.Kernel.Verify.Frontend.InModelGenNestedRec
import IxCK.Kernel.Verify.Frontend.InModelGenNestedIotaProj

@[expose] public section

namespace Ix.Kernel.Frontend.InModel

open Ix.Kernel

variable {md md' : Mode} {P : KeyScope md} {f : md.Id → md'.Id}

-- The elaboration budget: one theorem walks all of `genNested` (about 990 lines of
-- generator, each emitted term descended by `rg`); genMutual's 4000000 ran out at the
-- last step (the projection artifacts). It bounds elaboration only, as does the first
-- `simp`'s step bound (it inlines every `let` of the generator).
set_option maxHeartbeats 20000000 in
theorem genNested_mapKeys (hP : P.Pre) (hf : InjOn f P) {ctx : Ctx md} {ctx' : Ctx md'}
    (hctx : CtxAgree f P ctx ctx') {b : BlockRec md} (hb : b.Good P) :
    ExRel (fun ds ds' => ds' = ds.map (Declaration.mapKeys f))
      (genNested ctx b) (genNested ctx' (b.mapKeys f)) := by
  obtain ⟨types, ctors, recs⟩ := b
  obtain ⟨hty, hct, hrc⟩ := hb
  unfold genNested
  simp (config := { maxSteps := 2000000, zeta := false, zetaHave := false }) only [← Bool.cond_eq_ite, except_throw_bind]
  simp (config := { maxSteps := 2000000, zeta := false, zetaHave := false }) only [BlockRec.mapKeys_types, BlockRec.mapKeys_ctors,
    BlockRec.mapKeys_recs, List.length_map]
  cases types with
  | nil => exact ExRel.throw'
  | cons t0 rest =>
  have ht0 := hty t0 List.mem_cons_self
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [List.map_cons, IndTypeRec.mapKeys_cv, ConstantVal.mapKeys_name,
    ConstantVal.mapKeys_levelParams, ConstantVal.mapKeys_type, IndTypeRec.mapKeys_nP,
    IndTypeRec.mapKeys_nIdx, List.length_cons]
  have hl : ListRel (fun x x' => x' = IndTypeRec.mapKeys f x ∧ x.Good P) (t0 :: rest)
      (t0.mapKeys f :: rest.map (IndTypeRec.mapKeys f)) := ListRel.of_map (l := t0 :: rest) hty
  refine ExRel.bind (S := fun _ _ => True) (ExRel.forIn_list hl trivial fun t t' _ _ ht _ => ?_)
    fun _ _ _ => ?_
  · obtain ⟨rfl, htg⟩ := ht
    simp (config := { zeta := false, zetaHave := false }) only [IndTypeRec.mapKeys_cv, ConstantVal.mapKeys_levelParams, IndTypeRec.mapKeys_nP]
    exact ExRel.cond rfl (fun _ => ExRel.pure' trivial) (fun _ => ExRel.throw')
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Expr.stripPis_mapKeys]
  cases hs : Expr.stripPis (t0.nP + t0.nIdx) t0.cv.type with
  | none => first | exact ExRel.throw' | (simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exact ExRel.throw')
  | some q =>
  obtain ⟨pbs0, body⟩ := q
  have hpbs := Expr.stripPis_good ht0.1.2 hs
  cases body with
  | sort u => ?_
  | _ => exact ExRel.throw'
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele, Expr.mapKeys]
  refine ExRel.bind (S := fun _ _ => True) (ExRel.forIn_list hl trivial fun t t' _ _ ht _ => ?_)
    fun _ _ _ => ?_
  · obtain ⟨rfl, htg⟩ := ht
    simp (config := { zeta := false, zetaHave := false }) only [IndTypeRec.mapKeys_nIdx, IndTypeRec.mapKeys_cv, ConstantVal.mapKeys_type,
      Expr.stripPis_mapKeys]
    cases Expr.stripPis (t0.nP + t.nIdx) t.cv.type with
    | none => exact ExRel.throw'
    | some q =>
      obtain ⟨_, body⟩ := q
      cases body <;> first | exact ExRel.throw' | exact ExRel.pure' trivial
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [List.getElem?_map]
  cases hr0 : recs[0]? with
  | none => first | exact ExRel.throw' | (simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exact ExRel.throw')
  | some r0 =>
  have hr0g := hrc r0 (List.mem_of_getElem? hr0)
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Option.map_some, IndRecRec.mapKeys_nM, IndRecRec.mapKeys_nm, IndRecRec.mapKeys_cv,
    ConstantVal.mapKeys_type, ConstantVal.mapKeys_levelParams]
  refine ExRel.ite Iff.rfl (fun hM => ?_) (fun _ => ExRel.throw')
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Expr.stripPis_mapKeys]
  cases hp1 : Expr.stripPis t0.nP r0.cv.type with
  | none => first | exact ExRel.throw' | (simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exact ExRel.throw')
  | some q =>
  obtain ⟨_, afterP⟩ := q
  have hP1 := Expr.stripPis_good hr0g.1.2 hp1
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele, Expr.stripPis_mapKeys]
  cases hp2 : Expr.stripPis r0.nM afterP with
  | none => first | exact ExRel.throw' | (simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exact ExRel.throw')
  | some q =>
  obtain ⟨motiveBs, afterM⟩ := q
  have hP2 := Expr.stripPis_good hP1.2 hp2
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele, Expr.stripPis_mapKeys]
  cases hp3 : Expr.stripPis r0.nm afterM with
  | none => first | exact ExRel.throw' | (simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exact ExRel.throw')
  | some q =>
  obtain ⟨minorBs, _⟩ := q
  have hP3 := Expr.stripPis_good hP2.2 hp3
  simp (config := { maxSteps := 400000, zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele]
  have hmot : (Expr.mapBinders f motiveBs).map (fun x => x.1) =
      (motiveBs.map (fun x => x.1)).map (Expr.mapKeys f) := by
    simp [Expr.mapBinders, List.map_map, Function.comp_def]
  rw [hmot, ← List.map_cons]
  refine ExRel.bind (readMems_mapKeys hf _ _ hty (Expr.goodList_map fun b hb => hP2.1 b hb))
    fun mems mems' hm => ?_
  obtain ⟨rfl, hmG⟩ := hm
  -- the auxiliary-member check answers alike (`nestedAuxOk_mapKeys`)
  have hchk := nestedAuxOk_mapKeys hf hctx t0.nP (types := t0 :: rest) hty hct hrc hmG
  refine ExRel.cond hchk.symm (fun _ => ?_) (fun _ => ExRel.throw')
  refine ExRel.bind (S := fun _ _ => True)
    (ExRel.forIn_list (ListRel.of_map hmG) trivial fun mem mem' _ _ hmem _ => ?_) fun _ _ _ => ?_
  · obtain ⟨rfl, hmemG⟩ := hmem
    simp (config := { zeta := false, zetaHave := false }) only [Mem.mapKeys_tag, Mem.mapKeys_nIdx]
    cases hrr : recs[mem.tag]? with
    | none => exact ExRel.throw_bind
    | some rr =>
    simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, pure_bind, IndRecRec.mapKeys_nP, IndRecRec.mapKeys_nM,
      IndRecRec.mapKeys_nm, IndRecRec.mapKeys_nI, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_levelParams]
    refine ExRel.cond rfl (fun _ => ?_) (fun _ => ExRel.throw')
    exact ExRel.cond rfl (fun _ => ExRel.pure' trivial) (fun _ => ExRel.throw')
  have hpbsEq : piBinders (List.take t0.nP (Expr.mapBinders f pbs0)) =
      (piBinders (List.take t0.nP pbs0)).map (Expr.mapKeys f) := by
    simp [piBinders, Expr.mapBinders, ← List.map_take, List.map_map, Function.comp_def]
  have hminEq : (Expr.mapBinders f minorBs).map (fun x => x.1) =
      (minorBs.map (fun x => x.1)).map (Expr.mapKeys f) := by
    simp [Expr.mapBinders, List.map_map, Function.comp_def]
  rw [hpbsEq, hminEq]
  refine ExRel.bind (readCtors_mapKeys hf ?hfamG _ (Expr.goodList_map fun b hb => hP3.1 b hb) ?hnF)
    fun cs cs' hcs => ?_
  case hfamG =>
    exact ⟨ht0.1.1, Expr.goodList_piBinders (Expr.BindersGood.take hpbs.1 _), hmG, (fun _ h => nomatch h)⟩
  case hnF =>
    intro k hk mem
    rw [find?_map_congr (p := fun x => x.tag == mem) fun x _ => rfl]
    cases List.find? (fun x => x.tag == mem) mems with
    | none => exact ExRel.throw'
    | some memR =>
      simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, Mem.mapKeys_real?, Mem.mapKeys_tag]
      cases memR.real? with
      | some _ =>
        simp (config := { zeta := false, zetaHave := false }) only []
        rw [find?_map_congr (p := fun x => x.cv.name == k) fun c hc => by
          simp (config := { zeta := false, zetaHave := false }) only [IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_name]
          exact Key.map_beq hf (hct c hc).1 hk]
        cases List.find? (fun x => x.cv.name == k) ctors with
        | none => exact ExRel.throw'
        | some c => exact ExRel.pure' rfl
      | none =>
        simp (config := { zeta := false, zetaHave := false }) only []
        cases hrr : recs[memR.tag]? with
        | none => exact ExRel.throw_bind
        | some rr =>
        have hrrG := hrc rr (List.mem_of_getElem? hrr)
        simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, pure_bind, IndRecRec.mapKeys_rules, IndRecRec.mapKeys_cv]
        rw [find?_map_congr (p := fun x => x.ctor == k) fun x hx => by
          simp (config := { zeta := false, zetaHave := false }) only [RecRule.mapKeys]
          exact Key.map_beq hf (hrrG.2 x hx).1 hk]
        cases List.find? (fun x => x.ctor == k) rr.rules with
        | none => exact ExRel.throw'
        | some rule => exact ExRel.pure' rfl
  obtain ⟨rfl, hcsG⟩ := hcs
  refine ExRel.cond (by simp only [List.length_map]) (fun _ => ?_) (fun _ => by exrel_throw)
  refine ExRel.bind (S := fun _ _ => True) (ExRel.forIn_same trivial fun m _ _ hm _ => ?_)
    fun _ _ _ => ?_
  · have hm' : m < (t0 :: rest).length := List.mem_range.mp hm
    have hT := hty _ (getD_mem_of_lt hm' default)
    simp only [getD_map_of_lt hm' default default,
      IndTypeRec.mapKeys_ctors, IndTypeRec.mapKeys_cv, ConstantVal.mapKeys_name]
    refine ExRel.cond ?cm (fun _ => ?_) (fun _ => ?_)
    case cm =>
      rw [List.filter_map, show ((fun x : ACtor md' => x.mem == m) ∘ ACtor.mapKeys f) =
          (fun x : ACtor md => x.mem == m) from rfl, List.map_map,
        show ((fun x : ACtor md' => x.cname) ∘ ACtor.mapKeys f) = (Key.map f ∘ fun x : ACtor md => x.cname)
          from rfl, ← List.map_map,
        keyList_map_beq hf (fun k hk => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
          exact (hcsG c (List.mem_filter.mp hc).1).1) hT.2]
    · exact ExRel.pure' trivial
    · exrel_throw
  rw [List.filter_map, show ((fun x : Mem md' => x.real?.isNone) ∘ Mem.mapKeys f) =
    (fun x : Mem md => x.real?.isNone) from rfl]
  have hmimG : ∀ m ∈ List.filter (fun x => x.real?.isNone) mems, m.Good P :=
    fun m hm => hmG m (List.mem_filter.mp hm).1
  refine ExRel.bind (S := fun (gs : List (Group md)) gs' => gs' = gs.map (Group.mapKeys f) ∧
      ∀ g ∈ gs, g.Good P)
    (ExRel.forIn_list (ListRel.mergeSort_map ?hle hmimG) ⟨rfl, (fun _ h => nomatch h)⟩
      fun mem mem' gs gs' hmem hgs => ?_) fun gs gs' hgs => ?_
  case hle =>
    intro a ha b hb
    simp (config := { zeta := false, zetaHave := false }) only [Mem.mapKeys_I, hctx.blocks a.I (hmimG a ha).1, hctx.blocks b.I (hmimG b hb).1]
    rw [decide_eq_decide]
    cases ctx.blocks a.I <;> cases ctx.blocks b.I <;> simp [List.getElem?_map] <;> exact Iff.rfl
  · obtain ⟨rfl, hmemG⟩ := hmem
    obtain ⟨rfl, hgsG⟩ := hgs
    simp only [List.any_map, Mem.mapKeys_tag, Function.comp_def,
      Group.mapKeys_tags, Mem.mapKeys_I, hctx.blocks mem.I hmemG.1]
    refine ExRel.cond rfl (fun _ => ?_) (fun _ => ?_)
    · exact ExRel.pure' ⟨rfl, hgsG⟩
    cases hcb : ctx.blocks mem.I with
    | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
    | some cb =>
    have hcbG := hctx.blocksGood mem.I hmemG.1 cb hcb
    simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, BlockRec.mapKeys_types, BlockRec.mapKeys_recs,
      getD_map_default IndTypeRec.mapKeys_default, IndTypeRec.mapKeys_nP, IndTypeRec.mapKeys_cv,
      ConstantVal.mapKeys_levelParams, ConstantVal.mapKeys_name, Mem.mapKeys_pins, Mem.mapKeys_lv,
      List.length_map, List.getElem?_map]
    refine ExRel.cond rfl (fun _ => ?_) (fun _ => by exrel_throw)
    refine ExRel.cond rfl (fun _ => ?_) (fun _ => by exrel_throw)
    cases hrI : cb.recs[0]? with
    | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
    | some rI =>
    have hrIG := hcbG.2.2 rI (List.mem_of_getElem? hrI)
    simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_type, IndRecRec.mapKeys_nM,
      Expr.stripPis_mapKeys]
    cases hq1 : Expr.stripPis (cb.types.getD 0 default).nP rI.cv.type with
    | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
    | some q =>
    obtain ⟨_, afterPI⟩ := q
    have hq1G := Expr.stripPis_good hrIG.1.2 hq1
    simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele, Expr.stripPis_mapKeys]
    cases hq2 : Expr.stripPis rI.nM afterPI with
    | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
    | some q =>
    obtain ⟨motivesI, _⟩ := q
    have hq2G := Expr.stripPis_good hq1G.2 hq2
    simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele]
    rw [show (Expr.mapBinders f motivesI).map (fun x => x.1) =
        (motivesI.map (fun x => x.1)).map (Expr.mapKeys f) by
      simp [Expr.mapBinders, List.map_map, Function.comp_def]]
    refine ExRel.bind (readMems_mapKeys hf _ _ hcbG.1 (Expr.goodList_map fun b hb => hq2G.1 b hb))
      fun memsI memsI' hmI => ?_
    obtain ⟨rfl, hmIG⟩ := hmI
    have hcI0G : (cb.types.getD 0 default).Good P := by
      rw [List.getD_eq_getElem?_getD]
      cases h : cb.types[0]? with
      | none => exact ⟨⟨hP _ (by decide), trivial⟩, (fun _ h => nomatch h)⟩
      | some t => exact hcbG.1 t (List.mem_of_getElem? h)
    refine ExRel.bind (S := fun (s : List Nat × List (Key md)) s' =>
        s'.1 = s.1 ∧ s'.2 = s.2.map (Key.map f) ∧ ∀ k ∈ s.2, k.Good P)
      (ExRel.forIn_list (ListRel.of_map (G := fun m => m.Good P ∧ m ∈ memsI) fun m hm => ⟨hmIG m hm, hm⟩)
        ⟨rfl, rfl, (fun _ h => nomatch h)⟩ fun memI memI' s s' hmemI hs => ?_) fun s s' hs => ?_
    · obtain ⟨rfl, hmemIG, -⟩ := hmemI
      obtain ⟨tags, rns⟩ := s
      obtain ⟨tags', rns'⟩ := s'
      obtain ⟨h1, h2, hrnG⟩ := hs
      simp only at h1 h2 hrnG
      subst h1 h2
      generalize hc : carrierAt _ memI memI.nIdx (varsAt 0 memI.nIdx) false = carrI
      have hcG : carrI.Good P := hc ▸ carrierAt_good hmemIG (Expr.goodList_varsAt _ _) false
      have h3 := congrArg (Expr.mapKeys f) hc
      rw [← carrierAt_mapKeys hf ⟨hcI0G.1.1, by simp [Expr.GoodList], hmIG, by simp⟩
        hmemIG] at h3
      simp only [Family.mapKeys, List.map_nil, varsAt_mapKeys] at h3
      simp (config := { zeta := false, zetaHave := false }) only [Mem.mapKeys_nIdx]
      rw [h3, ← Expr.mapKeys_instantiateLevelParams]
      generalize hsp : substParams memI.nIdx (cb.types.getD 0 default).nP
        (List.map (fun x => Expr.liftLooseBVars memI.nIdx 0 x) mem.pins)
        (Expr.instantiateLevelParams (cb.types.getD 0 default).cv.levelParams mem.lv carrI) = E
      have hEG : E.Good P := hsp ▸ substParams_good
        (Expr.goodList_map fun p hp => Expr.Good.liftLooseBVars (hmemG.2.1 p hp) _ _)
        (Expr.Good.instantiateLevelParams hcG _ _)
      have h4 := congrArg (Expr.mapKeys f) hsp
      rw [← substParams_mapKeys] at h4
      simp only [List.map_map, Function.comp_def, Expr.mapKeys_liftLooseBVars] at h4 ⊢
      rw [h4]
      generalize hmc : matchCarrier _ memI.nIdx E = mc
      have h5 := congrArg (Option.map fun p => (p.1, p.2.map (Expr.mapKeys f))) hmc
      rw [← matchCarrier_mapKeys hf (fam := ⟨t0.cv.name, t0.cv.levelParams, t0.nP,
        piBinders (List.take t0.nP pbs0), u, rest.length + 1, mems, cs, _, _⟩)
        ⟨ht0.1.1, Expr.goodList_piBinders (Expr.BindersGood.take hpbs.1 _), hmG, hcsG⟩ _ hEG] at h5
      simp only [Family.mapKeys] at h5
      rw [h5]
      cases mc with
      | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
      | some p =>
      obtain ⟨t, idx⟩ := p
      simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, Mem.mapKeys_tag]
      cases hrIm : cb.recs[memI.tag]? with
      | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
      | some rIm =>
      have hrImG := hcbG.2.2 rIm (List.mem_of_getElem? hrIm)
      simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_name]
      refine ExRel.pure' ⟨rfl, by simp, fun k hk => ?_⟩
      rcases List.mem_append.mp hk with hk | hk
      · exact hrnG k hk
      · rw [List.mem_singleton.mp hk]; exact hrImG.1.1
    · obtain ⟨tags, rns⟩ := s
      obtain ⟨tags', rns'⟩ := s'
      obtain ⟨h1, h2, hrnG⟩ := hs
      simp only at h1 h2 hrnG
      subst h1 h2
      simp (config := { zeta := false, zetaHave := false }) only [ConstantVal.mapKeys_levelParams]
      refine ExRel.cond rfl (fun _ => by exrel_throw) (fun _ => ?_)
      refine ExRel.pure' ⟨by simp [Group.mapKeys], fun g hg => ?_⟩
      rcases List.mem_append.mp hg with hg | hg
      · exact hgsG g hg
      · rw [List.mem_singleton.mp hg]; exact ⟨hrnG, hmemG.2.1⟩
  · obtain ⟨rfl, hgsG⟩ := hgs
    refine ExRel.bind (S := fun (s : List (Group md) × List (Group md) × Bool) s' =>
        s'.1 = s.1.map (Group.mapKeys f) ∧ s'.2.1 = s.2.1.map (Group.mapKeys f) ∧ s'.2.2 = s.2.2 ∧
          (∀ g ∈ s.1, g.Good P) ∧ ∀ g ∈ s.2.1, g.Good P)
      (ExRel.loopForIn (fun s => s.2.1.length + (if s.2.2 then 1 else 0)) ?hstep _ _ _
        (Nat.lt_succ_self _) ⟨rfl, rfl, rfl, (fun _ h => nomatch h), hgsG⟩) fun s s' hs => ?_
    case hstep =>
      intro a b hab
      obtain ⟨o, p, pr⟩ := a
      obtain ⟨o', p', pr'⟩ := b
      obtain ⟨h1, h2, h3, hoG, hpG⟩ := hab
      simp only at h1 h2 h3 hoG hpG
      subst h1 h2 h3
      simp only [List.isEmpty_map]
      refine ExRel.cond rfl (fun hc => ?_) (fun _ => ExRel.pure' ⟨rfl, rfl, rfl, hoG, hpG⟩)
      have hpr : pr' = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
      refine ExRel.bind (S := fun (s : List (Group md) × List (Group md) × Bool) s' =>
          (s'.1 = s.1.map (Group.mapKeys f) ∧ s'.2.1 = s.2.1.map (Group.mapKeys f) ∧ s'.2.2 = s.2.2 ∧
            (∀ g ∈ s.1, g.Good P) ∧ ∀ g ∈ s.2.1, g.Good P) ∧
          s.2.1.Sublist p ∧ (s.2.2 = true → s.2.1.length < p.length))
        (ExRel.forIn_list (ListRel.of_map (G := fun g => g.Good P ∧ g ∈ p) fun g hg => ⟨hpG g hg, hg⟩)
          ⟨⟨rfl, rfl, rfl, hoG, hpG⟩, List.Sublist.refl p, fun h => nomatch h⟩
          fun g g' s s' hg hs => ?_) fun s s' hs => ?_
      · obtain ⟨rfl, hgG, hgp⟩ := hg
        obtain ⟨o2, p2, pr2⟩ := s
        obtain ⟨o2', p2', pr2'⟩ := s'
        obtain ⟨⟨h1, h2, h3, ho2G, hp2G⟩, hsub, hlen⟩ := hs
        simp only at h1 h2 h3 ho2G hp2G hsub hlen
        subst h1 h2 h3
        refine ExRel.cond ?cdep (fun _ => ?_) (fun _ => ?_)
        case cdep =>
          simp [Group.mapKeys_tags, List.filter_map, List.foldl_map, List.any_map, Function.comp_def] <;> rfl
        · refine ExRel.pure' ⟨⟨by simp, by simp [List.filter_map, Function.comp_def], rfl,
            fun x hx => ?_, fun x hx => hp2G x (List.mem_filter.mp hx).1⟩,
            (List.filter_sublist).trans hsub, fun _ => ?_⟩
          · rcases List.mem_append.mp hx with hx | hx
            · exact ho2G x hx
            · rw [List.mem_singleton.mp hx]; exact hgG
          · by_cases hl : p2.length < p.length
            · exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hl
            · have heq : p2 = p := hsub.eq_of_length (by have := hsub.length_le; omega)
              subst heq
              exact length_filter_lt_of_mem hgp (by simp)
        · exact ExRel.pure' ⟨⟨rfl, rfl, rfl, ho2G, hp2G⟩, hsub, hlen⟩
      · obtain ⟨o2, p2, pr2⟩ := s
        obtain ⟨o2', p2', pr2'⟩ := s'
        obtain ⟨⟨h1, h2, h3, ho2G, hp2G⟩, hsub, hlen⟩ := hs
        simp only at h1 h2 h3 ho2G hp2G hsub hlen
        subst h1 h2 h3
        refine ExRel.pure' ⟨⟨rfl, rfl, rfl, ho2G, hp2G⟩, ?_⟩
        simp (config := { zeta := false, zetaHave := false }) only [hpr, if_true]
        have := hsub.length_le
        cases pr2'
        · simp (config := { zeta := false, zetaHave := false }) only [Bool.false_eq_true, if_false]; omega
        · simp (config := { zeta := false, zetaHave := false }) only [if_true]; have := hlen rfl; omega
    obtain ⟨o, p, pr⟩ := s
    obtain ⟨o', p', pr'⟩ := s'
    obtain ⟨h1, h2, h3, hoG, hpG⟩ := hs
    simp only at h1 h2 h3 hoG hpG
    subst h1 h2 h3
    refine ExRel.cond (by simp only [List.isEmpty_map]) (fun _ => ?_) (fun _ => by exrel_throw)
    refine ExRel.cond rfl (fun _ => by exrel_throw) (fun _ => ?_)
    have hbnG : ∀ k ∈ (t0.cv.name :: List.map (fun x => x.cv.name) rest ++
        List.map (fun x => x.cv.name) ctors ++ List.map (fun x => x.cv.name) recs), k.Good P := by
      intro k hk
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hk
      rcases hk with ((rfl | ⟨t, ht, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨r, hr, rfl⟩
      · exact ht0.1.1
      · exact (hty t (List.mem_cons_of_mem _ ht)).1.1
      · exact (hct c hc).1
      · exact (hrc r hr).1.1
    have hbn : (Key.map f t0.cv.name ::
        List.map (fun x => x.cv.name) (List.map (IndTypeRec.mapKeys f) rest) ++
        List.map (fun x => x.cv.name) (List.map (IndCtorRec.mapKeys f) ctors) ++
        List.map (fun x => x.cv.name) (List.map (IndRecRec.mapKeys f) recs)) =
        (t0.cv.name :: List.map (fun x => x.cv.name) rest ++
          List.map (fun x => x.cv.name) ctors ++ List.map (fun x => x.cv.name) recs).map
          (Key.map f) := by
      simp [List.map_map, Function.comp_def]
    rw [hbn]
    generalize (t0.cv.name :: List.map (fun x => x.cv.name) rest ++
      List.map (fun x => x.cv.name) ctors ++ List.map (fun x => x.cv.name) recs) = bn at hbnG ⊢
    -- binder sorts for reflexive mimic fields (`ctorSorts`)
    refine ExRel.bind (S := Eq) (ExRel.forIn_list (ListRel.of_map hcsG) rfl fun c c' csS csS' hc hcsS => ?_)
      fun ctorSorts ctorSorts' hctorSorts => ?_
    · obtain ⟨rfl, hcG⟩ := hc
      subst hcsS
      simp (config := { zeta := false, zetaHave := false }) only [ACtor.mapKeys_nF, ACtor.mapKeys_teles, ACtor.mapKeys_kinds]
      refine ExRel.bind (S := Eq) (ExRel.forIn_same rfl fun i fS fS' _ hfS => ?_)
        fun fS fS' hfS => by subst hfS; exact ExRel.pure' rfl
      subst hfS
      refine ExRel.cond rfl (fun _ => ?_) (fun _ => ExRel.pure' rfl)
      have htd : RGL P f (teleDoms c i) (teleDoms (c.mapKeys f) i) := RGL.tele hcG i
      have hmd : RGL P f
          ((List.range c.nF).map fun i => Expr.renameConsts (fun x => bif bn.contains x then modelName x else x)
            (c.doms.getD i default))
          ((List.range c.nF).map fun i => Expr.renameConsts (fun x =>
            bif (List.map (Key.map f) bn).contains x then modelName x else x)
            ((c.mapKeys f).doms.getD i default)) :=
        RGL.map rfl fun k _ => RG.rn hf hbnG (RG.dom hcG k)
      refine ExRel.bind (S := Eq) (ExRel.forIn_same rfl fun j ls ls' _ hls => ?_)
        fun ls ls' hls => by subst hls; exact ExRel.pure' rfl
      subst hls
      refine ExRel.bind (S := Eq) (ExRel.refl (congrArg Except.toOption
        (Eq.symm (sortOf_mapKeysOn' hP (tblOn_local hf hctx.tbl ?hgt ?hgtG) ?hC ?hE ?h1 ?h2))))
        fun x x' hx => ?_
      case hgt =>
        simp (config := { zeta := false, zetaHave := false }) only [List.map_cons, List.map_append, List.map_map]
        refine append_congr' (cons_congr' rfl (List.map_congr_left fun t _ => rfl))
          (List.map_congr_left fun c'' hc'' => ?_)
        simp (config := { zeta := false, zetaHave := false }) only [Function.comp_apply, IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_name,
          ConstantVal.mapKeys_type, RG.rn_map_bif hf hbnG (hct c'' hc'').2]
        rfl
      case hgtG =>
        intro x hx
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with (rfl | ⟨t, ht, rfl⟩) | ⟨c'', hc'', rfl⟩
        · exact ⟨ht0.1.1, ht0.1.2⟩
        · exact (hty t (List.mem_cons_of_mem _ ht)).1
        · exact ⟨(hct c'' hc'').1, rn_good (hct c'' hc'').2⟩
      case hC =>
        intro x hx
        simp only [List.mem_reverse, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact Expr.goodList_piBinders (Expr.BindersGood.take hpbs.1 _) x hx
        · exact hmd.2 x (List.mem_of_mem_take hx)
        · exact htd.2 x (List.mem_of_mem_take hx)
      case hE => exact Expr.GoodList.getD_default htd.2 j
      case h1 =>
        simp (config := { zeta := false, zetaHave := false }) only [List.map_reverse, List.map_append, List.map_take, hmd.1, htd.1]
      case h2 =>
        rw [htd.1, getD_mapKeys_default]
      subst hx
      cases x with
      | none => exrel_throw
      | some ℓ => exact ExRel.pure' rfl
    subst hctorSorts
    refine ExRel.bind (S := Eq) (ExRel.forIn_list (ListRel.of_map hmG) rfl fun mem mem' W W' hmem hW => ?_)
      fun W W' hW => ?_
    · obtain ⟨rfl, hmemG⟩ := hmem
      subst hW
      refine ExRel.bind (S := Eq) (ExRel.forIn_same rfl fun j W W' _ hW => ?_) fun W W' hW => ExRel.pure' hW
      subst hW
      simp only [Mem.mapKeys_idxBs, getD_mapKeys_default]
      rw [RG.rn_map_bif hf hbnG (Expr.GoodList.getD_default hmemG.2.2 j)]
      rw [idxSort_mapKeysOn' hP hctx.tbl
        (ctx := (piBinders (List.take t0.nP pbs0) ++ List.take j mem.idxBs).reverse) ?g1 ?g2 ?g3 rfl]
      case g1 =>
        intro x hx
        simp only [List.mem_reverse, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Expr.goodList_piBinders (Expr.BindersGood.take hpbs.1 _) x hx
        · exact hmemG.2.2 x (List.mem_of_mem_take hx)
      case g2 => exact rn_good (Expr.GoodList.getD_default hmemG.2.2 j)
      case g3 => simp (config := { zeta := false, zetaHave := false }) only [List.map_reverse, List.map_append, List.map_take]
      refine ExRel.bind (S := Eq) (ExRel.refl rfl) fun x x' hx => ?_
      subst hx
      cases x with
      | none => exrel_throw
      | some ℓ => exact ExRel.pure' rfl
    · subst hW
      generalize hFAM : (⟨t0.cv.name, t0.cv.levelParams, t0.nP, _, u, _, mems, cs, _, _⟩ : Family md) = FAM
      generalize hFAM' : (⟨Key.map f t0.cv.name, t0.cv.levelParams, t0.nP, _, u, _,
        List.map (Mem.mapKeys f) mems, List.map (ACtor.mapKeys f) cs, _, _⟩ : Family md') = FAM'
      have hFF : FAM' = FAM.mapKeys f := by rw [← hFAM, ← hFAM']; rfl
      subst hFF
      have hFAMG : FAM.Good P := by
        rw [← hFAM]
        exact ⟨ht0.1.1, Expr.goodList_piBinders (Expr.BindersGood.take hpbs.1 _), hmG, hcsG⟩
      -- the eliminator's level parameters, through the family
      have hlg := congrArg Family.large hFAM
      have heg := congrArg Family.elim hFAM
      dsimp only at hlg heg
      rw [hlg, heg]
      generalize (bif FAM.large then FAM.elim else freshLevelParam t0.cv.levelParams) = elimTag
      have hTG : t0.cv.name.Good P := ht0.1.1
      have hpbsG : Expr.GoodList P (piBinders (List.take t0.nP pbs0)) :=
        Expr.goodList_piBinders (Expr.BindersGood.take hpbs.1 _)
      have hmD : ∀ t, (mems.getD t default).Good P := by
        intro t
        rw [List.getD_eq_getElem?_getD]
        cases h : mems[t]? with
        | none => exact ⟨hP _ (by decide), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        | some m => exact hmG m (List.mem_of_getElem? h)
      have hcsn : cs.length = r0.nm := by simpa using ‹(cs.length == r0.nm) = true›
      -- 1. the tag block
      refine ExRel.bind (by rw [replacePiBody_sort_mapKeys]; exact ExRel.need (G := fun _ => True) _ _ fun _ _ => trivial) fun tagTy tagTy' htt => ?_
      obtain ⟨rfl, -⟩ := htt
      refine ExRel.bind (S := ListRel fun c c' => c' = (c.1.map f, c.2.1, c.2.2.1.mapKeys f, c.2.2.2) ∧ True)
        (ExRel.mapM (ListRel.of_map hmG) fun mem mem' hmem => ?_) fun tagCtors tagCtors' htc => ?_
      · obtain ⟨rfl, hmemG⟩ := hmem
        refine ExRel.bind (ExRel.need_rpb (P := P) _ _ _ ?_) fun ty ty' hty => ?_
        · rg
        obtain ⟨rfl, -⟩ := hty
        exact ExRel.pure' ⟨rfl, trivial⟩
      obtain ⟨rfl, -⟩ := forall₂_map_eq htc
      rw [show (tagCtors.map fun c => (c.1.map f, c.2.1, c.2.2.1.mapKeys f, c.2.2.2)) = c4m f tagCtors
        from rfl]
      rw [recTy_tag_map]
      refine ExRel.bind (ExRel.need (G := fun _ => True) _ _ fun _ _ => trivial)
        fun tagRecTy tagRecTy' htr => ?_
      obtain ⟨rfl, -⟩ := htr
      refine ExRel.bind (S := ListRel fun r r' => r' = RecRule.mapKeys f r ∧ True)
        (ExRel.mapM (ListRel.of_map hmG) fun mem mem' hmem => ?_) fun tagRules tagRules' htru => ?_
      · obtain ⟨rfl, -⟩ := hmem
        rw [recRhs_tag_map]
        refine ExRel.bind (ExRel.need (G := fun _ => True) _ _ fun _ _ => trivial) fun rhs rhs' hrh => ?_
        obtain ⟨rfl, -⟩ := hrh
        exact ExRel.pure' ⟨rfl, trivial⟩
      obtain ⟨rfl, -⟩ := forall₂_map_eq htru
      -- 2. the auxiliary family
      rw [auxTyBody_map, Expr.replacePiBody_mapKeys]
      refine ExRel.bind (ExRel.need (G := fun _ => True) _ _ fun _ _ => trivial) fun auxTy auxTy' hat => ?_
      obtain ⟨rfl, -⟩ := hat
      refine ExRel.bind (S := fun xs xs' => ListRel (fun c c' =>
          c' = (c.1.map f, c.2.1, c.2.2.1.mapKeys f, c.2.2.2) ∧ True) xs xs' ∧ xs.length = cs.length)
        (ExRel.mapM_len (ListRel.of_map hcsG) fun c c' hc => ?_) fun auxCtors auxCtors' hac => ?_
      · obtain ⟨rfl, hcG⟩ := hc
        refine ExRel.bind (ExRel.need_rpb (P := P) _ _ _ ?_) fun ty ty' hty => ?_
        · rg
        obtain ⟨rfl, -⟩ := hty
        exact ExRel.pure' ⟨rfl, trivial⟩
      obtain ⟨hac, hlen⟩ := hac
      obtain ⟨rfl, -⟩ := forall₂_map_eq hac
      rw [show (auxCtors.map fun c => (c.1.map f, c.2.1, c.2.2.1.mapKeys f, c.2.2.2)) = c4m f auxCtors
        from rfl]
      rw [recTy_aux_map]
      refine ExRel.bind (ExRel.need (G := fun _ => True) _ _ fun _ _ => trivial)
        fun auxRecTy auxRecTy' har => ?_
      obtain ⟨rfl, -⟩ := har
      refine ExRel.bind (S := ListRel fun r r' => r' = RecRule.mapKeys f r ∧ True)
        (ExRel.mapM_same fun j hj => ?_) fun auxRules auxRules' haru => ?_
      · rw [recRhs_aux_map]
        refine ExRel.bind (ExRel.need (G := fun _ => True) _ _ fun _ _ => trivial) fun rhs rhs' hrh => ?_
        obtain ⟨rfl, -⟩ := hrh
        have hj' : j < auxCtors.length := by have := List.mem_range.mp hj; omega
        rw [c4m_getD hj']
        exact ExRel.pure' ⟨rfl, trivial⟩
      obtain ⟨rfl, -⟩ := forall₂_map_eq haru
      -- 2b. the member models
      refine ExRel.bind (S := PS P f) (ExRel.forIn_same ?init fun m s s' hm hs => ?_) fun s s' hs => ?_
      case init =>
        refine ⟨?_, rfl, fun _ h => nomatch h⟩
        simp [Declaration.mapKeys, ConstantInfo.mapKeys, ConstantVal.mapKeys, IndCaps.mapKeys,
          List.map_append, List.map_map, Function.comp_def]
      · have hm' : m < (t0 :: rest).length := List.mem_range.mp hm
        have hT := hty _ (getD_mem_of_lt hm' default)
        simp only [getD_map_of_lt hm' default default, IndTypeRec.mapKeys_nIdx,
          IndTypeRec.mapKeys_cv, ConstantVal.mapKeys_type, ConstantVal.mapKeys_name]
        refine ExRel.bind (ExRel.need_pis (G := fun a => a.Good P) _ _ _ ?hb ?hG) fun v v' hv => ?_
        case hb => exact (RG.aux hFAMG _ _ (RGL.vars _ _)).1
        case hG =>
          intro a ha
          exact Expr.pisToLams_good hT.1.2 (auxAt_good hFAMG (Expr.goodList_varsAt' _ _)) ha
        obtain ⟨rfl, hvG⟩ := hv
        exact ExRel.pure' (PS.push hf hctx hs (by rfl) (by exact hT.1.1) _ (by rfl) ⟨rfl, hvG⟩)
      refine ExRel.cond rfl (fun _ => by exrel_throw) (fun _ => ?_)
      -- 3. `_impl.unpack`, then 4. per container group
      refine ExRel.bind (S := PS P f)
        (ExRel.forIn_list (ListRel.of_map hoG) (PS.push hf hctx hs (by rfl) (by exact hTG) _ ?uty ?uval)
          fun g g' s s' hg hs => ?_) fun s s' hs => ?_
      case uty => exact (gnUnpackAllTy_RG hf hTG t0.cv.levelParams t0.nP hpbsG u hmG hFAMG).1
      case uval => exact gnUnpackAllVal_RG hf hTG t0.cv.levelParams t0.nP (rest.length + 1) hpbsG u FAM.large hmG hmD hcsG hFAMG
      · obtain ⟨rfl, hgG⟩ := hg
        have hgcG : ∀ c ∈ List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) cs) [] g.tags,
            c.Good P := fun c hc => hcsG c (mem_gctors hc)
        simp only [Group.mapKeys_large, Group.mapKeys_tags, Group.mapKeys_lv, Group.mapKeys_nPI,
          Group.mapKeys_recNames, List.getElem?_map, gctors_map]
        generalize List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) cs) [] g.tags = gctors
          at hgcG ⊢
        refine ExRel.cond rfl (fun _ => by exrel_throw) (fun _ => ?_)
        -- `pack_j`, by the member's container recursor at the group's motives
        refine ExRel.bind (S := PS P f) (ExRel.forIn_same hs fun k s s' hk hs => ?_) fun s s' hs => ?_
        · cases hrn : g.recNames[k]? with
          | none => simp only [Option.map_none]; exrel_throw
          | some rn =>
          have hrnG : rn.Good P := hgG.1 rn (List.mem_of_getElem? hrn)
          simp only [Option.map_some, pure_bind]
          refine ExRel.pure' (PS.push hf hctx hs (by rw [getD_map_default Mem.mapKeys_default]; rfl) (by exact hTG) _ ?_ ?_)
          · exact (gnPackTy_RG hf hpbsG hbnG hmD hFAMG g k).1
          · exact gnPackVal_RG hf hTG t0.cv.levelParams t0.nP (rest.length + 1) hpbsG u hbnG hmD hFAMG g hgcG hrnG k
        -- `unpack_j` and `congrPack_j`
        refine ExRel.bind (S := PS P f) (ExRel.forIn_same hs fun t s s' ht hs => ?_) fun s s' hs => ?_
        · refine ExRel.pure' (PS.push hf hctx (PS.push hf hctx hs (by rw [getD_map_default Mem.mapKeys_default]; rfl) (by exact hTG) _ ?_ ?_)
            (by rw [getD_map_default Mem.mapKeys_default]; rfl) (by exact hTG) _ ?_ ?_)
          · exact (gnUnpackTy_RG hf hpbsG hbnG hmD hFAMG t).1
          · exact gnUnpackVal_RG hf hTG t0.cv.levelParams t0.nP hpbsG hbnG hmD hFAMG t
          · exact (gnCpTy_RG hP hf hTG t0.cv.levelParams t0.nP hpbsG u hbnG hmD hFAMG t).1
          · exact gnCpVal_RG hP hf hTG t0.cv.levelParams t0.nP hpbsG u hbnG hmD hFAMG t
        -- `unpackPack_j`, by the container recursor into Prop
        obtain ⟨out, hts⟩ := s
        obtain ⟨out', hts'⟩ := s'
        obtain ⟨h1, h2, htsG⟩ := hs
        simp only at h1 h2 htsG
        subst h1 h2
        refine ExRel.bind (S := fun (o : Array (Declaration md)) o' => o' = o.map (Declaration.mapKeys f))
          (ExRel.forIn_same rfl fun k o o' hk ho => ?_) fun o o' ho => ExRel.pure' ⟨ho, rfl, htsG⟩
        subst ho
        cases hrn : g.recNames[k]? with
        | none => simp only [Option.map_none]; exrel_throw
        | some rn =>
        have hrnG : rn.Good P := hgG.1 rn (List.mem_of_getElem? hrn)
        simp only [Option.map_some, pure_bind]
        refine ExRel.pure' (push_thm_map (by rw [getD_map_default Mem.mapKeys_default]; rfl) _ ?_ ?_)
        · exact (gnUpTy_RG hP hf hTG t0.cv.levelParams t0.nP hpbsG u hbnG hmD hFAMG g k).1
        · exact (gnUpVal_RG hP hf hTG t0.cv.levelParams t0.nP (rest.length + 1) hpbsG u hbnG ctorSorts hmD hFAMG g hgcG hrnG k).1
      -- 5. `_impl.packUnpack`, and `packUnpack_j` per mimic
      obtain ⟨out, hts⟩ := s
      obtain ⟨out', hts'⟩ := s'
      obtain ⟨h1, h2, htsG⟩ := hs
      simp only at h1 h2 htsG
      subst h1 h2
      refine ExRel.bind (S := fun (o : Array (Declaration md)) o' => o' = o.map (Declaration.mapKeys f))
        (ExRel.forIn_list (ListRel.mergeSort_map ?hle hmimG) (push_thm_map (by rfl) _ ?pty ?pval)
          fun mem mem' o o' hmem ho => ?_) fun o o' ho => ?_
      case hle =>
        intro a ha b hb
        simp (config := { zeta := false, zetaHave := false }) only [Mem.mapKeys_I, hctx.blocks a.I (hmimG a ha).1, hctx.blocks b.I (hmimG b hb).1]
        rw [decide_eq_decide]
        cases ctx.blocks a.I <;> cases ctx.blocks b.I <;> simp [List.getElem?_map] <;> exact Iff.rfl
      case pty => exact (gnPuTy_RG hP hf hTG t0.cv.levelParams t0.nP hpbsG u hmG hFAMG).1
      case pval => exact (gnPuVal_RG hP hf hTG t0.cv.levelParams t0.nP (rest.length + 1) hpbsG u FAM.large ctorSorts hmG hcsG hFAMG).1
      · obtain ⟨rfl, hmemG⟩ := hmem
        subst ho
        refine ExRel.pure' (push_thm_map (by rfl) _ ?_ ?_)
        · exact (gnPuMimicTy_RG hP hf hTG t0.cv.levelParams t0.nP hpbsG u hbnG hFAMG hmemG).1
        · exact (gnPuMimicVal_RG hf hTG t0.cv.levelParams t0.nP hpbsG hbnG hFAMG hmemG).1
      subst ho
      -- 6. the constructor models
      refine ExRel.bind (S := PS P f) (ExRel.forIn_list (ListRel.of_map hcsG) ⟨rfl, rfl, htsG⟩
        fun c c' s s' hc hs => ?_) fun s s' hs => ?_
      · obtain ⟨rfl, hcG⟩ := hc
        simp (config := { zeta := false, zetaHave := false }) only [ACtor.mapKeys_mem, ACtor.mapKeys_cname, ACtor.mapKeys_nF, ACtor.mapKeys_kinds]
        refine ExRel.ite Iff.rfl (fun _ => ?_) (fun _ => ExRel.pure' hs)
        rw [find?_map_congr (p := fun x => x.cv.name == c.cname) fun c' hc' => by
          simp (config := { zeta := false, zetaHave := false }) only [IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_name]
          exact Key.map_beq hf (hct c' hc').1 hcG.1]
        cases hpc : List.find? (fun x => x.cv.name == c.cname) ctors with
        | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
        | some pc =>
        have hpty : pc.cv.type.Good P := (hct pc (List.mem_of_find?_eq_some hpc)).2
        simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_type]
        refine ExRel.bind (ExRel.need_pisRG (P := P) (f := f) _ _ _ ?_ ?_) fun v v' hv => ?_
        · exact RG.rn hf hbnG (RG.of_good hpty)
        · exact gnCtorModelBody_RG hf hTG t0.cv.levelParams t0.nP (rest.length + 1) mems hFAMG hcG
        refine ExRel.pure' (PS.push hf hctx hs (by rfl) (by exact hcG.1) _ ?_ hv)
        exact (RG.rn hf hbnG (RG.of_good hpty)).1
      -- 7. `_impl.rec`
      change ExRel _
        (match Expr.stripPis (t0.nP + r0.nM + r0.nm)
            (Expr.renameConsts (fun x => bif bn.contains x then modelName x else x) r0.cv.type) with
         | some (_, _) => _ | _ => _)
        (match Expr.stripPis (t0.nP + r0.nM + r0.nm)
            (Expr.renameConsts (fun x => bif (bn.map (Key.map f)).contains x then modelName x else x)
              (r0.cv.type.mapKeys f)) with
         | some (_, _) => _ | _ => _)
      rw [RG.rn_map_bif hf hbnG hr0g.1.2, Expr.stripPis_mapKeys]
      cases hpre : Expr.stripPis (t0.nP + r0.nM + r0.nm)
          (Expr.renameConsts (fun x => bif bn.contains x then modelName x else x) r0.cv.type) with
      | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
      | some q =>
      obtain ⟨prefixBs, _⟩ := q
      have hpreG : Expr.GoodList P (piBinders prefixBs) :=
        Expr.goodList_piBinders' (Expr.stripPis_good (rn_good hr0g.1.2) hpre).1
      simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, Expr.mapTele, piBinders_mapBinders']
      refine ExRel.bind (S := PS P f)
        (ExRel.forIn_list (ListRel.of_map hmG) (PS.push hf hctx hs (by rfl) (by exact hTG) _ ?rty ?rval)
          fun mem mem' s s' hmem hs => ?_) fun s s' hs => ?_
      case rty => exact (gnRecAllTy_RG hf hTG t0.cv.levelParams t0.nP r0.nM r0.nm u (structElimLevel FAM.elim FAM.large) hpreG hmG hFAMG).1
      case rval => exact gnRecAllVal_RG hP hf hTG t0.cv.levelParams t0.nP (rest.length + 1) r0.nM r0.nm u (structElimLevel FAM.elim FAM.large) _ hpreG ctorSorts hmG hcsG hFAMG
      · -- 8. the recursor models
        obtain ⟨rfl, hmemG⟩ := hmem
        simp (config := { zeta := false, zetaHave := false }) only [Mem.mapKeys_tag]
        cases hrr : recs[mem.tag]? with
        | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
        | some rr =>
        have hrrG := hrc rr (List.mem_of_getElem? hrr)
        have hrrT : rr.cv.type.Good P := hrrG.1.2
        simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, pure_bind, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_type,
          ConstantVal.mapKeys_name]
        refine ExRel.bind (ExRel.need_pisRG (P := P) (f := f) _ _ _ ?_ ?_) fun v v' hv => ?_
        · exact RG.rn hf hbnG (RG.of_good hrrT)
        · exact gnRecModelBody_RG hP hf hTG t0.cv.levelParams _ t0.nP r0.nM r0.nm u (structElimLevel FAM.elim FAM.large) hFAMG hmemG
        refine ExRel.pure' (PS.push hf hctx hs (by rfl) (by exact hrrG.1.1) _ ?_ hv)
        exact (RG.rn hf hbnG (RG.of_good hrrT)).1
      -- 9. the iota theorems
      obtain ⟨out, hts⟩ := s
      obtain ⟨out', hts'⟩ := s'
      obtain ⟨h1, h2, htsG⟩ := hs
      simp only at h1 h2 htsG
      subst h1 h2
      have hrD : ∀ k, (recs.getD k default).cv.name.Good P := by
        intro k
        rw [List.getD_eq_getElem?_getD]
        cases h : recs[k]? with
        | none => exact hP _ (by decide)
        | some r => exact (hrc r (List.mem_of_getElem? h)).1.1
      refine ExRel.bind (S := fun (o : Array (Declaration md)) o' => o' = o.map (Declaration.mapKeys f))
        (ExRel.forIn_list (ListRel.of_map hmG) rfl fun mem mem' o o' hmem ho => ?_) fun o o' ho => ?_
      · obtain ⟨rfl, hmemG⟩ := hmem
        subst ho
        simp (config := { zeta := false, zetaHave := false }) only [Mem.mapKeys_tag]
        cases hrr : recs[mem.tag]? with
        | none => simp (config := { zeta := false, zetaHave := false }) only [Option.map_none]; exrel_throw
        | some rr =>
        have hrrG := hrc rr (List.mem_of_getElem? hrr)
        have hrrN : rr.cv.name.Good P := hrrG.1.1
        simp (config := { zeta := false, zetaHave := false }) only [Option.map_some, pure_bind, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_name]
        rw [List.filter_map, show ((fun x : ACtor md' => x.mem == mem.tag) ∘ ACtor.mapKeys f) =
          (fun x : ACtor md => x.mem == mem.tag) from rfl]
        refine ExRel.bind (S := fun (o : Array (Declaration md)) o' => o' = o.map (Declaration.mapKeys f))
          (ExRel.forIn_list (ListRel.of_map (G := fun c => c.Good P) fun c hc => hcsG c (List.mem_filter.mp hc).1)
            rfl fun c c' o o' hc ho => ?_) fun o o' ho => ExRel.pure' ho
        obtain ⟨rfl, hcG⟩ := hc
        subst ho
        let rlps := bif FAM.large then FAM.elim :: t0.cv.levelParams else t0.cv.levelParams
        let rlvls := bif FAM.large then structElimLevel FAM.elim FAM.large :: t0.cv.levelParams.map .param else t0.cv.levelParams.map .param
        have hIotaStmt := gnIotaStmt_RG hP hf t0.cv.levelParams t0.nP r0.nM r0.nm (structElimLevel FAM.elim FAM.large) rlvls hbnG hpreG hrD hFAMG hmemG hrrN hcG
        refine ExRel.cond rfl (fun _ => ?_) (fun _ => ?_)
        · refine ExRel.bind (ExRel.need_pisRG (P := P) (f := f) _ _ _ hIotaStmt
              (gnIotaProofEmpty_RG hP hf t0.cv.levelParams t0.nP r0.nM r0.nm (structElimLevel FAM.elim FAM.large) rlvls hbnG hrD hFAMG hmemG hrrN hcG))
            fun v v' hv => ExRel.pure' (push_thm_map (by rfl) _ hIotaStmt.1 hv.1)
        · refine ExRel.bind (ExRel.need_pisRG (P := P) (f := f) _ _ _ hIotaStmt
              (gnIotaProofPacked_RG hP hf hTG t0.cv.levelParams rlps t0.nP (rest.length + 1) r0.nM r0.nm u (structElimLevel FAM.elim FAM.large) rlvls hbnG ctorSorts hrD hmD hFAMG hmemG hcG))
            fun v v' hv => ExRel.pure' (push_thm_map (by rfl) _ hIotaStmt.1 hv.1)
      subst ho
      -- 10. the projection artifacts
      refine ExRel.cond rfl (fun _ => ?_) (fun _ => ExRel.pure' (by rw [Array.toList_map]))
      refine ExRel.bind (S := PS P f) (ExRel.forIn_same ⟨rfl, rfl, htsG⟩ fun m s s' hm hs => ?_)
        fun s s' hs => ExRel.pure' (by rw [hs.1, Array.toList_map])
      obtain ⟨out, hs⟩ := s
      obtain ⟨out', hs'⟩ := s'
      obtain ⟨h1, h2, hsG⟩ := hs
      simp only at h1 h2 hsG
      subst h1 h2
      have hm' : m < (t0 :: rest).length := List.mem_range.mp hm
      have hT := hty _ (getD_mem_of_lt hm' default)
      rw [List.filter_map, show ((fun x : ACtor md' => x.mem == m) ∘ ACtor.mapKeys f) =
        (fun x : ACtor md => x.mem == m) from rfl]
      cases hown : List.filter (fun x => x.mem == m) cs with
      | nil => exact ExRel.pure' ⟨rfl, rfl, hsG⟩
      | cons c tl =>
      cases tl with
      | cons _ _ => exact ExRel.pure' ⟨rfl, rfl, hsG⟩
      | nil =>
      have hcG : c.Good P := by
        have : c ∈ List.filter (fun x => x.mem == m) cs := by rw [hown]; exact List.mem_singleton_self c
        exact hcsG c (List.mem_filter.mp this).1
      simp only [List.map_singleton]
      simp only [getD_map_of_lt hm' default default, IndTypeRec.mapKeys_nIdx,
        IndTypeRec.mapKeys_cv, ConstantVal.mapKeys_name, ConstantVal.mapKeys_type, ACtor.mapKeys_nF,
        ACtor.mapKeys_cname]
      refine ExRel.cond rfl (fun _ => ExRel.pure' ⟨rfl, rfl, hsG⟩) (fun _ => ?_)
      rw [find?_map_congr (p := fun x => x.cv.name == c.cname) fun c' hc' => by
        simp only [IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_name]
        exact Key.map_beq hf (hct c' hc').1 hcG.1]
      cases hpc : List.find? (fun x => x.cv.name == c.cname) ctors with
      | none => exact ExRel.pure' ⟨rfl, rfl, hsG⟩
      | some pc =>
      have hpcG := hct pc (List.mem_of_find?_eq_some hpc)
      simp only [Option.map_some, IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_type, RG.rn_map_bif hf hbnG hpcG.2,
        Expr.stripPis_mapKeys]
      cases hcbs : Expr.stripPis (t0.nP + c.nF)
          (Expr.renameConsts (fun x => bif bn.contains x then modelName x else x) pc.cv.type) with
      | none => exact ExRel.pure' ⟨rfl, rfl, hsG⟩
      | some q =>
      obtain ⟨cbs, _⟩ := q
      have hcbsG := (Expr.stripPis_good (rn_good hpcG.2) hcbs).1
      simp only [Option.map_some, Expr.mapTele]
      refine ExRel.bind (S := PS3 P f) (ExRel.forIn_same ⟨⟨rfl, rfl, hsG⟩, rfl⟩ fun i s s' hi hs => ?_)
        fun s s' hs => ExRel.pure' hs.1
      obtain ⟨out, hs, stop⟩ := s
      obtain ⟨out', hs', stop'⟩ := s'
      obtain ⟨⟨h1, h2, hsG⟩, h3⟩ := hs
      simp only at h1 h2 h3 hsG
      subst h1 h2 h3
      refine ExRel.cond rfl (fun _ => ExRel.pure' ⟨⟨rfl, rfl, hsG⟩, rfl⟩) (fun _ => ?_)
      have hi' := List.mem_range.mp hi
      refine ExRel.bind (S := Eq) (ExRel.refl (congrArg Except.toOption
        (Eq.symm (sortOf_mapKeysOn' hP (tblOn_local hf hctx.tbl ?hgt ?hgtG) ?hC ?hE ?h1 ?h2))))
        fun x x' hx => ?_
      case hgt =>
        simp only [List.map_cons, List.map_append, List.map_map]
        refine append_congr' (cons_congr' rfl (List.map_congr_left fun t _ => rfl))
          (List.map_congr_left fun c'' hc'' => ?_)
        simp only [Function.comp_apply, IndCtorRec.mapKeys_cv, ConstantVal.mapKeys_name,
          ConstantVal.mapKeys_type, RG.rn_map_bif hf hbnG (hct c'' hc'').2]
        rfl
      case hgtG =>
        intro x hx
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with (rfl | ⟨t, ht, rfl⟩) | ⟨c'', hc'', rfl⟩
        · exact ⟨ht0.1.1, ht0.1.2⟩
        · exact (hty t (List.mem_cons_of_mem _ ht)).1
        · exact ⟨(hct c'' hc'').1, rn_good (hct c'' hc'').2⟩
      case hC =>
        intro x hx
        simp only [List.mem_reverse, List.mem_map] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact hcbsG b (List.mem_of_mem_take hb)
      case hE => exact Expr.BindersGood.getD_fst hcbsG _
      case h1 =>
        simp only [Expr.mapBinders, List.map_map, List.map_reverse, ← List.map_take, Function.comp_def]
      case h2 => rw [mapBinders_getD]
      subst hx
      cases x with
      | none => exact ExRel.pure' ⟨⟨rfl, rfl, hsG⟩, rfl⟩
      | some ℓi =>
      simp only []
      generalize hip : Expr.instPisAtLift _ (Expr.renameConsts _ pc.cv.type) = ip
      have hipG : ∀ e, ip = some e → e.Good P := by
        intro e he
        refine Expr.instPisAtLift_good ?_ (rn_good hpcG.2) (hip ▸ he)
        intro x hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨j, _, rfl⟩
        · exact Expr.goodList_structProjPs _ x hx
        · simp only [Expr.good_mkAppN_iff, Expr.goodList_append, Expr.goodList_cons, Expr.goodList_nil]
          exact ⟨hT.1.1, Expr.goodList_structProjPs _, trivial, trivial⟩
      have h2 := congrArg (Option.map (Expr.mapKeys f)) hip
      rw [← Expr.instPisAtLift_mapKeys] at h2
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        structProjPs_mapKeys, Expr.mapKeys_mkAppN, constP_mapKeys, projModelName_map, Expr.mapKeys] at h2
      rw [h2]
      cases ip with
      | none => exact ExRel.pure' ⟨⟨rfl, rfl, hsG⟩, rfl⟩
      | some e =>
      have heG := hipG e rfl
      cases e with
      | forallE fdom fbody fm => ?_
      | _ => exact ExRel.pure' ⟨⟨rfl, rfl, hsG⟩, rfl⟩
      have hfdomG : fdom.Good P := heG.1
      simp only [Option.map_some, Expr.mapKeys]
      generalize hrp : Expr.replacePiBody t0.nP _ (Expr.forallE _ fdom bm) = rp
      have hrpG : ∀ e, rp = some e → e.Good P := by
        intro e he
        refine Expr.replacePiBody_good hT.1.2 ?_ (hrp ▸ he)
        exact ⟨Expr.good_mkAppN_iff.mpr ⟨hT.1.1, Expr.goodList_varsAt _ _⟩, heG.1⟩
      have h3 := congrArg (Option.map (Expr.mapKeys f)) hrp
      rw [← Expr.replacePiBody_mapKeys] at h3
      simp only [Expr.mapKeys, Expr.mapKeys_mkAppN, constP_mapKeys, modelName_map, varsAt_mapKeys] at h3
      rw [h3]
      cases rp with
      | none => exact ExRel.pure' ⟨⟨rfl, rfl, hsG⟩, rfl⟩
      | some pty =>
      simp only [Option.map_some]
      generalize hpf : Expr.pisToLams (t0.nP + c.nF) (mkPis (piBinders cbs) _) _ = pfo
      generalize hpf' : Expr.pisToLams (t0.nP + c.nF) (mkPis (piBinders (Expr.mapBinders f cbs)) _) _ = pfo'
      have hcbsL : Expr.GoodList P (piBinders cbs) := Expr.goodList_piBinders' hcbsG
      have hTn : ((t0 :: rest).getD m default).cv.name.Good P := hT.1.1
      have hps : PS P f (out, hs) (out.map (Declaration.mapKeys f), keyMap f hs) := ⟨rfl, rfl, hsG⟩
      have hdomG : ((cbs.getD (t0.nP + i) default).1).Good P := Expr.BindersGood.getD_fst hcbsG _
      have hProjStmt := gnProjStmt_RG (f := f) hP t0.cv.levelParams t0.nP ℓi hcbsL hdomG hTn hcG i
      have hProjVal := gnProjVal_RG hP hf hTG t0.cv.levelParams t0.nP (rest.length + 1) hpbsG u ℓi FAM.large hmG hcsG hFAMG hTn hfdomG m i
      have hpo : pfo' = pfo.map (Expr.mapKeys f) := by
        rw [← hpf, ← hpf']
        simp only [piBinders_mapBinders', mapBinders_getD]
        exact pisToLams_RG hProjStmt
          (gnProjPf_RG hP hf hTG t0.cv.levelParams t0.nP (rest.length + 1) u ℓi hbnG ctorSorts hmD hFAMG hdomG hcG i)
      subst hpo
      cases pfo with
      | none =>
        refine ExRel.pure' (PS3.of (PS.push hf hctx hps (nm := projModelName _ i) (by rfl)
          (by exact hT.1.1) _ rfl hProjVal))
      | some pfL =>
        refine ExRel.pure' (PS3.of (PS.pushThm (PS.push hf hctx hps (nm := projModelName _ i) (by rfl)
          (by exact hT.1.1) _ rfl hProjVal)
          (by rfl) _ (by simpa only [gnProjStmt, ACtor.mapKeys_nF, ACtor.mapKeys_cname, piBinders_mapBinders', mapBinders_getD] using hProjStmt.1) rfl))

/-! ## Formers declared at a definition -/

/-- `deltaHead` commutes with the renaming at agreeing value tables, and unfolds a
good term to a good one. -/
theorem deltaHead_mapKeys {vals : ConstTable md} {vals' : ConstTable md'} (hv : TblOn P f vals vals') :
    ∀ (e : Expr md), e.Good P →
      deltaHead vals' (e.mapKeys f) = (deltaHead vals e).map (Expr.mapKeys f) ∧
      ∀ r, deltaHead vals e = some r → r.Good P
  | .const c us, he => by
    refine ⟨?_, ?_⟩
    · simp only [Expr.mapKeys, deltaHead, hv.agree c he]
      cases vals c with
      | none => rfl
      | some p =>
        obtain ⟨lps, v⟩ := p
        simp only [Option.map_some, Option.bind_some]
        split <;> simp [Expr.mapKeys_instantiateLevelParams]
    · intro r hr
      simp only [deltaHead] at hr
      cases hc : vals c with
      | none => rw [hc] at hr; exact nomatch hr
      | some p =>
        obtain ⟨lps, v⟩ := p
        rw [hc] at hr
        simp only [Option.bind_some] at hr
        split at hr
        · cases hr; exact Expr.Good.instantiateLevelParams (hv.good c he _ hc) _ _
        · exact nomatch hr
  | .app g a, he => by
    obtain ⟨hg, ha⟩ := he
    obtain ⟨ih1, ih2⟩ := deltaHead_mapKeys hv g hg
    refine ⟨?_, ?_⟩
    · simp only [Expr.mapKeys, deltaHead, ih1]
      cases deltaHead vals g <;> rfl
    · intro r hr
      simp only [deltaHead] at hr
      cases hd : deltaHead vals g with
      | none => rw [hd] at hr; exact nomatch hr
      | some g' => rw [hd] at hr; cases hr; exact ⟨ih2 g' hd, ha⟩
  | .bvar _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .fvar _ _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .sort _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .lam _ _ _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .forallE _ _ _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .letE _ _ _ _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .lit _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | .proj _ _ _, _ => ⟨rfl, fun _ h => nomatch h⟩

/-- `formerTeleF` commutes with the renaming at agreeing value tables, and reads a
good type to a good one. -/
theorem formerTeleF_mapKeys {vals : ConstTable md} {vals' : ConstTable md'} (hv : TblOn P f vals vals') :
    ∀ (fuel n : Nat) (e : Expr md), e.Good P →
      formerTeleF vals' fuel n (e.mapKeys f) = (formerTeleF vals fuel n e).map (Expr.mapKeys f) ∧
      ∀ r, formerTeleF vals fuel n e = some r → r.Good P := by
  intro fuel
  induction fuel with
  | zero => intro n e _; exact ⟨rfl, fun _ h => nomatch h⟩
  | succ fuel ih =>
    intro n e he
    -- the unfolding step
    have hstep : ∀ e : Expr md, e.Good P →
        ((deltaHead vals' (e.mapKeys f)).bind (betaHeadF fuel)).bind (formerTeleF vals' fuel n) =
          (((deltaHead vals e).bind (betaHeadF fuel)).bind (formerTeleF vals fuel n)).map (Expr.mapKeys f) ∧
        ∀ r, ((deltaHead vals e).bind (betaHeadF fuel)).bind (formerTeleF vals fuel n) = some r → r.Good P := by
      intro e he
      obtain ⟨hd1, hd2⟩ := deltaHead_mapKeys hv e he
      rw [hd1]
      cases hd : deltaHead vals e with
      | none => exact ⟨rfl, fun _ h => nomatch h⟩
      | some e1 =>
        have he1 := hd2 e1 hd
        simp only [Option.map_some, Option.bind_some, betaHeadF_mapKeys]
        cases hb : betaHeadF fuel e1 with
        | none => exact ⟨rfl, fun _ h => nomatch h⟩
        | some e2 =>
          simp only [Option.map_some, Option.bind_some]
          exact ih n e2 (betaHeadF_good fuel he1 hb)
    cases e with
    | forallE d b m =>
      obtain ⟨hd, hb⟩ := he
      cases n with
      | zero => exact ⟨rfl, fun _ h => nomatch h⟩
      | succ n =>
        obtain ⟨ih1, ih2⟩ := ih n b hb
        refine ⟨?_, ?_⟩
        · show (formerTeleF vals' fuel n (b.mapKeys f)).map (fun b' => Expr.forallE (d.mapKeys f) b' m) =
            ((formerTeleF vals fuel n b).map (fun b' => Expr.forallE d b' m)).map (Expr.mapKeys f)
          rw [ih1]
          cases formerTeleF vals fuel n b <;> rfl
        · intro r hr
          change (formerTeleF vals fuel n b).map (fun b' => Expr.forallE d b' m) = some r at hr
          cases hf : formerTeleF vals fuel n b with
          | none => rw [hf] at hr; exact nomatch hr
          | some b' => rw [hf] at hr; cases hr; exact ⟨hd, ih2 b' hf⟩
    | sort u =>
      cases n with
      | zero =>
        refine ⟨rfl, fun r hr => ?_⟩
        have h := Option.some.inj hr
        subst h
        trivial
      | succ n => exact ⟨rfl, fun _ h => nomatch h⟩
    | bvar i => exact hstep _ he
    | fvar i t => exact hstep _ he
    | const c us => exact hstep _ he
    | app g a => exact hstep _ he
    | lam d b m => exact hstep _ he
    | letE t v b l => exact hstep _ he
    | lit l => exact hstep _ he
    | proj s i x => exact hstep _ he

/-- `readFormer` commutes with the renaming at an agreeing context, and reads a good
member to a good one. -/
theorem readFormer_mapKeys {ctx : Ctx md} {ctx' : Ctx md'} (hctx : CtxAgree f P ctx ctx')
    {t : IndTypeRec md} (ht : t.Good P) :
    ExRel (fun t1 t1' => t1' = t1.mapKeys f ∧ t1.Good P) (readFormer ctx t) (readFormer ctx' (t.mapKeys f)) := by
  obtain ⟨h1, h2⟩ := formerTeleF_mapKeys hctx.values inferFuel (t.nP + t.nIdx) t.cv.type ht.1.2
  have e : formerTele ctx'.values ((t.mapKeys f).nP + (t.mapKeys f).nIdx) (t.mapKeys f).cv.type =
      (formerTele ctx.values (t.nP + t.nIdx) t.cv.type).map (Expr.mapKeys f) := h1
  have e0 : ((t.mapKeys f).cv.type.stripPis (t.mapKeys f).nP).isSome = (t.cv.type.stripPis t.nP).isSome := by
    show ((t.cv.type.mapKeys f).stripPis t.nP).isSome = _
    rw [Expr.stripPis_mapKeys]
    cases t.cv.type.stripPis t.nP <;> rfl
  unfold readFormer
  rw [e0, e]
  by_cases hc : (t.cv.type.stripPis t.nP).isSome = true
  · rw [if_pos hc, if_pos hc]
    cases hft : formerTele ctx.values (t.nP + t.nIdx) t.cv.type with
    | none => exact ExRel.error'
    | some ty => exact ExRel.ok' ⟨rfl, ⟨ht.1.1, h2 ty hft⟩, ht.2⟩
  · rw [if_neg hc, if_neg hc]
    exact ExRel.error'

/-- `readFormers` commutes with the renaming at an agreeing context, and reads a good
block to a good one. -/
theorem readFormers_mapKeys {ctx : Ctx md} {ctx' : Ctx md'} (hctx : CtxAgree f P ctx ctx')
    {b : BlockRec md} (hb : b.Good P) :
    ExRel (fun b1 b1' => b1' = b1.mapKeys f ∧ b1.Good P) (readFormers ctx b) (readFormers ctx' (b.mapKeys f)) := by
  obtain ⟨types, ctors, recs⟩ := b
  obtain ⟨hty, hct, hrc⟩ := hb
  unfold readFormers
  refine ExRel.bind (S := ListRel fun t1 t1' => t1' = t1.mapKeys f ∧ t1.Good P)
    (ExRel.mapM (ListRel.of_map (g := IndTypeRec.mapKeys f) hty) fun t t' htt => ?_) fun ts ts' hts => ?_
  · obtain ⟨rfl, htg⟩ := htt
    exact readFormer_mapKeys hctx htg
  · obtain ⟨rfl, htsg⟩ := forall₂_map_eq hts
    exact ExRel.pure' ⟨rfl, htsg, hct, hrc⟩

theorem restoreAt_mapKeys (b : BlockRec md) (i : Nat) (d : Declaration md) :
    restoreAt (b.mapKeys f) i (d.mapKeys f) = (restoreAt b i d).mapKeys f := by
  cases d with
  | defnDecl cv v h =>
    simp only [Declaration.mapKeys, restoreAt, BlockRec.mapKeys_types, List.getElem?_map]
    cases b.types[i - 2]? with
    | none => rfl
    | some t =>
      simp only [Option.map_some]
      by_cases hi : 2 ≤ i
      · simp only [if_pos hi]; try rfl
      · simp only [if_neg hi]; try rfl
  | _ => rfl

theorem restoreFrom_mapKeys (b : BlockRec md) :
    ∀ (i : Nat) (ds : List (Declaration md)),
      restoreFrom (b.mapKeys f) i (ds.map (Declaration.mapKeys f)) =
        (restoreFrom b i ds).map (Declaration.mapKeys f)
  | _, [] => rfl
  | i, d :: ds => by
    simp only [List.map_cons, restoreFrom, restoreAt_mapKeys, restoreFrom_mapKeys b (i + 1) ds]

/-! ## The generator -/

/-- **The generated records commute with the renaming** (parametricity, both rungs):
at a context agreeing with its renaming on the good keys (`CtxAgree`, which the
reader state built from the stream supplies), a good block's generation and the
renamed block's either both fail or give the renamed records. The scope needs only
the prelude's roles (`P.Pre`): the roles the generator builds itself are `Eq`'s,
`PUnit`'s and a `Nat` literal's type (a string literal's type comes from the
literal's own goodness, `P.Str`), so a stream's other roles need not be committed
yet. -/
theorem generate_mapKeys (hP : P.Pre) (hf : InjOn f P) {ctx : Ctx md} {ctx' : Ctx md'}
    (hctx : CtxAgree f P ctx ctx') {b : BlockRec md} (hb : b.Good P) :
    ExRel (fun ds ds' => ds' = ds.map (Declaration.mapKeys f))
      (generate ctx b) (generate ctx' (b.mapKeys f)) := by
  unfold generate
  refine ExRel.bind (S := fun b1 b1' => b1' = b1.mapKeys f ∧ b1.Good P) (readFormers_mapKeys hctx hb) ?_
  rintro b1 _ ⟨rfl, hb1⟩
  refine ExRel.bind (S := fun ds ds' => ds' = ds.map (Declaration.mapKeys f)) ?_ ?_
  · refine ExRel.ite ?_ (fun _ => genNested_mapKeys hP hf hctx hb1) (fun _ => genMutual_mapKeys hP hf hctx hb1)
    simp only [BlockRec.mapKeys_types, List.any_map, Function.comp_def, IndTypeRec.mapKeys_numNested]
    exact Iff.rfl
  · rintro ds _ rfl
    exact ExRel.pure' (restoreFrom_mapKeys b 0 ds)

/-- `generate_mapKeys` as the runs' results: the renamed block's records are the
renamed records, or both runs fail. -/
theorem generate_toOption_mapKeys (hP : P.Pre) (hf : InjOn f P) {ctx : Ctx md} {ctx' : Ctx md'}
    (hctx : CtxAgree f P ctx ctx') {b : BlockRec md} (hb : b.Good P) :
    (generate ctx' (b.mapKeys f)).toOption = (generate ctx b).toOption.map (List.map (Declaration.mapKeys f)) :=
  ExRel.toOption_eq (generate_mapKeys hP hf hctx hb)

end Ix.Kernel.Frontend.InModel
