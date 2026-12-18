module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplay
import IxCK.Kernel.Verify.Inductives.NestContInv

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# Replaying the positivity walk and the seeds at another environment

Conjunct 4 of `DeclBlockRunJ`: the positivity walk on the stored constructors
(`checkBlockPositivity`) and the walk of the outside classes (`nestSeeds`). The walk reads
its environment through the operations (every call names `env`) and through its context's
lookup `ctx.find?`. A successful run at `(ops, E, ctx)` is replayed at `(ops', E', ctx')`,
`ctx'` the context with another lookup `f'`, with the same outputs, when the operations agree
(`OpsEq ops ops' E E'`) and the lookups simulate (`FindSim ctx.find? f'`).

Every lookup of the walk either throws on `none` or is read at a name a successful run has
found:
* `nestContainer`'s constructor lookups are guarded by `nestCtorsResolved`, so a successful
  run found every listed constructor, as a constructor entry, which `f'` answers alike;
* `nestInstType`, `nestHoles` and `nestContainer`'s own lookup throw on a missing entry;
* `nestArity` (`0` on a missing entry) is read at a hole's container: a member (found by
  `nestHoles`) or a frame's group member (found by its `nestInstType`);
* `nestBlockOf` (`[]` on a missing entry) is read at a container whose `nestInstType` ran.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel

variable {md : Mode}

/-! ## Lookups read at found names -/

private theorem presenceOnly_cases {c : ConstantInfo md} (h : c.presenceOnly = true) :
    (∃ v e, c = .thmInfo v e) ∨ ∃ t, c = .projInfo t := by
  cases c <;> simp_all [ConstantInfo.presenceOnly]

private theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem mapM_option_some {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM g = some r → ∀ x ∈ l, ∃ b, g x = some b
  | [], _, _, x, hx => nomatch hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : g a with
    | none => rw [ha] at h; simp at h
    | some b =>
      rw [ha] at h
      cases hl : l.mapM g with
      | none => rw [hl] at h; simp at h
      | some bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, ha⟩
        · exact mapM_option_some hl x hx

private theorem mapM_option_congr {α β : Type} {g g' : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM g = some r →
      (∀ x ∈ l, ∀ b, g x = some b → g' x = some b) → l.mapM g' = some r
  | [], _, h, _ => h
  | a :: l, r, h, hg => by
    rw [List.mapM_cons] at h ⊢
    cases ha : g a with
    | none => rw [ha] at h; simp at h
    | some b =>
      rw [ha] at h
      rw [hg a List.mem_cons_self b ha]
      cases hl : l.mapM g with
      | none => rw [hl] at h; simp at h
      | some bs =>
        rw [hl] at h
        rw [mapM_option_congr hl (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
        exact h

/-- At a name `f` answers, `f'` answers alike, or both answer an entry read for presence. -/
theorem FindSim.found_cases {f f' : Key md → Option (ConstantInfo md)} (hF : FindSim f f')
    {C : Key md} (hs : (f C).isSome = true) :
    f' C = f C ∨ ∃ c c', f C = some c ∧ f' C = some c' ∧ c.presenceOnly = true ∧
      c'.presenceOnly = true := by
  cases hC : f C with
  | none => rw [hC] at hs; exact nomatch hs
  | some c =>
    cases hp : c.presenceOnly
    · exact .inl (hF.exact hC hp)
    · obtain ⟨c', h', hp'⟩ := hF.presence hC hp
      exact .inr ⟨c, c', rfl, h', hp, hp'⟩

variable {ctx : NestCtx md} {f' : Key md → Option (ConstantInfo md)}

theorem nestArity_sim (hF : FindSim ctx.find? f') {C : Key md}
    (hs : (ctx.find? C).isSome = true) :
    nestArity { ctx with find? := f' } C = nestArity ctx C := by
  rcases hF.found_cases hs with h | ⟨c, c', h, h', hp, hp'⟩
  · unfold nestArity; dsimp only; rw [h]
  · rcases presenceOnly_cases hp with ⟨v, e, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases presenceOnly_cases hp' with ⟨v', e', rfl⟩ | ⟨t', rfl⟩ <;>
    simp only [nestArity, h, h']

theorem nestBlockOf_sim (hF : FindSim ctx.find? f') {C : Key md}
    (hs : (ctx.find? C).isSome = true) :
    nestBlockOf { ctx with find? := f' } C = nestBlockOf ctx C := by
  rcases hF.found_cases hs with h | ⟨c, c', h, h', hp, hp'⟩
  · unfold nestBlockOf; dsimp only; rw [h]
  · rcases presenceOnly_cases hp with ⟨v, e, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases presenceOnly_cases hp' with ⟨v', e', rfl⟩ | ⟨t', rfl⟩ <;>
    simp only [nestBlockOf, h, h']

theorem nestFrameMates_sim (hF : FindSim ctx.find? f') {C : Key md}
    (hs : (ctx.find? C).isSome = true) :
    nestFrameMates { ctx with find? := f' } C = nestFrameMates ctx C := by
  unfold nestFrameMates
  rw [nestBlockOf_sim hF hs]

theorem nestInstType_sim (hF : FindSim ctx.find? f') (hi : Nat) {key : NestKey md}
    (hs : (ctx.find? key.cname).isSome = true) :
    nestInstType (m := CheckM md) { ctx with find? := f' } hi key =
      nestInstType (m := CheckM md) ctx hi key := by
  rcases hF.found_cases hs with h | ⟨c, c', h, h', hp, hp'⟩
  · unfold nestInstType; dsimp only; rw [h]
  · rcases presenceOnly_cases hp with ⟨v, e, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases presenceOnly_cases hp' with ⟨v', e', rfl⟩ | ⟨t', rfl⟩ <;>
    simp only [nestInstType, h, h', unwrapOr]

/-- A successful `nestInstType` found its container. -/
theorem nestInstType_found {hi : Nat} {key : NestKey md} {r : Nat × Expr md}
    (h : nestInstType (m := CheckM md) ctx hi key = .ok r) :
    (ctx.find? key.cname).isSome = true := by
  obtain ⟨nI, cty⟩ := r
  obtain ⟨cvC, caps, hf, -⟩ := nestInstType_inv h
  rw [hf]; rfl

/-- **The container's constructors, replayed**: a container found with every listed
constructor resolved (`nestCtorsResolved`) is read alike at a simulating lookup. -/
theorem nestContainer_sim (hF : FindSim ctx.find? f') {C : Key md}
    {q : Nat × List (ConstantVal md × Nat)} (hq : nestContainer ctx C = some q)
    (hr : nestCtorsResolved ctx.find? C = true) :
    nestContainer { ctx with find? := f' } C = some q ∧ nestCtorsResolved f' C = true := by
  unfold nestContainer at hq
  split at hq
  · rename_i cv caps hfC
    have hfC' := hF.indInfo hfC
    have hct : ∀ n ∈ caps.ctors,
        (f' n).bind (nestCtorEntry C) = (ctx.find? n).bind (nestCtorEntry C) := by
      intro n hn
      unfold nestCtorsResolved at hr
      rw [hfC] at hr
      have := List.all_eq_true.mp hr n hn
      cases hfn : ctx.find? n with
      | none => rw [hfn] at this; simp at this
      | some c =>
        rw [hfn] at this
        cases c with
        | ctorInfo cv' nP nF => rw [hF.ctorInfo hfn]
        | _ => simp [nestCtorEntry] at this
    refine ⟨?_, ?_⟩
    · unfold nestContainer
      dsimp only
      rw [hfC']
      dsimp only
      rw [filterMap_congr' hct]
      exact hq
    · unfold nestCtorsResolved at hr ⊢
      rw [hfC] at hr
      rw [hfC']
      dsimp only at hr ⊢
      rw [List.all_eq_true] at hr ⊢
      intro n hn
      rw [hct n hn]
      exact hr n hn
  · exact nomatch hq

/-- A found container was found. -/
theorem nestContainer_found {C : Key md} {q : Nat × List (ConstantVal md × Nat)}
    (hq : nestContainer ctx C = some q) : (ctx.find? C).isSome = true := by
  unfold nestContainer at hq
  split at hq
  · rename_i hfC; rw [hfC]; rfl
  · exact nomatch hq

/-- The members' holes, replayed. -/
theorem nestHoles_simPos (hF : FindSim ctx.find? f') {holes : List (Expr md)}
    (h : nestHoles ctx = some holes) : nestHoles { ctx with find? := f' } = some holes := by
  unfold nestHoles at h ⊢
  refine mapM_option_congr h fun mm _ b hb => ?_
  dsimp only at hb ⊢
  split at hb
  · rename_i cv caps hf
    rw [hF.indInfo hf]
    exact hb
  · exact nomatch hb

/-- Every member is found where the members' holes are. -/
theorem nestHoles_found {holes : List (Expr md)} (h : nestHoles ctx = some holes) :
    ∀ n ∈ ctx.names, (ctx.find? n).isSome = true := by
  intro n hn
  obtain ⟨mm, hmm, rfl⟩ := List.getElem_of_mem hn
  unfold nestHoles at h
  obtain ⟨b, hb⟩ := mapM_option_some h mm (List.mem_range.mpr hmm)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmm, Option.getD_some] at hb
  split at hb
  · rename_i hf; rw [hf]; rfl
  · exact nomatch hb

/-! ## The stages that read no lookup -/

variable {ops ops' : CheckerOps md (CheckM md)} {E E' : Env md}

theorem checkStructFieldSortsI_opsEq (hA : OpsEq ops ops' E E') (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j : Nat, checkStructFieldSortsI ops' E' isProp large s nP fvs idxArgs j =
      checkStructFieldSortsI ops E isProp large s nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsI
    simp only [hA.inferType, hA.ensureSort, hA.leqLevel,
      checkStructFieldSortsI_opsEq hA isProp large s nP fvs idxArgs j]

theorem checkAbsCtorSorts_replay (hA : OpsEq ops ops' E E') :
    ∀ (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)),
      checkAbsCtorSorts ops' E' { ctx with find? := f' } cs os = checkAbsCtorSorts ops E ctx cs os
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, o :: os => by
    unfold checkAbsCtorSorts
    simp only [NestCtx.hiAt, checkStructFieldSortsI_opsEq hA, checkAbsCtorSorts_replay hA cs os]

theorem checkAbsCtorSortsAll_replay (hA : OpsEq ops ops' E E') :
    ∀ (css : List (List (ConstantVal md × Nat))) (oss : List (List (List NestFieldKind × Expr md))),
      checkAbsCtorSortsAll ops' E' { ctx with find? := f' } css oss =
        checkAbsCtorSortsAll ops E ctx css oss
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | cs :: css, os :: oss => by
    unfold checkAbsCtorSortsAll
    simp only [checkAbsCtorSorts_replay hA, checkAbsCtorSortsAll_replay hA css oss]

theorem nestUniform_replay (css : List (List (ConstantVal md × Nat))) :
    nestUniform (m := CheckM md) { ctx with find? := f' } css = nestUniform ctx css := rfl

/-! ## The walk -/

theorem hiAt_replay : NestCtx.hiAt { ctx with find? := f' } = NestCtx.hiAt ctx := rfl

theorem nestWalkStack_replay : nestWalkStack { ctx with find? := f' } = nestWalkStack ctx := rfl

theorem nestHoleAt_replay : nestHoleAt { ctx with find? := f' } = nestHoleAt ctx := rfl

theorem nestHoleImg_replay :
    ∀ prog : List (NestHole md), nestHoleImg { ctx with find? := f' } prog = nestHoleImg ctx prog
  | [] => rfl
  | h :: prog => by
    funext i
    simp only [nestHoleImg, nestHoleImg_replay prog]
    rfl

theorem nestCtorNf_replay : nestCtorNf { ctx with find? := f' } = nestCtorNf ctx := by
  funext prog hi us ds cv nds cur
  simp only [nestCtorNf, nestHoleImg_replay]

/-- Every frame hole of `prog` stands for a found container. -/
def PosProgFound (ctx : NestCtx md) (prog : List (NestHole md)) : Prop :=
  ∀ h ∈ prog, (ctx.find? h.key.cname).isSome = true

/-- A walk function replays, at every frame stack whose containers are found. -/
def PosWalkReplay (ctx : NestCtx md)
    (rec rec' : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)) : Prop :=
  ∀ prog, PosProgFound ctx prog → ∀ d kb e st r, rec prog d kb e st = .ok r →
    rec' prog d kb e st = .ok r

theorem nestFields_replay
    {rec rec' : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {prog : List (NestHole md)}
    (hrec : ∀ d kb e st r, rec prog d kb e st = .ok r → rec' prog d kb e st = .ok r)
    (base : Nat) (err : CheckError md) :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md) r,
      nestFields rec prog base err nF j cur st = .ok r →
      nestFields rec' prog base err nF j cur st = .ok r
  | 0, _, _, _, _, h => h
  | nF + 1, j, cur, st, r, h => by
    cases cur
    case forallE a b bm =>
      simp only [nestFields, bind, Except.bind] at h ⊢
      split at h
      · simp at h
      rename_i v hv
      rw [hrec _ _ _ _ _ hv]
      obtain ⟨k, nd, st₁⟩ := v
      dsimp only at h ⊢
      split at h
      · simp at h
      rename_i v₂ hv₂
      rw [nestFields_replay hrec base err nF _ _ _ _ hv₂]
      exact h
    all_goals simp [nestFields, throw, throwThe, MonadExceptOf.throw] at h

theorem nestCtors_replay (hA : OpsEq ops ops' E E')
    {recC recC' : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}
    {prog : List (NestHole md)}
    (hrec : ∀ c d kb e st r, recC c prog d kb e st = .ok r → recC' c prog d kb e st = .ok r)
    (hi : Nat) (us : List Level) (ds : List (Expr md)) (names : List (Key md))
    (holes : List (Expr md)) :
    ∀ (cs : List (ConstantVal md × Nat)) (st : NestState md) r,
      nestCtors ctx ops E recC prog hi us ds names holes cs st = .ok r →
      nestCtors { ctx with find? := f' } ops' E' recC' prog hi us ds names holes cs st = .ok r
  | [], _, _, h => h
  | (cv, nF) :: cs, st, r, h => by
    simp only [nestCtors, bind, Except.bind, hA.inferType, hA.ensureSort] at h ⊢
    have hnd : LevelParam.nodup cv.levelParams = true := by
      rcases hb : LevelParam.nodup cv.levelParams
      · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    simp only [hnd, ↓reduceIte] at h ⊢
    split at h
    · simp at h
    rename_i crest _
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i v hv
    rw [nestFields_replay (hrec crest) _ _ _ _ _ _ _ hv]
    obtain ⟨ks, nds, cur, st₁⟩ := v
    dsimp only at h ⊢
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i hu4
    simp only [hu4, ↓reduceIte]
    split at h
    · rename_i hok
      simp only [hok, ↓reduceIte]
      split at h
      · simp at h
      rename_i r₂ hr₂
      rw [nestCtorNf_replay, nestCtors_replay hA hrec hi us ds names holes cs _ _ hr₂]
      exact h
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem nestGroupCtors_replay (hF : FindSim ctx.find? f') (nPc : Nat) :
    ∀ (cs : List (Key md)) r, nestGroupCtors (m := CheckM md) ctx nPc cs = .ok r →
      nestGroupCtors (m := CheckM md) { ctx with find? := f' } nPc cs = .ok r
  | [], _, h => h
  | c :: cs, r, h => by
    simp only [nestGroupCtors, bind, Except.bind] at h ⊢
    split at h
    · simp at h
    rename_i q hq
    have hq' := unwrapOr_ok hq
    have hres : nestCtorsResolved ctx.find? c = true := by
      cases hc' : nestCtorsResolved ctx.find? c
      · simp [hc', throw, throwThe, MonadExceptOf.throw] at h
      · rfl
    obtain ⟨hq'', hres''⟩ := nestContainer_sim hF hq' hres
    rw [hq'']
    simp only [unwrapOr, pure, Except.pure]
    simp only [hres, ↓reduceIte] at h
    simp only [hres'', ↓reduceIte]
    obtain ⟨nP', L⟩ := q
    dsimp only at h ⊢
    split at h
    · rename_i hok
      rw [if_pos hok]
      split at h
      · simp at h
      rename_i rest hr
      rw [nestGroupCtors_replay hF nPc cs rest hr]
      exact h
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem nestGrowGroup_replay (hF : FindSim ctx.find? f') (hi : Nat) (us : List Level)
    (ds : List (Expr md)) :
    ∀ (cs : List (Key md)) (grp : List (Key md × Expr md)) r,
      nestGrowGroup (m := CheckM md) ctx hi us ds cs grp = .ok r →
      nestGrowGroup (m := CheckM md) { ctx with find? := f' } hi us ds cs grp = .ok r
  | [], _, _, h => h
  | c :: cs, grp, r, h => by
    simp only [nestGrowGroup, bind, Except.bind] at h ⊢
    split at h
    · simp at h
    rename_i q hq
    rw [nestInstType_sim hF hi (nestInstType_found hq), hq]
    obtain ⟨nI, cty⟩ := q
    dsimp only at h ⊢
    exact nestGrowGroup_replay hF hi us ds cs _ r h

/-- A grown group's members are found. -/
theorem nestGrowGroup_found {hi : Nat} {us : List Level} {ds : List (Expr md)} :
    ∀ (cs : List (Key md)) (grp : List (Key md × Expr md)) r,
      nestGrowGroup (m := CheckM md) ctx hi us ds cs grp = .ok r →
      (∀ p ∈ grp, (ctx.find? p.1).isSome = true) → ∀ p ∈ r, (ctx.find? p.1).isSome = true
  | [], grp, r, h, hg => by
    simp only [nestGrowGroup, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact hg
  | c :: cs, grp, r, h, hg => by
    simp only [nestGrowGroup, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i q hq
    have hc := nestInstType_found hq
    obtain ⟨nI, cty⟩ := q
    dsimp only at h
    refine nestGrowGroup_found cs _ r h fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · exact hg p hp
    · rw [List.mem_singleton] at hp; subst hp; exact hc

section Frame

variable {rec rec' : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      CheckM md (NestFieldKind × Expr md × NestState md)}

theorem nestFrame_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hrec : PosWalkReplay ctx rec rec') {prog : List (NestHole md)}
    (hprog : PosProgFound ctx prog) {hi : Nat} {us : List Level} {ds : List (Expr md)}
    {nPc : Nat} {grp : List (Key md × Expr md)}
    (hgrp : ∀ p ∈ grp, (ctx.find? p.1).isSome = true) {st r : NestState md}
    (h : nestFrame ctx ops E rec prog hi us ds nPc grp st = .ok r) :
    nestFrame { ctx with find? := f' } ops' E' rec' prog hi us ds nPc grp st = .ok r := by
  simp only [nestFrame, bind, Except.bind] at h ⊢
  split at h
  · simp at h
  rename_i kty hkty
  rw [hA.inferType, hkty]
  dsimp only
  split at h
  · simp at h
  rename_i ctors hgc
  rw [nestGroupCtors_replay hF nPc _ _ hgc]
  dsimp only
  split at h
  · simp at h
  rename_i v hv
  have hprog' : PosProgFound ctx ((grp.mapIdx fun _ (c, _) =>
      ({ key := ⟨c, us, ds⟩, base := hi } : NestHole md)).reverse ++ prog) := by
    intro hh hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · rw [List.mem_reverse, List.mem_mapIdx] at hmem
      obtain ⟨i, hi', rfl⟩ := hmem
      have hp : grp[i] ∈ grp := List.getElem_mem hi'
      generalize grp[i] = p at hp ⊢
      obtain ⟨c, t⟩ := p
      exact hgrp _ hp
    · exact hprog hh hmem
  rw [nestCtors_replay hA (fun _ => hrec _ hprog') _ _ _ _ _ _ _ _ hv]
  exact h

theorem nestContNew_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hrec : PosWalkReplay ctx rec rec') {prog : List (NestHole md)}
    (hprog : PosProgFound ctx prog) {kb : Nat} {n : Key md} (hn : (ctx.find? n).isSome = true)
    {us : List Level} {ds : List (Expr md)} {nPc : Nat} {cty : Expr md} {st : NestState md}
    {r : NestFieldKind × NestState md}
    (h : nestContNew ctx ops E rec prog kb n us ds nPc cty st = .ok r) :
    nestContNew { ctx with find? := f' } ops' E' rec' prog kb n us ds nPc cty st = .ok r := by
  simp only [nestContNew, bind, Except.bind] at h ⊢
  rw [hiAt_replay, nestWalkStack_replay, nestFrameMates_sim hF hn]
  split at h
  · simp at h
  rename_i grp hgrow
  rw [nestGrowGroup_replay hF _ _ _ _ _ _ hgrow]
  dsimp only
  have hgrp := nestGrowGroup_found _ _ _ hgrow (fun p hp => by
    rw [List.mem_singleton] at hp; subst hp; exact hn)
  have hwp : PosProgFound ctx (nestWalkStack ctx prog ds) := by
    unfold nestWalkStack
    split
    · intro _ hh; exact nomatch hh
    · exact hprog
  split at h
  · simp at h
  rename_i st₁ hfr
  rw [nestFrame_replay hA hF hrec hwp hgrp hfr]
  exact h

theorem nestContKey_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hrec : PosWalkReplay ctx rec rec') {prog : List (NestHole md)}
    (hprog : PosProgFound ctx prog) {kb : Nat} {n : Key md} (hn : (ctx.find? n).isSome = true)
    {us : List Level} {ds : List (Expr md)} {nPc : Nat} {cty : Expr md} {st : NestState md}
    {r : NestFieldKind × NestState md}
    (h : nestContKey ctx ops E rec prog kb n us ds nPc cty st = .ok r) :
    nestContKey { ctx with find? := f' } ops' E' rec' prog kb n us ds nPc cty st = .ok r := by
  unfold nestContKey at h ⊢
  rw [hiAt_replay]
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hact
  simp only [hact, ↓reduceIte]
  split at h
  · rename_i hhit
    simp only [hhit, ↓reduceIte]
    exact h
  · rename_i hhit
    simp only [hhit, ↓reduceIte]
    exact nestContNew_replay hA hF hrec hprog hn h

theorem nestCont_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hrec : PosWalkReplay ctx rec rec') {prog : List (NestHole md)}
    (hprog : PosProgFound ctx prog) {kb : Nat} {n : Key md} {us : List Level}
    {args : List (Expr md)} {st : NestState md} {r : NestFieldKind × NestState md}
    (h : nestCont ctx ops E rec prog kb n us args st = .ok r) :
    nestCont { ctx with find? := f' } ops' E' rec' prog kb n us args st = .ok r := by
  simp only [nestCont, bind, Except.bind] at h ⊢
  split at h
  · simp at h
  rename_i q hq
  have hq' := unwrapOr_ok hq
  have hres : nestCtorsResolved ctx.find? n = true := by
    cases hc : nestCtorsResolved ctx.find? n
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  obtain ⟨hq'', hres''⟩ := nestContainer_sim hF hq' hres
  have hn := nestContainer_found hq'
  rw [hq'']
  simp only [unwrapOr, pure, Except.pure]
  simp only [hres, ↓reduceIte] at h
  simp only [hres'', ↓reduceIte]
  rw [hiAt_replay]
  obtain ⟨nPc, L⟩ := q
  dsimp only at h ⊢
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i h2
  simp only [h2, ↓reduceIte]
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i h3
  simp only [h3, ↓reduceIte]
  split at h
  · rename_i h4
    simp only [h4, ↓reduceIte]
    split at h
    · simp at h
    rename_i ni hni
    rw [nestInstType_sim hF _ hn, hni]
    obtain ⟨nI, cty⟩ := ni
    dsimp only at h ⊢
    split at h
    · rename_i h5
      simp only [h5, ↓reduceIte]
      exact nestContKey_replay hA hF hrec hprog hn h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h

end Frame

/-! ## The positivity function -/

/-- A hole of the walk stands for a found container: a member's, or a frame's. -/
theorem nestHoleAt_found (hN : ∀ n ∈ ctx.names, (ctx.find? n).isSome = true)
    {prog : List (NestHole md)} (hprog : PosProgFound ctx prog) {i : Nat} {hh : NestHole md}
    (hk : nestHoleAt ctx prog i = some hh) : (ctx.find? hh.key.cname).isSome = true := by
  unfold nestHoleAt at hk
  split at hk
  · have hmem := List.mem_of_getElem? hk
    rcases List.mem_append.mp hmem with hmem | hmem
    · simp only [NestCtx.rootHoles, List.mem_map] at hmem
      obtain ⟨n, hn, rfl⟩ := hmem
      exact hN n hn
    · exact hprog hh (List.mem_reverse.mp hmem)
  · exact nomatch hk

/-- **The positivity function, replayed**: at every fuel, a successful run under found frames
runs alike at agreeing operations and a simulating lookup. -/
theorem nestPos_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hN : ∀ n ∈ ctx.names, (ctx.find? n).isSome = true) :
    ∀ fuel, PosWalkReplay ctx (nestPos ops E ctx fuel)
      (nestPos ops' E' { ctx with find? := f' } fuel)
  | 0 => by
    intro prog _ d kb e st r h
    simp [nestPos, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1 => by
    intro prog hprog dep kb e st r h
    have ih := nestPos_replay hA hF hN fuel
    rw [nestPos] at h ⊢
    rw [hA.whnf, hiAt_replay]
    simp only [bind, Except.bind] at h ⊢
    split at h
    · simp at h
    rename_i w hw
    split at h
    · rename_i hocc
      simp only [hocc, ↓reduceIte]
      exact h
    rename_i hocc
    simp only [hocc, ↓reduceIte]
    cases w
    case forallE a b bm =>
      dsimp only at h ⊢
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      rename_i ha
      simp only [ha, ↓reduceIte]
      split at h
      · simp at h
      rename_i v hv
      rw [ih prog hprog _ _ _ _ _ hv]
      exact h
    all_goals
      dsimp only at h ⊢
      split at h
      · rename_i i ty hfn
        rw [nestHoleAt_replay]
        split at h
        · rename_i hh hhk
          rw [nestArity_sim hF (nestHoleAt_found hN hprog hhk)]
          split at h
          · rename_i hc
            simp only [hc, ↓reduceIte]
            exact h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i n us hfn
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        rename_i hnm
        simp only [hnm, ↓reduceIte]
        split at h
        · simp at h
        rename_i v hv
        rw [nestCont_replay hA hF ih hprog hv]
        exact h
      · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## The root frame and the seeds -/

theorem nestRoot_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hN : ∀ n ∈ ctx.names, (ctx.find? n).isSome = true) (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (st : NestState md) r,
      nestRoot ops E ctx holes css st = .ok r →
      nestRoot ops' E' { ctx with find? := f' } holes css st = .ok r
  | [], _, _, h => h
  | cs :: css, st, r, h => by
    simp only [nestRoot, bind, Except.bind] at h ⊢
    rw [hiAt_replay]
    split at h
    · simp at h
    rename_i v hv
    rw [nestCtors_replay hA (prog := [])
      (fun c => nestPos_replay hA hF hN (whnfWalkFuel c) [] (fun _ hh => nomatch hh))
      _ _ _ _ _ _ _ _ hv]
    obtain ⟨o, st₁⟩ := v
    dsimp only at h ⊢
    split at h
    · simp at h
    rename_i v₂ hv₂
    rw [nestRoot_replay hA hF hN holes css _ _ hv₂]
    exact h

/-- **The seeds, replayed.** -/
theorem nestSeeds_replay (hA : OpsEq ops ops' E E') (hF : FindSim ctx.find? f')
    (hN : ∀ n ∈ ctx.names, (ctx.find? n).isSome = true) :
    ∀ (ks : List (NestKey md × Nat)) (st r : NestState md),
      nestSeeds ops E ctx ks st = .ok r →
      nestSeeds ops' E' { ctx with find? := f' } ks st = .ok r
  | [], _, _, h => h
  | (key, nPc) :: ks, st, r, h => by
    simp only [nestSeeds, bind, Except.bind] at h ⊢
    rw [hiAt_replay]
    split at h
    · simp at h
    rename_i ni hni
    have hk := nestInstType_found hni
    rw [nestInstType_sim hF _ hk, hni]
    obtain ⟨nI, cty⟩ := ni
    dsimp only at h ⊢
    split at h
    · simp at h
    rename_i v hv
    rw [nestContKey_replay hA hF (nestPos_replay hA hF hN _) (prog := [])
      (fun _ hh => nomatch hh) hk hv]
    obtain ⟨k, st₁⟩ := v
    dsimp only at h ⊢
    exact nestSeeds_replay hA hF hN ks _ _ h

theorem classSeeds_replay (holes : List (Expr md)) (Ms : List (TargetMajor md)) :
    classSeeds { ctx with find? := f' } holes Ms = classSeeds ctx holes Ms := rfl

/-! ## The walk's context and the positivity stage -/

section Block

variable {p : BlockShape md} {cvTas : List (ConstantVal md)}
  {find? : Key md → Option (ConstantInfo md)} {holes : List (Expr md)}

/-- The walk's context reads the lookup it is given, and its members' holes are its own. -/
theorem blockNestCtx_found
    (h : blockNestCtx (m := CheckM md) p cvTas find? = .ok (ctx, holes)) :
    ctx.find? = find? ∧ nestHoles ctx = some holes := by
  simp only [blockNestCtx, bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i pq _
  split at h
  · simp at h
  rename_i hs hhs
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, unwrapOr_ok hhs⟩

/-- **The walk's context, replayed**: the same context with the other lookup. -/
theorem blockNestCtx_replayPos (hF : FindSim find? f')
    (h : blockNestCtx (m := CheckM md) p cvTas find? = .ok (ctx, holes)) :
    blockNestCtx (m := CheckM md) p cvTas f' = .ok ({ ctx with find? := f' }, holes) := by
  simp only [blockNestCtx, bind, Except.bind] at h ⊢
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i pq _
  split at h
  · simp at h
  rename_i hs hhs
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hH : nestHoles (p.nestCtx pq.1 f') = some hs :=
    nestHoles_simPos (ctx := p.nestCtx pq.1 find?) hF (unwrapOr_ok hhs)
  rw [hH]
  rfl

end Block

/-- **The positivity stage, replayed** (`checkBlockPositivity`): the same kinds, normal forms
and state at agreeing operations and a simulating lookup. -/
theorem checkBlockPositivity_replay {find? : Key md → Option (ConstantInfo md)}
    {p : BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))}
    {r : List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md}
    (hA : OpsEq ops ops' E E') (hF : FindSim find? f')
    (h : checkBlockPositivity ops E find? p cvTas ctorsAs = .ok r) :
    checkBlockPositivity ops' E' f' p cvTas ctorsAs = .ok r := by
  simp only [checkBlockPositivity, bind, Except.bind] at h ⊢
  split at h
  · simp at h
  rename_i v hv
  obtain ⟨ctx, holes⟩ := v
  obtain ⟨hfind, hH⟩ := blockNestCtx_found hv
  rw [blockNestCtx_replayPos hF hv]
  dsimp only at h ⊢
  have hF' : FindSim ctx.find? f' := hfind ▸ hF
  have hN := nestHoles_found hH
  rw [nestUniform_replay]
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i v₂ hv₂
  rw [nestRoot_replay hA hF' hN holes _ _ _ hv₂]
  obtain ⟨outs, st⟩ := v₂
  dsimp only at h ⊢
  rw [checkAbsCtorSortsAll_replay hA]
  exact h

/-- **The seeds, replayed at the walk's context** (`blockNestCtx`'s run supplies the found
members). -/
theorem nestSeeds_replay_block {find? : Key md → Option (ConstantInfo md)}
    {p : BlockShape md} {cvTas : List (ConstantVal md)} {holes : List (Expr md)}
    {ks : List (NestKey md × Nat)} {st st' : NestState md}
    (hA : OpsEq ops ops' E E') (hF : FindSim find? f')
    (hc : blockNestCtx (m := CheckM md) p cvTas find? = .ok (ctx, holes))
    (h : nestSeeds ops E ctx ks st = .ok st') :
    nestSeeds ops' E' { ctx with find? := f' } ks st = .ok st' := by
  obtain ⟨hfind, hH⟩ := blockNestCtx_found hc
  exact nestSeeds_replay hA (hfind ▸ hF) (nestHoles_found hH) ks st st' h

/-- **Conjunct 4 of `DeclBlockRunJ`, replayed**: the positivity walk on the stored
constructors and the walk of the outside classes, run at `E` with `E`'s lookup, run alike at
`E'` with `E'`'s lookup, the walk's context carrying `E'`'s lookup. -/
theorem declBlockPos_replay {p : BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {holes : List (Expr md)}
    {Ms : List (TargetMajor md)} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List (Expr md))} {pos st : NestState md}
    (hA : OpsEq ops ops' E E') (hF : FindSim E.find? E'.find?)
    (hc : blockNestCtx (m := CheckM md) p.toBlockShape cvTas E.find? = .ok (ctx, holes))
    (h₁ : checkBlockPositivity ops E E.find? p cvTas ctorsAs = .ok (kinds, nfs, pos))
    (h₂ : nestSeeds ops E ctx (classSeeds ctx holes Ms) pos = .ok st) :
    checkBlockPositivity ops' E' E'.find? p cvTas ctorsAs = .ok (kinds, nfs, pos) ∧
      nestSeeds ops' E' { ctx with find? := E'.find? } (classSeeds ctx holes Ms) pos = .ok st :=
  ⟨checkBlockPositivity_replay hA hF h₁, nestSeeds_replay_block hA hF hc h₂⟩

end Ix.Kernel.Semantics
