module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through block positivity: the pure helpers (`BlockRenPosTerm`)

The syntactic operations of the positivity walk (`IxCK/Kernel/Inductives/Positivity.lean`) —
whole-application replacement (`replaceApps`), the canonical crests (`nestCanonCrest`,
`nestCrest`), the hole read-back (`nestHoleImg`), the term depth, the uniform-occurrence
gate's scans, the container lookups (`nestContainer`, `nestBlockOf`, `nestFrameMates`,
`nestArity`), the holes and seeds — at renamed arguments: each commutes with the renaming
on good arguments and keeps goodness.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel.RenPos

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}

/-! ## Generic list and option facts -/

theorem getD_map_key (l : List (Key md)) (i : Nat) :
    (l.map (Key.map f)).getD i default = (l.getD i default).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem getD_mem {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem map_ite {α β : Type} (g : α → β) (c : Prop) [Decidable c] (a b : Option α) :
    (if c then a else b).map g = if c then a.map g else b.map g := by
  split <;> rfl

theorem mapIdx_map_comm {α α' β β' : Type} {l : List α} {g : α → α'} {F : Nat → α → β}
    {F' : Nat → α' → β'} {k : β → β'} (hF : ∀ i a, F' i (g a) = k (F i a)) :
    (l.map g).mapIdx F' = (l.mapIdx F).map k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some a => exact congrArg some (hF i a)

theorem mapM_option_map {α β β' : Type} {F : α → Option β} {F' : α → Option β'} {g : β → β'} :
    ∀ {l : List α}, (∀ x ∈ l, F' x = (F x).map g) → l.mapM F' = (l.mapM F).map (List.map g)
  | [], _ => rfl
  | x :: l, hl => by
    simp only [List.mapM_cons, hl x List.mem_cons_self,
      mapM_option_map (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    cases F x <;> cases l.mapM F <;> rfl

theorem mapM_option_good {α β : Type} {F : α → Option β} {G : β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ b, F x = some b → G b) → ∀ {bs : List β}, l.mapM F = some bs →
      ∀ b ∈ bs, G b
  | [], _, bs, h => by
    simp only [List.mapM_nil] at h
    cases h
    intro b hb
    nomatch hb
  | x :: l, hl, bs, h => by
    simp only [List.mapM_cons] at h
    cases hx : F x with
    | none => rw [hx] at h; nomatch h
    | some b0 =>
      rw [hx] at h
      cases hr : l.mapM F with
      | none => rw [hr] at h; nomatch h
      | some bs0 =>
        rw [hr] at h
        cases h
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hl x List.mem_cons_self _ hx
        · exact mapM_option_good (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr b hb

/-! ## Whole-application replacement -/

theorem phApp?_map (b : Nat) (e : Expr md) : ∀ n : Nat,
    (e.mapKeys f).phApp? b n = (e.phApp? b n).map (fun p => (p.1.map f, p.2)) := by
  induction e with
  | app g a ihg _ =>
    intro n
    cases n with
    | zero => cases a <;> rfl
    | succ n =>
      cases a with
      | fvar j t =>
        show (if j = b + n then (g.mapKeys f).phApp? b n else none) =
          (if j = b + n then g.phApp? b n else none).map _
        rw [map_ite, ihg n]
        rfl
      | _ => rfl
  | const c us => intro n; cases n <;> rfl
  | _ => intro n; cases n <;> rfl

theorem phApp?_good (b : Nat) (e : Expr md) : e.Good P → ∀ {n : Nat} {p : Key md × List Level},
    e.phApp? b n = some p → p.1.Good P := by
  induction e with
  | const c us =>
    intro he n p h
    cases n with
    | zero => cases h; exact he
    | succ n => nomatch h
  | app g a ihg _ =>
    intro he n p h
    cases n with
    | zero => cases a <;> nomatch h
    | succ n =>
      cases a with
      | fvar j t =>
        change (if j = b + n then g.phApp? b n else none) = some p at h
        split at h
        · exact ihg he.1 h
        · nomatch h
      | _ => nomatch h
  | _ => intro _ n p h; cases n <;> nomatch h

section ReplaceApps

variable {g : Key md → List Level → Option (Expr md)} {g' : Key md' → List Level → Option (Expr md')}

theorem appHole?_map (hg : ∀ c us, c.Good P → g' (c.map f) us = (g c us).map (Expr.mapKeys f))
    (b n : Nat) {e : Expr md} (he : e.Good P) :
    (e.mapKeys f).appHole? g' b n = (e.appHole? g b n).map (Expr.mapKeys f) := by
  unfold Expr.appHole?
  rw [phApp?_map]
  cases h : e.phApp? b n with
  | none => rfl
  | some p => exact hg p.1 p.2 (phApp?_good b e he h)

theorem appHole?_good (hg : ∀ c us r, g c us = some r → r.Good P) {b n : Nat} {e r : Expr md}
    (h : e.appHole? g b n = some r) : r.Good P := by
  unfold Expr.appHole? at h
  cases hp : e.phApp? b n with
  | none => rw [hp] at h; nomatch h
  | some p => rw [hp] at h; exact hg p.1 p.2 r h

theorem replaceApps_map (hg : ∀ c us, c.Good P → g' (c.map f) us = (g c us).map (Expr.mapKeys f))
    (b n : Nat) : ∀ {e : Expr md}, e.Good P →
      (e.mapKeys f).replaceApps g' b n = (e.replaceApps g b n).mapKeys f
  | .app a x, he => by
    have h := appHole?_map hg b n (e := .app a x) he
    simp only [Expr.mapKeys] at h
    simp only [Expr.mapKeys, Expr.replaceApps, h, replaceApps_map hg b n he.1,
      replaceApps_map hg b n he.2]
    cases (Expr.app a x).appHole? g b n <;> rfl
  | .const c us, he => by
    have h := appHole?_map hg b n (e := .const c us) he
    simp only [Expr.mapKeys] at h
    simp only [Expr.mapKeys, Expr.replaceApps, h]
    cases (Expr.const c us).appHole? g b n <;> rfl
  | .lam t body m, he => by
    simp only [Expr.mapKeys, Expr.replaceApps, replaceApps_map hg b n he.1,
      replaceApps_map hg b n he.2]
  | .forallE t body m, he => by
    simp only [Expr.mapKeys, Expr.replaceApps, replaceApps_map hg b n he.1,
      replaceApps_map hg b n he.2]
  | .letE t v body lm, he => by
    simp only [Expr.mapKeys, Expr.replaceApps, replaceApps_map hg b n he.1,
      replaceApps_map hg b n he.2.1, replaceApps_map hg b n he.2.2]
  | .proj s i x, he => by
    simp only [Expr.mapKeys, Expr.replaceApps, replaceApps_map hg b n he.2]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => rfl

theorem replaceApps_good (hg : ∀ c us r, g c us = some r → r.Good P) (b n : Nat) :
    ∀ {e : Expr md}, e.Good P → (e.replaceApps g b n).Good P
  | .app a x, he => by
    simp only [Expr.replaceApps]
    cases h : (Expr.app a x).appHole? g b n with
    | none => exact ⟨replaceApps_good hg b n he.1, replaceApps_good hg b n he.2⟩
    | some r => exact appHole?_good hg h
  | .const c us, he => by
    simp only [Expr.replaceApps]
    cases h : (Expr.const c us).appHole? g b n with
    | none => exact he
    | some r => exact appHole?_good hg h
  | .lam t body m, he => ⟨replaceApps_good hg b n he.1, replaceApps_good hg b n he.2⟩
  | .forallE t body m, he => ⟨replaceApps_good hg b n he.1, replaceApps_good hg b n he.2⟩
  | .letE t v body lm, he =>
    ⟨replaceApps_good hg b n he.1, replaceApps_good hg b n he.2.1, replaceApps_good hg b n he.2.2⟩
  | .proj s i x, he => ⟨he.1, replaceApps_good hg b n he.2⟩
  | .bvar _, he | .fvar _ _, he | .sort _, he | .lit _, he => he

theorem replaceAppsMemo_map
    (hg : ∀ c us, c.Good P → g' (c.map f) us = (g c us).map (Expr.mapKeys f)) (b n : Nat)
    {e : Expr md} (he : e.Good P) :
    (e.mapKeys f).replaceAppsMemo g' b n = (e.replaceAppsMemo g b n).mapKeys f := by
  rw [Expr.replaceAppsMemo_eq, Expr.replaceAppsMemo_eq, replaceApps_map hg b n he]

theorem replaceAppsMemo_good (hg : ∀ c us r, g c us = some r → r.Good P) (b n : Nat)
    {e : Expr md} (he : e.Good P) : (e.replaceAppsMemo g b n).Good P := by
  rw [Expr.replaceAppsMemo_eq]
  exact replaceApps_good hg b n he

end ReplaceApps

/-! ## Canonical crests -/

theorem nestCanonSub_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (us : List Level) (n : Nat) (c : Key md) (v : List Level) (hc : c.Good P) :
    nestCanonSub (names.map (Key.map f)) us n (c.map f) v =
      (nestCanonSub names us n c v).map (Expr.mapKeys f) := by
  unfold nestCanonSub
  rw [findIdx?_beq_map hf hn hc]
  by_cases hv : (v == us) = true
  · rw [if_pos hv, if_pos hv]
    cases names.findIdx? (· == c) <;> rfl
  · rw [if_neg hv, if_neg hv]
    rfl

theorem nestCanonSub_good {names : List (Key md)} {us : List Level} {n : Nat} {c : Key md}
    {v : List Level} {r : Expr md} (h : nestCanonSub names us n c v = some r) : r.Good P := by
  unfold nestCanonSub at h
  split at h
  · cases hx : names.findIdx? (· == c) with
    | none => rw [hx] at h; nomatch h
    | some m => rw [hx] at h; cases h; trivial
  · nomatch h

@[simp] theorem nestPhs_map (n : Nat) :
    (nestPhs n : List (Expr md)).map (Expr.mapKeys f) = nestPhs n := by
  simp only [nestPhs, List.map_map]
  rfl

theorem nestPhs_good (n : Nat) : Expr.GoodList P (nestPhs n : List (Expr md)) := by
  intro e he
  simp only [nestPhs, List.mem_map] at he
  obtain ⟨i, _, rfl⟩ := he
  trivial

theorem nestCanonCrest_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (us : List Level) (n : Nat) {cty : Expr md} (hc : cty.Good P) :
    nestCanonCrest (names.map (Key.map f)) us n (cty.mapKeys f) =
      (nestCanonCrest names us n cty).map (Expr.mapKeys f) := by
  unfold nestCanonCrest
  rw [← nestPhs_map (f := f) n, instPisWith_map]
  cases h : instPisWith (nestPhs n) cty with
  | none => rfl
  | some r =>
    have hr := instPisWith_good (nestPhs_good n) hc h
    exact congrArg some
      (replaceAppsMemo_map (fun c v hc' => nestCanonSub_map hf hn us n c v hc') 0 n hr)

theorem nestCanonCrest_good {names : List (Key md)} {us : List Level} {n : Nat} {cty r : Expr md}
    (hc : cty.Good P) (h : nestCanonCrest names us n cty = some r) : r.Good P := by
  unfold nestCanonCrest at h
  cases hi : instPisWith (nestPhs n) cty with
  | none => rw [hi] at h; nomatch h
  | some t =>
    rw [hi] at h
    cases h
    exact replaceAppsMemo_good (fun _ _ _ h' => nestCanonSub_good h') 0 n
      (instPisWith_good (nestPhs_good n) hc hi)

theorem nestKeyMap_map (ds holes : List (Expr md)) (i : Nat) :
    nestKeyMap (ds.map (Expr.mapKeys f)) (holes.map (Expr.mapKeys f)) i =
      (nestKeyMap ds holes i).map (Expr.mapKeys f) := by
  simp only [nestKeyMap, List.length_map, List.getElem?_map, map_ite]

theorem nestKeyMap_good {ds holes : List (Expr md)} (hds : Expr.GoodList P ds)
    (hholes : Expr.GoodList P holes) {i : Nat} {r : Expr md} (h : nestKeyMap ds holes i = some r) :
    r.Good P := by
  unfold nestKeyMap at h
  split at h
  · exact GoodList.getElem? hds h
  · exact GoodList.getElem? hholes h

theorem nestCrest_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (us : List Level) (ds holes : List (Expr md)) {cty : Expr md} (hc : cty.Good P) :
    nestCrest (names.map (Key.map f)) us (ds.map (Expr.mapKeys f)) (holes.map (Expr.mapKeys f))
        (cty.mapKeys f) =
      (nestCrest names us ds holes cty).map (Expr.mapKeys f) := by
  unfold nestCrest
  rw [List.length_map, nestCanonCrest_map hf hn us ds.length hc]
  cases nestCanonCrest names us ds.length cty with
  | none => rfl
  | some r => exact congrArg some (Expr.replaceFVarsMemo_map (nestKeyMap_map ds holes) r)

theorem nestCrest_good {names : List (Key md)} {us : List Level} {ds holes : List (Expr md)}
    (hds : Expr.GoodList P ds) (hholes : Expr.GoodList P holes) {cty r : Expr md}
    (hc : cty.Good P) (h : nestCrest names us ds holes cty = some r) : r.Good P := by
  unfold nestCrest at h
  cases hi : nestCanonCrest names us ds.length cty with
  | none => rw [hi] at h; nomatch h
  | some t =>
    rw [hi] at h
    cases h
    exact Expr.replaceFVarsMemo_good (fun _ _ h' => nestKeyMap_good hds hholes h')
      (nestCanonCrest_good hc hi)

/-! ## Term depth -/

/-- The structural term depth (`fvar` annotations not descended): the spec of the
memoized `Expr.depthGo`. -/
def depthS : Expr md → Nat
  | .app g a => max (depthS g) (depthS a) + 1
  | .lam t b _ => max (depthS t) (depthS b) + 1
  | .forallE t b _ => max (depthS t) (depthS b) + 1
  | .letE t v b _ => max (max (depthS t) (depthS v)) (depthS b) + 1
  | .proj _ _ x => depthS x + 1
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _ => 1

def DepthMemoInv (memo : Std.HashMap (Expr md) Nat) : Prop :=
  ∀ (k : Expr md) (v : Nat), memo[k]? = some v → v = depthS k

theorem DepthMemoInv.insert {memo : Std.HashMap (Expr md) Nat} (hm : DepthMemoInv memo)
    {e : Expr md} {r : Nat} (heq : r = depthS e) : DepthMemoInv (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm k v hk

theorem depthGo_spec : ∀ (e : Expr md) {memo : Std.HashMap (Expr md) Nat}, DepthMemoInv memo →
    (Expr.depthGo memo e).1 = depthS e ∧ DepthMemoInv (Expr.depthGo memo e).2 := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | const _ _ | fvar _ _ => intro memo hm; exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iha hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [depthS, h1, h3], h4.insert (by simp [depthS, h1, h3])⟩
  | lam t b _ iht ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [depthS, h1, h3], h4.insert (by simp [depthS, h1, h3])⟩
  | forallE t b _ iht ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [depthS, h1, h3], h4.insert (by simp [depthS, h1, h3])⟩
  | letE t v b _ iht ihv ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihv h2; obtain ⟨h5, h6⟩ := ihb h4
      exact ⟨by simp [depthS, h1, h3, h5], h6.insert (by simp [depthS, h1, h3, h5])⟩
  | proj s i x ih =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      exact ⟨by simp [depthS, h1], h2.insert (by simp [depthS, h1])⟩

theorem depth_eq (e : Expr md) : e.depth = depthS e :=
  (depthGo_spec e (memo := {}) (fun _ _ h => by simp at h)).1

theorem depthS_mapKeys (e : Expr md) : depthS (e.mapKeys f) = depthS e := by
  induction e <;> simp_all [depthS]

@[simp] theorem depth_mapKeys (e : Expr md) : (e.mapKeys f).depth = e.depth := by
  rw [depth_eq, depth_eq, depthS_mapKeys]

@[simp] theorem whnfWalkFuel_mapKeys (e : Expr md) : whnfWalkFuel (e.mapKeys f) = whnfWalkFuel e := by
  simp only [whnfWalkFuel, depth_mapKeys]

/-! ## Scans of lists -/

theorem all_nestOcc_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lo hi : Nat) : ∀ {l : List (Expr md)}, Expr.GoodList P l →
      (l.map (Expr.mapKeys f)).all (fun x => !x.nestOccMemo (names.map (Key.map f)) lo hi) =
        l.all (fun x => !x.nestOccMemo names lo hi)
  | [], _ => rfl
  | a :: l, hl => by
    simp only [Expr.goodList_cons] at hl
    simp only [List.map_cons, List.all_cons, Expr.nestOccMemo_map hf hn lo hi hl.1,
      all_nestOcc_map hf hn lo hi hl.2]

theorem all_memberFree_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) :
    ∀ {l : List (Expr md)}, Expr.GoodList P l →
      (l.map (Expr.mapKeys f)).all (fun x => x.memberFree (names.map (Key.map f))) =
        l.all (fun x => x.memberFree names)
  | [], _ => rfl
  | a :: l, hl => by
    simp only [Expr.goodList_cons] at hl
    simp only [List.map_cons, List.all_cons, Expr.memberFree_map hf hn hl.1,
      all_memberFree_map hf hn hl.2]

theorem all_binders_memberFree_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) : ∀ {bs : List (Expr md × BinderMeta)}, Expr.BindersGood P bs →
      (Expr.mapBinders f bs).all (fun b => b.1.memberFree (names.map (Key.map f))) =
        bs.all (fun b => b.1.memberFree names)
  | [], _ => rfl
  | (t, m) :: bs, hbs => by
    simp only [Expr.mapBinders_cons, List.all_cons,
      Expr.memberFree_map hf hn (hbs (t, m) List.mem_cons_self),
      all_binders_memberFree_map hf hn (fun b hb => hbs b (List.mem_cons_of_mem _ hb))]

theorem any_binders_nestOcc_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) (lo hi : Nat) : ∀ {bs : List (Expr md × BinderMeta)},
      Expr.BindersGood P bs →
      (Expr.mapBinders f bs).any (fun b => b.1.nestOccMemo (names.map (Key.map f)) lo hi) =
        bs.any (fun b => b.1.nestOccMemo names lo hi)
  | [], _ => rfl
  | (t, m) :: bs, hbs => by
    simp only [Expr.mapBinders_cons, List.any_cons,
      Expr.nestOccMemo_map hf hn lo hi (hbs (t, m) List.mem_cons_self),
      any_binders_nestOcc_map hf hn lo hi (fun b hb => hbs b (List.mem_cons_of_mem _ hb))]

theorem all_fvarB_map (ds : List (Expr md)) (b : Nat) :
    (ds.map (Expr.mapKeys f)).all (fun x => x.fvarB ≤ b) = ds.all (fun x => x.fvarB ≤ b) := by
  simp only [List.all_map, Function.comp_def, Expr.fvarB_mapKeys]

theorem nestResHead_map (e : Expr md) : nestResHead (e.mapKeys f) = nestResHead e := by
  unfold nestResHead
  rw [← Expr.mapKeys_getAppFn]
  cases e.getAppFn <;> rfl

/-! ## The uniform-occurrence gate -/

theorem piDomsOcc_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lo hi : Nat) : ∀ (n : Nat) {e : Expr md}, e.Good P →
      (e.mapKeys f).piDomsOcc (names.map (Key.map f)) lo hi n = e.piDomsOcc names lo hi n
  | 0, _, _ => rfl
  | n + 1, .forallE d b _, he => by
    simp only [Expr.mapKeys, Expr.piDomsOcc, Expr.nestOccMemo_map hf hn lo hi he.1,
      piDomsOcc_map hf hn lo hi n he.2]
  | _ + 1, .bvar _, _ | _ + 1, .fvar _ _, _ | _ + 1, .sort _, _ | _ + 1, .const _ _, _
  | _ + 1, .app _ _, _ | _ + 1, .lam _ _ _, _ | _ + 1, .letE _ _ _ _, _ | _ + 1, .lit _, _
  | _ + 1, .proj _ _ _, _ => rfl

section Ctx

variable {ctx : NestCtx md} {ctx' : NestCtx md'}

theorem nestRootCanon_map (h : NestCtxRel P f ctx ctx') {cv : ConstantVal md} (hcv : cv.Good P) :
    nestRootCanon ctx' (cv.mapKeys f) = (nestRootCanon ctx cv).map (Expr.mapKeys f) := by
  unfold nestRootCanon
  rw [h.names, h.lps, h.nP, ConstantVal.mapKeys_type, ConstantVal.mapKeys_levelParams,
    ← Expr.mapKeys_instantiateLevelParams]
  exact nestCanonCrest_map h.inj h.namesGood _ _ (hcv.2.instantiateLevelParams _ _)

theorem nestRootCanon_good {cv : ConstantVal md} (hcv : cv.Good P) {r : Expr md}
    (hr : nestRootCanon ctx cv = some r) : r.Good P :=
  nestCanonCrest_good (hcv.2.instantiateLevelParams _ _) hr

theorem nestUniformOk_map (h : NestCtxRel P f ctx ctx') {cv : ConstantVal md} (hcv : cv.Good P) :
    nestUniformOk ctx' (cv.mapKeys f) = nestUniformOk ctx cv := by
  unfold nestUniformOk
  rw [nestRootCanon_map h hcv, ConstantVal.mapKeys_type, h.hiAt, h.names, h.nP,
    piDomsOcc_map h.inj h.namesGood _ _ _ hcv.2]
  cases hc : nestRootCanon ctx cv with
  | none => rfl
  | some crest =>
    simp only [Option.map_some]
    rw [Expr.nestOccMemo_map h.inj h.namesGood 0 0 (nestRootCanon_good hcv hc)]

theorem find?_uniform_map (h : NestCtxRel P f ctx ctx') :
    ∀ {cs : List (ConstantVal md × Nat)}, CtorsGood P cs →
      (ctorsMap f cs).find? (fun c => !nestUniformOk ctx' c.1) =
        (cs.find? (fun c => !nestUniformOk ctx c.1)).map (fun c => (c.1.mapKeys f, c.2))
  | [], _ => rfl
  | c :: cs, hcs => by
    rw [ctorsGood_cons] at hcs
    simp only [ctorsMap_cons, List.find?_cons, nestUniformOk_map h hcs.1]
    cases nestUniformOk ctx c.1
    · rfl
    · exact find?_uniform_map h hcs.2

theorem findSome?_uniform_map (h : NestCtxRel P f ctx ctx') :
    ∀ {css : List (List (ConstantVal md × Nat))}, (∀ cs ∈ css, CtorsGood P cs) →
      (css.map (ctorsMap f)).findSome? (·.find? (!nestUniformOk ctx' ·.1)) =
        (css.findSome? (·.find? (!nestUniformOk ctx ·.1))).map (fun c => (c.1.mapKeys f, c.2))
  | [], _ => rfl
  | cs :: css, hcss => by
    simp only [List.map_cons, List.findSome?_cons, find?_uniform_map h (hcss cs List.mem_cons_self)]
    cases cs.find? (fun c => !nestUniformOk ctx c.1)
    · exact findSome?_uniform_map h (fun cs' h' => hcss cs' (List.mem_cons_of_mem _ h'))
    · rfl

theorem nestUniform_sim (h : NestCtxRel P f ctx ctx') {css : List (List (ConstantVal md × Nat))}
    (hcss : ∀ cs ∈ css, CtorsGood P cs) :
    SimV (nestUniform (m := CheckM md) ctx css)
      (nestUniform (m := CheckM md') ctx' (css.map (ctorsMap f))) := by
  unfold nestUniform
  rw [findSome?_uniform_map h hcss]
  cases css.findSome? (·.find? (!nestUniformOk ctx ·.1))
  · exact SimV.pureT ()
  · exact SimE.throw'

/-! ## Container lookups -/

theorem nestCtorEntry_map (hf : InjOn f P) {C : Key md} (hC : C.Good P) {c : ConstantInfo md}
    (hc : c.Good P) :
    nestCtorEntry (C.map f) (c.mapKeys f) =
      (nestCtorEntry C c).map (fun r => (r.1.mapKeys f, r.2)) := by
  cases c with
  | ctorInfo cv nPc nF =>
    simp only [ConstantInfo.mapKeys, nestCtorEntry, ConstantVal.mapKeys_type, Expr.stripPis_mapKeys]
    cases hs : cv.type.stripPis (nPc + nF) with
    | none => rfl
    | some q =>
      obtain ⟨bs, body⟩ := q
      have hb := (Expr.stripPis_good hc.2 hs).2
      simp only [Option.map_some, Expr.mapTele, ← Expr.mapKeys_getAppFn]
      have hfn := hb.getAppFn
      generalize body.getAppFn = fn at hfn ⊢
      cases fn with
      | const n us =>
        simp only [Expr.mapKeys, Key.map_beq hf hfn hC]
        cases n == C <;> rfl
      | _ => rfl
  | _ => rfl

theorem nestCtorEntry_good {C : Key md} {c : ConstantInfo md} (hc : c.Good P)
    {r : ConstantVal md × Nat × Nat} (h : nestCtorEntry C c = some r) : r.1.Good P := by
  cases c with
  | ctorInfo cv nPc nF =>
    unfold nestCtorEntry at h
    simp only at h
    cases hs : cv.type.stripPis (nPc + nF) with
    | none => rw [hs] at h; nomatch h
    | some q =>
      rw [hs] at h
      obtain ⟨bs, body⟩ := q
      simp only at h
      cases hb : body.getAppFn with
      | const n us =>
        rw [hb] at h
        simp only at h
        cases hnc : n == C with
        | false => simp only [hnc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
        | true =>
          simp only [hnc, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          exact hc
      | _ => rw [hb] at h; nomatch h
  | _ => nomatch h

theorem mapM_ctors_map (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    ∀ {l : List (Key md)}, (∀ k ∈ l, k.Good P) →
      (l.map (Key.map f)).mapM (fun n => (ctx'.find? n).bind (nestCtorEntry (C.map f))) =
        (l.mapM (fun n => (ctx.find? n).bind (nestCtorEntry C))).map
          (List.map (fun r => (r.1.mapKeys f, r.2)))
  | [], _ => rfl
  | k :: l, hl => by
    have hk := hl k List.mem_cons_self
    have ih := mapM_ctors_map h hC (fun k' h' => hl k' (List.mem_cons_of_mem _ h'))
    simp only [List.map_cons, List.mapM_cons, ih, h.find k hk]
    cases hf : ctx.find? k with
    | none => rfl
    | some c =>
      have hcg := h.good k c hk hf
      simp only [Option.map_some, Option.bind_some, nestCtorEntry_map h.inj hC hcg]
      cases nestCtorEntry C c with
      | none => rfl
      | some r => cases l.mapM (fun n => (ctx.find? n).bind (nestCtorEntry C)) <;> rfl

theorem mapM_ctors_good (h : NestCtxRel P f ctx ctx') {C : Key md} {l : List (Key md)}
    (hl : ∀ k ∈ l, k.Good P) {cs : List (ConstantVal md × Nat × Nat)}
    (hcs : l.mapM (fun n => (ctx.find? n).bind (nestCtorEntry C)) = some cs) :
    ∀ r ∈ cs, r.1.Good P := by
  refine mapM_option_good (G := fun r : ConstantVal md × Nat × Nat => r.1.Good P) ?_ hcs
  intro k hk r hr
  cases hf : ctx.find? k with
  | none => rw [hf] at hr; nomatch hr
  | some c => rw [hf] at hr; exact nestCtorEntry_good (h.good k c (hl k hk) hf) hr

theorem nestContainer_map (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    nestContainer ctx' (C.map f) = (nestContainer ctx C).map (fun q => (q.1, ctorsMap f q.2)) := by
  unfold nestContainer
  rw [h.find C hC]
  cases hf : ctx.find? C with
  | none => rfl
  | some c =>
    cases c with
    | indInfo cv caps =>
      have hcg := h.good C _ hC hf
      simp only [Option.map_some, ConstantInfo.mapKeys, IndCaps.mapKeys]
      rw [mapM_ctors_map h hC hcg.2.2.2]
      cases caps.ctors.mapM (fun n => (ctx.find? n).bind (nestCtorEntry C)) with
      | none => rfl
      | some cs =>
        cases cs with
        | nil => rfl
        | cons r rs =>
          obtain ⟨c0, n0, m0⟩ := r
          simp only [Option.map_some, List.map_cons, ctorsMap, List.map_map]
          rfl
    | _ => rfl

theorem nestContainer_good (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P)
    {q : Nat × List (ConstantVal md × Nat)} (hq : nestContainer ctx C = some q) :
    CtorsGood P q.2 := by
  unfold nestContainer at hq
  cases hf : ctx.find? C with
  | none => rw [hf] at hq; nomatch hq
  | some c =>
    rw [hf] at hq
    cases c with
    | indInfo cv caps =>
      simp only at hq
      cases hm : caps.ctors.mapM (fun n => (ctx.find? n).bind (nestCtorEntry C)) with
      | none => rw [hm] at hq; nomatch hq
      | some cs =>
        rw [hm] at hq
        have hall := mapM_ctors_good h (h.good C _ hC hf).2.2.2 hm
        simp only at hq
        cases cs with
        | nil => cases hq; exact CtorsGood.nil
        | cons r rs =>
          obtain ⟨c0, n0, m0⟩ := r
          cases hq
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact hall y hy
    | _ => nomatch hq

theorem nestBlockOf_map (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    nestBlockOf ctx' (C.map f) = (nestBlockOf ctx C).map (Key.map f) := by
  unfold nestBlockOf
  rw [h.find C hC]
  cases ctx.find? C with
  | none => rfl
  | some c => cases c <;> rfl

theorem nestBlockOf_good (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    ∀ k ∈ nestBlockOf ctx C, k.Good P := by
  unfold nestBlockOf
  cases hf : ctx.find? C with
  | none => intro k hk; nomatch hk
  | some c =>
    cases c with
    | indInfo cv caps => exact (h.good C _ hC hf).2.2.1
    | _ => intro k hk; nomatch hk

theorem eraseDups_map_key (hf : InjOn f P) : ∀ (n : Nat) {l : List (Key md)}, l.length ≤ n →
    (∀ k ∈ l, k.Good P) → (l.map (Key.map f)).eraseDups = l.eraseDups.map (Key.map f)
  | _, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => absurd hlen (by simp)
  | n + 1, a :: l, hlen, hl => by
    have ha := hl a List.mem_cons_self
    have hl' : ∀ k ∈ l, k.Good P := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons]
    have hfil : (l.map (Key.map f)).filter (fun b => !b == a.map f) =
        (l.filter (fun b => !b == a)).map (Key.map f) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro k hk
      simp only [Function.comp_apply, Key.map_beq hf (hl' k hk) ha]
    rw [hfil, eraseDups_map_key hf n
      (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen))
      (fun k hk => hl' k (List.mem_filter.mp hk).1)]

theorem nestFrameMates_map (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    nestFrameMates ctx' (C.map f) = (nestFrameMates ctx C).map (Key.map f) := by
  unfold nestFrameMates
  have hg := nestBlockOf_good h hC
  rw [nestBlockOf_map h hC, eraseDups_map_key h.inj _ (Nat.le_refl _) hg, List.filter_map]
  congr 1
  apply List.filter_congr
  intro k hk
  simp only [Function.comp_apply, bne, Key.map_beq h.inj (hg k (List.mem_eraseDups.mp hk)) hC]

theorem nestFrameMates_good (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    ∀ k ∈ nestFrameMates ctx C, k.Good P := by
  intro k hk
  unfold nestFrameMates at hk
  exact nestBlockOf_good h hC k (List.mem_eraseDups.mp (List.mem_filter.mp hk).1)

theorem nestArity_map (h : NestCtxRel P f ctx ctx') {C : Key md} (hC : C.Good P) :
    nestArity ctx' (C.map f) = nestArity ctx C := by
  unfold nestArity
  rw [h.find C hC]
  cases ctx.find? C with
  | none => rfl
  | some c =>
    cases c with
    | indInfo cv caps =>
      simp only [Option.map_some, ConstantInfo.mapKeys, ConstantVal.mapKeys_type, Expr.piBinders_mapKeys,
        Expr.mapTele, Expr.mapBinders, List.length_map]
    | _ => rfl

/-! ## Holes -/

theorem rootHoles_map (h : NestCtxRel P f ctx ctx') :
    ctx'.rootHoles = ctx.rootHoles.map (NestHole.mapKeys f) := by
  simp only [NestCtx.rootHoles, h.names, h.lps, h.params, h.nP, List.map_map]
  rfl

theorem nestHoleAt_map (h : NestCtxRel P f ctx ctx') (prog : List (NestHole md)) (i : Nat) :
    nestHoleAt ctx' (prog.map (NestHole.mapKeys f)) i =
      (nestHoleAt ctx prog i).map (NestHole.mapKeys f) := by
  unfold nestHoleAt
  rw [h.nP, rootHoles_map h, ← List.map_reverse, ← List.map_append, List.getElem?_map, map_ite]
  rfl

theorem nestHoleAt_good (h : NestCtxRel P f ctx ctx') {prog : List (NestHole md)}
    (hp : ∀ hh ∈ prog, hh.Good P) {i : Nat} {hh : NestHole md} (hr : nestHoleAt ctx prog i = some hh) :
    hh.Good P := by
  unfold nestHoleAt at hr
  split at hr
  · have hm := List.mem_of_getElem? hr
    rw [List.mem_append, List.mem_reverse] at hm
    rcases hm with hm | hm
    · simp only [NestCtx.rootHoles, List.mem_map] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      exact ⟨h.namesGood n hn, h.paramsGood⟩
    · exact hp hh hm
  · nomatch hr

theorem nestHoleImg_map (h : NestCtxRel P f ctx ctx') :
    ∀ (prog : List (NestHole md)), (∀ hh ∈ prog, hh.Good P) → ∀ i,
      nestHoleImg ctx' (prog.map (NestHole.mapKeys f)) i =
        (nestHoleImg ctx prog i).map (Expr.mapKeys f)
  | [], _, i => by
    simp only [List.map_nil, nestHoleImg, h.nP, h.hiAt, h.names, h.lps, h.params, getD_map_key,
      map_ite, Option.map_some, Option.map_none, Expr.mapKeys_mkAppN, Expr.mapKeys]
  | hh :: prog, hp, i => by
    have ih := nestHoleImg_map h prog (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    have hr : ∀ e : Expr md,
        (e.mapKeys f).replaceFVarsMemo (nestHoleImg ctx' (prog.map (NestHole.mapKeys f))) =
          (e.replaceFVarsMemo (nestHoleImg ctx prog)).mapKeys f :=
      Expr.replaceFVarsMemo_map ih
    simp only [List.map_cons, nestHoleImg, h.hiAt, List.length_map, map_ite, ih i, Option.map_some,
      NestHole.mapKeys_key, NestKey.mapKeys_cname, NestKey.mapKeys_lvls, NestKey.mapKeys_ds,
      List.map_map, Function.comp_def, hr, Expr.mapKeys_mkAppN, Expr.mapKeys]

theorem nestHoleImg_good (hn : ∀ k ∈ ctx.names, k.Good P) (hps : Expr.GoodList P ctx.params) :
    ∀ (prog : List (NestHole md)), (∀ hh ∈ prog, hh.Good P) → ∀ i r,
      nestHoleImg ctx prog i = some r → r.Good P
  | [], _, i, r, hr => by
    simp only [nestHoleImg] at hr
    split at hr
    · rename_i hc
      cases hr
      refine Expr.Good.mkAppN ?_ hps
      exact hn _ (getD_mem (by simp only [NestCtx.hiAt] at hc; omega))
    · nomatch hr
  | hh :: prog, hp, i, r, hr => by
    have hp' : ∀ x ∈ prog, x.Good P := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hh' := hp hh List.mem_cons_self
    simp only [nestHoleImg] at hr
    split at hr
    · cases hr
      refine Expr.Good.mkAppN hh'.1 ?_
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Expr.replaceFVarsMemo_good (nestHoleImg_good hn hps prog hp') (hh'.2 y hy)
    · exact nestHoleImg_good hn hps prog hp' i r hr

theorem nestCtorNf_map (h : NestCtxRel P f ctx ctx') {prog : List (NestHole md)}
    (hp : ∀ hh ∈ prog, hh.Good P) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (cv : ConstantVal md) (nds : List (Expr md × BinderMeta)) (cur : Expr md) :
    nestCtorNf ctx' (prog.map (NestHole.mapKeys f)) hi us (ds.map (Expr.mapKeys f)) (cv.mapKeys f)
        (Expr.mapBinders f nds) (cur.mapKeys f) =
      (nestCtorNf ctx prog hi us ds cv nds cur).mapKeys f := by
  have hr := Expr.replaceFVarsMemo_map (nestHoleImg_map h prog hp)
  simp only [nestCtorNf, NestCtorNf.mapKeys, closeTelescope_mapKeys, hr, List.map_map,
    Function.comp_def, ConstantVal.mapKeys_name]

theorem nestCtorNf_good (hn : ∀ k ∈ ctx.names, k.Good P) (hps : Expr.GoodList P ctx.params)
    {prog : List (NestHole md)} (hp : ∀ hh ∈ prog, hh.Good P) (hi : Nat) (us : List Level)
    {ds : List (Expr md)} (hds : Expr.GoodList P ds) {cv : ConstantVal md} (hcv : cv.Good P)
    {nds : List (Expr md × BinderMeta)} (hnds : Expr.BindersGood P nds) {cur : Expr md}
    (hcur : cur.Good P) : (nestCtorNf ctx prog hi us ds cv nds cur).Good P := by
  have hg := nestHoleImg_good hn hps prog hp
  refine ⟨hcv.1, ?_, Expr.replaceFVarsMemo_good hg (closeTelescope_good hi hnds hcur)⟩
  intro x hx
  simp only [nestCtorNf, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact Expr.replaceFVarsMemo_good hg (hds y hy)

theorem nestWalkStack_map (h : NestCtxRel P f ctx ctx') (prog : List (NestHole md))
    (ds : List (Expr md)) :
    nestWalkStack ctx' (prog.map (NestHole.mapKeys f)) (ds.map (Expr.mapKeys f)) =
      (nestWalkStack ctx prog ds).map (NestHole.mapKeys f) := by
  unfold nestWalkStack
  rw [h.hiAt, all_fvarB_map, apply_ite (List.map (NestHole.mapKeys f))]
  rfl

theorem nestWalkStack_good {prog : List (NestHole md)} (hp : ∀ hh ∈ prog, hh.Good P)
    (ds : List (Expr md)) : ∀ hh ∈ nestWalkStack ctx prog ds, hh.Good P := by
  unfold nestWalkStack
  split
  · intro hh hm; nomatch hm
  · exact hp

/-! ## Keys -/

theorem contains_map_nestKey (hf : InjOn f P) : ∀ {l : List (NestKey md)}, (∀ k ∈ l, k.Good P) →
    ∀ {k : NestKey md}, k.Good P → (l.map (NestKey.mapKeys f)).contains (k.mapKeys f) = l.contains k
  | [], _, _, _ => rfl
  | a :: l, hl, k, hk => by
    simp only [List.map_cons, List.contains_cons,
      NestKey.mapKeys_beq hf hk (hl a List.mem_cons_self),
      contains_map_nestKey hf (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hk]

theorem contains_map_nestKey_arr (hf : InjOn f P) {keys : Array (NestKey md)}
    (hks : ∀ k ∈ keys, k.Good P) {k : NestKey md} (hk : k.Good P) :
    (keys.map (NestKey.mapKeys f)).contains (k.mapKeys f) = keys.contains k := by
  rw [← Array.contains_toList, ← Array.contains_toList, Array.toList_map]
  exact contains_map_nestKey hf (fun x hx => hks x (Array.mem_toList_iff.mp hx)) hk

theorem nestAcceptGroup_map (hf : InjOn f P) (us : List Level) {ds : List (Expr md)}
    (hds : Expr.GoodList P ds) : ∀ {grp : List (Key md × Expr md)}, (∀ p ∈ grp, p.1.Good P) →
      ∀ {keys : Array (NestKey md)}, (∀ k ∈ keys, k.Good P) →
      nestAcceptGroup us (ds.map (Expr.mapKeys f)) (grp.map (fun p => (p.1.map f, p.2.mapKeys f)))
          (keys.map (NestKey.mapKeys f)) =
        (nestAcceptGroup us ds grp keys).map (NestKey.mapKeys f)
  | [], _, _, _ => rfl
  | (c, t) :: rest, hg, keys, hks => by
    have hc : (NestKey.mk c us ds).Good P := ⟨hg _ List.mem_cons_self, hds⟩
    have hg' : ∀ p ∈ rest, p.1.Good P := fun p hp => hg p (List.mem_cons_of_mem _ hp)
    have hmk : (⟨c.map f, us, ds.map (Expr.mapKeys f)⟩ : NestKey md') = (NestKey.mk c us ds).mapKeys f :=
      rfl
    simp only [List.map_cons, nestAcceptGroup, hmk, contains_map_nestKey_arr hf hks hc]
    by_cases hck : keys.contains ⟨c, us, ds⟩ = true
    · simp only [if_pos hck]
      exact nestAcceptGroup_map hf us hds hg' hks
    · simp only [if_neg hck]
      rw [← Array.map_push]
      refine nestAcceptGroup_map hf us hds hg' ?_
      intro k hk
      rcases Array.mem_push.mp hk with hk | rfl
      · exact hks k hk
      · exact hc

theorem nestAcceptGroup_good (us : List Level) {ds : List (Expr md)} (hds : Expr.GoodList P ds) :
    ∀ {grp : List (Key md × Expr md)}, (∀ p ∈ grp, p.1.Good P) →
      ∀ {keys : Array (NestKey md)}, (∀ k ∈ keys, k.Good P) →
      ∀ k ∈ nestAcceptGroup us ds grp keys, k.Good P
  | [], _, _, hks => hks
  | (c, t) :: rest, hg, keys, hks => by
    have hc : (NestKey.mk c us ds).Good P := ⟨hg _ List.mem_cons_self, hds⟩
    refine nestAcceptGroup_good us hds (fun p hp => hg p (List.mem_cons_of_mem _ hp)) ?_
    split
    · exact hks
    · intro k hk
      rcases Array.mem_push.mp hk with hk | rfl
      · exact hks k hk
      · exact hc

/-! ## The member holes and the outside seeds -/

theorem nestHoles_map (h : NestCtxRel P f ctx ctx') :
    nestHoles ctx' = (nestHoles ctx).map (·.map (Expr.mapKeys f)) := by
  unfold nestHoles
  rw [h.names, List.length_map]
  apply mapM_option_map
  intro mm hmm
  rw [List.mem_range] at hmm
  have hk : (ctx.names.getD mm default).Good P := h.namesGood _ (getD_mem hmm)
  try simp only
  rw [getD_map_key, h.find _ hk]
  cases hf : ctx.find? (ctx.names.getD mm default) with
  | none => rfl
  | some c =>
    cases c with
    | indInfo cv caps =>
      simp only [Option.map_some, ConstantInfo.mapKeys, ConstantVal.mapKeys_type, h.params,
        instPisWith_map, h.nP]
      cases instPisWith ctx.params cv.type <;> rfl
    | _ => rfl

theorem nestHoles_good (h : NestCtxRel P f ctx ctx') {holes : List (Expr md)}
    (hh : nestHoles ctx = some holes) : Expr.GoodList P holes := by
  unfold nestHoles at hh
  refine mapM_option_good ?_ hh
  intro mm hmm r hr
  rw [List.mem_range] at hmm
  have hk : (ctx.names.getD mm default).Good P := h.namesGood _ (getD_mem hmm)
  revert hr
  cases hf : ctx.find? (ctx.names.getD mm default) with
  | none => intro hr; nomatch hr
  | some c =>
    cases c with
    | indInfo cv caps =>
      intro hr
      have hcg := h.good _ _ hk hf
      simp only at hr
      cases hi : instPisWith ctx.params cv.type with
      | none => rw [hi] at hr; nomatch hr
      | some t =>
        rw [hi] at hr
        cases hr
        exact instPisWith_good (r := t) h.paramsGood hcg.1.2 hi
    | _ => intro hr; nomatch hr

theorem nestSeedOf_map (h : NestCtxRel P f ctx ctx') (holes : List (Expr md)) (I : Key md)
    (us : List Level) {ds : List (Expr md)} (hds : Expr.GoodList P ds) (nPc : Nat) :
    nestSeedOf ctx' (holes.map (Expr.mapKeys f)) (I.map f) us (ds.map (Expr.mapKeys f)) nPc =
      ((nestSeedOf ctx holes I us ds nPc).1.mapKeys f, nPc) := by
  simp only [nestSeedOf, h.names, h.lps, h.nP, h.params, NestKey.mapKeys_mk, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply]
  rw [replaceAppsMemo_map (fun c v hc => nestCanonSub_map h.inj h.namesGood _ _ c v hc) 0 _ (hds x hx),
    Expr.replaceFVarsMemo_map (nestKeyMap_map ctx.params holes)]

theorem nestSeedOf_good (hps : Expr.GoodList P ctx.params)
    {holes : List (Expr md)} (hholes : Expr.GoodList P holes) {I : Key md} (hI : I.Good P)
    (us : List Level) {ds : List (Expr md)} (hds : Expr.GoodList P ds) (nPc : Nat) :
    (nestSeedOf ctx holes I us ds nPc).1.Good P := by
  refine ⟨hI, ?_⟩
  intro x hx
  simp only [nestSeedOf, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact Expr.replaceFVarsMemo_good (fun _ _ h' => nestKeyMap_good hps hholes h')
    (replaceAppsMemo_good (fun _ _ _ h' => nestCanonSub_good h') 0 _ (hds y hy))

end Ctx

end Ix.Kernel.RenPos

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {ctx : NestCtx md} {ctx' : NestCtx md'}

/-- **The outside classes' seeds at renamed arguments** are the renamed seeds. -/
theorem classSeeds_map (hctx : NestCtxRel P f ctx ctx') (holes : List (Expr md)) :
    ∀ {Ms : List (TargetMajor md)}, (∀ M ∈ Ms, M.Good P) →
      classSeeds ctx' (holes.map (Expr.mapKeys f)) (Ms.map (TargetMajor.mapKeys f)) =
        (classSeeds ctx holes Ms).map (fun k => (k.1.mapKeys f, k.2))
  | [], _ => rfl
  | M :: Ms, hMs => by
    have ih := classSeeds_map hctx holes (fun M' h' => hMs M' (List.mem_cons_of_mem _ h'))
    have hM := hMs M List.mem_cons_self
    unfold classSeeds at ih ⊢
    cases hm : M.member.isNone <;>
      simp only [List.map_cons, List.filterMap_cons, TargetMajor.mapKeys_member, hm,
        Bool.false_eq_true, ↓reduceIte, ih, TargetMajor.mapKeys_ind, TargetMajor.mapKeys_lvls,
        TargetMajor.mapKeys_ds, TargetMajor.mapKeys_nPc,
        RenPos.nestSeedOf_map hctx holes M.ind M.lvls hM.2.1 M.nPc] <;>
      rfl

/-- The outside classes' seeds are good. -/
theorem classSeeds_good (hps : Expr.GoodList P ctx.params)
    {holes : List (Expr md)} (hholes : Expr.GoodList P holes) {Ms : List (TargetMajor md)}
    (hMs : ∀ M ∈ Ms, M.Good P) : ∀ k ∈ classSeeds ctx holes Ms, k.1.Good P := by
  intro k hk
  unfold classSeeds at hk
  rw [List.mem_filterMap] at hk
  obtain ⟨M, hM, hk⟩ := hk
  split at hk
  · cases hk
    exact RenPos.nestSeedOf_good hps hholes (hMs M hM).1 _ (hMs M hM).2.1 _
  · nomatch hk

end Ix.Kernel
