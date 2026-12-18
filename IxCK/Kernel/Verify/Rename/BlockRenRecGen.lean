module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the uniform installer: recursor term builders (`BlockRenRecGen`)

Renaming (`mapKeys`) and goodness (`Good`) for `ClassCtor` and `ClassGen`, together with
renaming commutation and goodness preservation for the pure recursor-term builders of
`IxCK/Kernel/Inductives/GenRec.lean` (`closeLams`, `ClassGen.major`, `motiveTy`, `ihParts`,
`minorTy`, `prefixBinders`, `classGenRecTy`, `classGenRule`) and `targetPiDomsWith` of
`IxCK/Kernel/Inductives/RecCheck.lean`.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}

/-! ## Renaming and goodness for `ClassCtor` and `ClassGen` -/

def ClassCtor.mapKeys (f : md.Id → md'.Id) (x : ClassCtor md) : ClassCtor md' :=
  ⟨x.cv.mapKeys f, x.nF, x.kinds, x.tyD.mapKeys f, x.tyN.mapKeys f⟩

def ClassCtor.Good (P : KeyScope md) (x : ClassCtor md) : Prop :=
  x.cv.Good P ∧ x.tyD.Good P ∧ x.tyN.Good P

@[simp] theorem ClassCtor.mapKeys_cv (x : ClassCtor md) :
    (x.mapKeys f).cv = x.cv.mapKeys f := rfl
@[simp] theorem ClassCtor.mapKeys_nF (x : ClassCtor md) :
    (x.mapKeys f).nF = x.nF := rfl
@[simp] theorem ClassCtor.mapKeys_kinds (x : ClassCtor md) :
    (x.mapKeys f).kinds = x.kinds := rfl
@[simp] theorem ClassCtor.mapKeys_tyD (x : ClassCtor md) :
    (x.mapKeys f).tyD = x.tyD.mapKeys f := rfl
@[simp] theorem ClassCtor.mapKeys_tyN (x : ClassCtor md) :
    (x.mapKeys f).tyN = x.tyN.mapKeys f := rfl

def ClassGen.mapKeys (f : md.Id → md'.Id) (g : ClassGen md) : ClassGen md' :=
  ⟨g.nP, g.params.map (Expr.mapKeys f), g.cls.map (TargetMajor.mapKeys f),
    g.formerTys.map (Expr.mapKeys f), g.slots.map (ClassSlot.mapKeys f),
    g.ctors.map (·.map (ClassCtor.mapKeys f)), g.elim, Expr.mapBinders f g.pre⟩

def ClassGen.Good (P : KeyScope md) (g : ClassGen md) : Prop :=
  Expr.GoodList P g.params ∧ (∀ M ∈ g.cls, M.Good P) ∧ Expr.GoodList P g.formerTys ∧
    (∀ s ∈ g.slots, s.Good P) ∧ (∀ xs ∈ g.ctors, ∀ x ∈ xs, x.Good P) ∧ Expr.BindersGood P g.pre

@[simp] theorem ClassGen.mapKeys_nP (g : ClassGen md) : (g.mapKeys f).nP = g.nP := rfl
@[simp] theorem ClassGen.mapKeys_params (g : ClassGen md) :
    (g.mapKeys f).params = g.params.map (Expr.mapKeys f) := rfl
@[simp] theorem ClassGen.mapKeys_cls (g : ClassGen md) :
    (g.mapKeys f).cls = g.cls.map (TargetMajor.mapKeys f) := rfl
@[simp] theorem ClassGen.mapKeys_formerTys (g : ClassGen md) :
    (g.mapKeys f).formerTys = g.formerTys.map (Expr.mapKeys f) := rfl
@[simp] theorem ClassGen.mapKeys_slots (g : ClassGen md) :
    (g.mapKeys f).slots = g.slots.map (ClassSlot.mapKeys f) := rfl
@[simp] theorem ClassGen.mapKeys_ctors (g : ClassGen md) :
    (g.mapKeys f).ctors = g.ctors.map (·.map (ClassCtor.mapKeys f)) := rfl
@[simp] theorem ClassGen.mapKeys_elim (g : ClassGen md) : (g.mapKeys f).elim = g.elim := rfl
@[simp] theorem ClassGen.mapKeys_pre (g : ClassGen md) :
    (g.mapKeys f).pre = Expr.mapBinders f g.pre := rfl
@[simp] theorem ClassGen.mapKeys_withPre (g : ClassGen md) (pre : List (Expr md × BinderMeta)) :
    ({ g with pre := pre } : ClassGen md).mapKeys f =
      { g.mapKeys f with pre := Expr.mapBinders f pre } := rfl

namespace RenRecGen

/-! ## Small list, default, binder, and option helpers -/

theorem default_key_good (hpre : P.Pre) : (default : Key md).Good P :=
  hpre .nat (by simp [preludeRoles])

theorem default_expr_mapKeys : (default : Expr md).mapKeys f = (default : Expr md') := rfl

theorem default_expr_good : (default : Expr md).Good P := trivial

theorem default_targetMajor_mapKeys :
    (default : TargetMajor md).mapKeys f = (default : TargetMajor md') := rfl

theorem default_targetMajor_good (hpre : P.Pre) : (default : TargetMajor md).Good P :=
  ⟨default_key_good hpre, Expr.goodList_nil, CtorsGood.nil, Expr.goodList_nil, fun _ h => nomatch h⟩

theorem default_classSlot_mapKeys :
    (default : ClassSlot md).mapKeys f = (default : ClassSlot md') := rfl

theorem default_classSlot_good (hpre : P.Pre) : (default : ClassSlot md).Good P :=
  ⟨default_key_good hpre, Expr.goodList_nil⟩

theorem classGen_good_withPre {g : ClassGen md} (hg : g.Good P)
    {pre : List (Expr md × BinderMeta)} (hpre : Expr.BindersGood P pre) :
    ({ g with pre := pre } : ClassGen md).Good P :=
  ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hpre⟩

theorem getD_map {α β : Type} (g : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map g).getD i (g d) = g (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem getD_cls_map (cls : List (TargetMajor md)) (c : Nat) :
    (cls.map (TargetMajor.mapKeys f)).getD c default = (cls.getD c default).mapKeys f :=
  getD_map (TargetMajor.mapKeys f) cls c default

theorem getD_exprs_map (es : List (Expr md)) (i : Nat) :
    (es.map (Expr.mapKeys f)).getD i default = (es.getD i default).mapKeys f :=
  getD_map (Expr.mapKeys f) es i default

theorem getD_slots_map (slots : List (ClassSlot md)) (s : Nat) :
    (slots.map (ClassSlot.mapKeys f)).getD s default = (slots.getD s default).mapKeys f :=
  getD_map (ClassSlot.mapKeys f) slots s default

theorem getD_ctors_map (ctors : List (List (ClassCtor md))) (c : Nat) :
    (ctors.map (·.map (ClassCtor.mapKeys f))).getD c [] =
      (ctors.getD c []).map (ClassCtor.mapKeys f) :=
  getD_map (List.map (ClassCtor.mapKeys f)) ctors c []

theorem getD_good {α : Type} {Q : α → Prop} {l : List α} (hl : ∀ x ∈ l, Q x)
    {d : α} (hd : Q d) (i : Nat) : Q (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some x => exact hl x (List.mem_of_getElem? h)

theorem goodList_drop {xs : List (Expr md)} (h : Expr.GoodList P xs) (n : Nat) :
    Expr.GoodList P (xs.drop n) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem mapBinders_append (as bs : List (Expr md × BinderMeta)) :
    Expr.mapBinders f (as ++ bs) = Expr.mapBinders f as ++ Expr.mapBinders f bs :=
  List.map_append

theorem mapBinders_length (bs : List (Expr md × BinderMeta)) :
    (Expr.mapBinders f bs).length = bs.length :=
  List.length_map _

theorem bindersGood_nil : Expr.BindersGood P ([] : List (Expr md × BinderMeta)) :=
  fun _ h => nomatch h

theorem bindersGood_cons {b : Expr md × BinderMeta} {bs : List (Expr md × BinderMeta)} :
    Expr.BindersGood P (b :: bs) ↔ b.1.Good P ∧ Expr.BindersGood P bs := by
  simp [Expr.BindersGood]

theorem bindersGood_append {as bs : List (Expr md × BinderMeta)} :
    Expr.BindersGood P (as ++ bs) ↔ Expr.BindersGood P as ∧ Expr.BindersGood P bs := by
  simp [Expr.BindersGood, or_imp, forall_and]

theorem map_classBinder_mapKeys (xs : List (Expr md)) :
    (xs.map (Expr.mapKeys f)).map classBinder = Expr.mapBinders f (xs.map classBinder) := by
  simp [Expr.mapBinders, List.map_map, Function.comp_def, classBinder, Expr.mapKeys_fvarTypeD]

theorem map_classBinder_good {xs : List (Expr md)} (h : Expr.GoodList P xs) :
    Expr.BindersGood P (xs.map classBinder) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  exact (h x hx).fvarTypeD

theorem bm_map (g : ClassGen md) : (g.mapKeys f).bm = g.bm := rfl

theorem map_binder_mapKeys (g : ClassGen md) (xs : List (Expr md)) :
    (xs.map (Expr.mapKeys f)).map (g.mapKeys f).binder = Expr.mapBinders f (xs.map g.binder) := by
  simp [Expr.mapBinders, List.map_map, Function.comp_def, ClassGen.binder, ClassGen.bm,
    Expr.mapKeys_fvarTypeD]

theorem map_binder_good (g : ClassGen md) {xs : List (Expr md)} (h : Expr.GoodList P xs) :
    Expr.BindersGood P (xs.map g.binder) := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  exact (h x hx).fvarTypeD

theorem slotVar_map (g : ClassGen md) (s : Nat) :
    (g.mapKeys f).slotVar s = (g.slotVar s).mapKeys f := rfl

theorem slotVar_good (g : ClassGen md) (s : Nat) : (g.slotVar s).Good P := trivial

theorem motiveSlot_map (slots : List (ClassSlot md)) (rc : List Nat) (c : Nat) :
    ClassRead.motiveSlot ⟨slots.map (ClassSlot.mapKeys f), rc⟩ c =
      ClassRead.motiveSlot ⟨slots, rc⟩ c := by
  unfold ClassRead.motiveSlot
  simp only [List.length_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  rw [List.getElem?_map]
  cases slots[s]? with
  | none => rfl
  | some sl => cases sl <;> rfl

theorem classRead_motiveSlot_map (r : ClassRead md) (c : Nat) :
    (r.mapKeys f).motiveSlot c = r.motiveSlot c :=
  motiveSlot_map r.slots r.recCls c

theorem motVar_map (g : ClassGen md) (c : Nat) :
    (g.mapKeys f).motVar c = (g.motVar c).mapKeys f := by
  simp only [ClassGen.motVar, ClassGen.mapKeys_slots, motiveSlot_map, slotVar_map]

theorem motVar_good (g : ClassGen md) (c : Nat) : (g.motVar c).Good P := trivial

theorem opt_pure {α : Type} (a : α) : (pure a : Option α) = some a := rfl

theorem opt_bind_map_eq {α α' β β' : Type} (g : α → α') (h : β → β')
    {o : Option α} {o' : Option α'} {k : α → Option β} {k' : α' → Option β'}
    (ho : o' = o.map g) (hk : ∀ a, k' (g a) = (k a).map h) :
    (o' >>= k') = (o >>= k).map h := by
  subst ho
  cases o with
  | none => rfl
  | some a => exact hk a

theorem opt_bind_eq_some {α β : Type} {o : Option α} {k : α → Option β} {b : β}
    (h : (o >>= k) = some b) : ∃ a, o = some a ∧ k a = some b := by
  cases o with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl, h⟩

theorem list_mapM_option_map {α β γ : Type} (h : β → γ)
    {k₁ : α → Option β} {k₂ : α → Option γ} :
    ∀ (l : List α), (∀ a ∈ l, k₂ a = (k₁ a).map h) →
      l.mapM k₂ = (l.mapM k₁).map (List.map h)
  | [], _ => rfl
  | a :: as, hk => by
    simp only [List.mapM_cons, hk a List.mem_cons_self]
    rw [list_mapM_option_map h as (fun b hb => hk b (List.mem_cons_of_mem _ hb))]
    cases k₁ a with
    | none => rfl
    | some b => cases as.mapM k₁ <;> rfl

theorem list_mapM_binders_map {α : Type} {k₁ : α → Option (Expr md × BinderMeta)}
    {k₂ : α → Option (Expr md' × BinderMeta)} (l : List α)
    (hk : ∀ a ∈ l, k₂ a = (k₁ a).map fun (t, m) => (t.mapKeys f, m)) :
    l.mapM k₂ = (l.mapM k₁).map (Expr.mapBinders f) :=
  list_mapM_option_map (fun ((t, m) : Expr md × BinderMeta) => (t.mapKeys f, m)) l hk

theorem list_mapM_option_good {α β : Type} {Q : β → Prop} {k : α → Option β} :
    ∀ {l : List α} {rs : List β},
      (∀ a ∈ l, ∀ b, k a = some b → Q b) →
      l.mapM k = some rs → ∀ b ∈ rs, Q b
  | [], rs, _, h => by cases h; intro _ hm; exact nomatch hm
  | a :: as, rs, hk, h => by
    simp only [List.mapM_cons] at h
    cases ha : k a with
    | none => rw [ha] at h; exact nomatch h
    | some b =>
      rw [ha] at h
      cases has : as.mapM k with
      | none => rw [has] at h; exact nomatch h
      | some bs =>
        rw [has] at h
        cases h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hk a List.mem_cons_self x ha
        · exact list_mapM_option_good (fun c hc => hk c (List.mem_cons_of_mem _ hc)) has x hx

theorem list_filterMapM_option_map {α β γ : Type} (h : β → γ)
    {k₁ : α → Option (Option β)} {k₂ : α → Option (Option γ)} :
    ∀ (l : List α), (∀ a ∈ l, k₂ a = (k₁ a).map (Option.map h)) →
      l.filterMapM k₂ = (l.filterMapM k₁).map (List.map h)
  | [], _ => rfl
  | a :: as, hk => by
    simp only [List.filterMapM_cons, hk a List.mem_cons_self]
    rw [list_filterMapM_option_map h as (fun b hb => hk b (List.mem_cons_of_mem _ hb))]
    cases k₁ a with
    | none => rfl
    | some ob =>
      cases ob with
      | none => cases as.filterMapM k₁ <;> rfl
      | some b => cases as.filterMapM k₁ <;> rfl

theorem list_filterMapM_option_good {α β : Type} {Q : β → Prop} {k : α → Option (Option β)} :
    ∀ {l : List α} {rs : List β},
      (∀ a ∈ l, ∀ b, k a = some (some b) → Q b) →
      l.filterMapM k = some rs → ∀ b ∈ rs, Q b
  | [], rs, _, h => by cases h; intro _ hm; exact nomatch hm
  | a :: as, rs, hk, h => by
    simp only [List.filterMapM_cons] at h
    obtain ⟨ob, ha, h⟩ := opt_bind_eq_some h
    cases ob with
    | none =>
      exact list_filterMapM_option_good (fun c hc => hk c (List.mem_cons_of_mem _ hc)) h
    | some b =>
      cases has : as.filterMapM k with
      | none => rw [has] at h; exact nomatch h
      | some bs =>
        rw [has] at h
        cases h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hk a List.mem_cons_self x ha
        · exact list_filterMapM_option_good
            (fun c hc => hk c (List.mem_cons_of_mem _ hc)) has x hx

/-! ## (1) `targetPiDomsWith` -/

theorem targetPiDomsWith_map : ∀ (xs : List (Expr md)) (e : Expr md),
    targetPiDomsWith (xs.map (Expr.mapKeys f)) (e.mapKeys f) =
      (targetPiDomsWith xs e).map (List.map (Expr.mapKeys f))
  | [], _ => rfl
  | x :: xs, .forallE d b _ => by
    simp only [List.map_cons, Expr.mapKeys, targetPiDomsWith]
    rw [← Expr.mapKeys_instantiate1, targetPiDomsWith_map xs]
    cases targetPiDomsWith xs (b.instantiate1 x) <;> rfl
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

theorem targetPiDomsWith_good : ∀ {xs : List (Expr md)} {e : Expr md} {ds : List (Expr md)},
    Expr.GoodList P xs → e.Good P → targetPiDomsWith xs e = some ds → Expr.GoodList P ds
  | [], _, _, _, _, h => by cases h; exact Expr.goodList_nil
  | x :: xs, .forallE d b _, ds, hxs, he, h => by
    simp only [Expr.goodList_cons] at hxs
    simp only [targetPiDomsWith] at h
    cases h₀ : targetPiDomsWith xs (b.instantiate1 x) with
    | none => rw [h₀] at h; exact nomatch h
    | some ds₀ =>
      rw [h₀] at h
      cases h
      simp only [Expr.goodList_cons]
      exact ⟨he.1, targetPiDomsWith_good hxs.2 (he.2.instantiate1 hxs.1 0) h₀⟩
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h
  | _ :: _, .lam _ _ _, _, _, _, h | _ :: _, .letE _ _ _ _, _, _, _, h
  | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => nomatch h

/-! ## (2) `closeLams` -/

theorem closeLams_mapKeys : ∀ (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md),
    closeLams (Expr.mapBinders f bs) i (body.mapKeys f) = (closeLams bs i body).mapKeys f
  | [], _, _ => rfl
  | (dom, bm) :: bs, i, body => by
    simp only [Expr.mapBinders_cons, closeLams, closeLams_mapKeys bs (i + 1) body,
      Expr.mapKeys_abstract1, Expr.mapKeys]

theorem closeLams_good : ∀ {bs : List (Expr md × BinderMeta)} (i : Nat) {body : Expr md},
    Expr.BindersGood P bs → body.Good P → (closeLams bs i body).Good P
  | [], _, _, _, hb => hb
  | (dom, bm) :: bs, i, body, hbs, hb => by
    simp only [closeLams, Expr.Good]
    refine ⟨hbs _ List.mem_cons_self, Expr.Good.abstract1 ?_ i 0⟩
    exact closeLams_good (i + 1) (fun b h => hbs b (List.mem_cons_of_mem _ h)) hb

/-! ## (3) `major`, `motiveTy`, `ihParts`, `minorTy`, `classGenRecTy` -/

theorem major_map (g : ClassGen md) (c d : Nat) :
    (g.mapKeys f).major c d = (g.major c d).map (Expr.mapDoms f) := by
  unfold ClassGen.major
  dsimp only [ClassGen.mapKeys_cls, ClassGen.mapKeys_formerTys]
  rw [getD_cls_map, getD_exprs_map]
  dsimp only [TargetMajor.mapKeys_ds, TargetMajor.mapKeys_nIdx, TargetMajor.mapKeys_ind,
    TargetMajor.mapKeys_lvls]
  refine opt_bind_map_eq (Expr.mapKeys f) (Expr.mapDoms f) (instPisWith_map _ _) fun ty => ?_
  refine opt_bind_map_eq (Expr.mapDoms f) (Expr.mapDoms f) (openPisAtFvars_mapKeys _ _ _) fun p => ?_
  obtain ⟨ifs, _⟩ := p
  simp only [Expr.mapDoms, opt_pure, Option.map_some, Expr.mapKeys_mkAppN, Expr.mapKeys,
    List.map_append]

theorem major_good (hpre : P.Pre) {g : ClassGen md} (hg : g.Good P) {c d : Nat}
    {ifs : List (Expr md)} {maj : Expr md} (h : g.major c d = some (ifs, maj)) :
    Expr.GoodList P ifs ∧ maj.Good P := by
  unfold ClassGen.major at h
  dsimp only at h
  have hci : (g.cls.getD c default).Good P := getD_good hg.2.1 (default_targetMajor_good hpre) c
  have hft : (g.formerTys.getD c default).Good P := getD_good hg.2.2.1 default_expr_good c
  obtain ⟨ty, hty, h⟩ := opt_bind_eq_some h
  have htyG : ty.Good P := instPisWith_good hci.2.1 hft hty
  obtain ⟨⟨ifs₀, r₀⟩, ho, h⟩ := opt_bind_eq_some h
  cases h
  have hifs : Expr.GoodList P ifs₀ := (Expr.openPisAtFvars_good htyG ho).1
  exact ⟨hifs, Expr.Good.mkAppN hci.1 (Expr.goodList_append.mpr ⟨hci.2.1, hifs⟩)⟩

theorem motiveTy_map (g : ClassGen md) (c d : Nat) :
    (g.mapKeys f).motiveTy c d = (g.motiveTy c d).map (Expr.mapKeys f) := by
  unfold ClassGen.motiveTy
  refine opt_bind_map_eq (Expr.mapDoms f) (Expr.mapKeys f) (major_map _ _ _) fun p => ?_
  obtain ⟨ifs, maj⟩ := p
  simp only [Expr.mapDoms, ClassGen.mapKeys_elim, opt_pure, Option.map_some]
  rw [map_classBinder_mapKeys,
    show (Expr.forallE (maj.mapKeys f) (.sort g.elim) default : Expr md') =
      (Expr.forallE maj (.sort g.elim) default).mapKeys f from rfl,
    closeTelescope_mapKeys]

theorem motiveTy_good (hpre : P.Pre) {g : ClassGen md} (hg : g.Good P) {c d : Nat} {r : Expr md}
    (h : g.motiveTy c d = some r) : r.Good P := by
  unfold ClassGen.motiveTy at h
  obtain ⟨⟨ifs, maj⟩, hm, h⟩ := opt_bind_eq_some h
  obtain ⟨hifs, hmaj⟩ := major_good hpre hg hm
  cases h
  exact closeTelescope_good d (map_classBinder_good hifs) ⟨hmaj, trivial⟩

theorem ihParts_map (g : ClassGen md) (t tele : Nat) (w : Expr md) (d : Nat) :
    (g.mapKeys f).ihParts t tele (w.mapKeys f) d =
      (g.ihParts t tele w d).map fun p => (p.1.map (Expr.mapKeys f), p.2.map (Expr.mapKeys f)) := by
  unfold ClassGen.ihParts
  dsimp only [ClassGen.mapKeys_cls]
  rw [getD_cls_map, TargetMajor.mapKeys_nPc]
  refine opt_bind_map_eq (Expr.mapDoms f)
    (fun (p : List (Expr md) × List (Expr md)) =>
      (p.1.map (Expr.mapKeys f), p.2.map (Expr.mapKeys f)))
    (openPisAtFvars_mapKeys _ _ _) fun p => ?_
  obtain ⟨xs, leaf⟩ := p
  simp only [Expr.mapDoms, opt_pure, Option.map_some, Expr.getAppArgs_mapKeys, List.map_drop]

theorem ihParts_good {g : ClassGen md} {t tele : Nat} {w : Expr md} {d : Nat}
    {xs idx : List (Expr md)} (hw : w.Good P) (h : g.ihParts t tele w d = some (xs, idx)) :
    Expr.GoodList P xs ∧ Expr.GoodList P idx := by
  unfold ClassGen.ihParts at h
  obtain ⟨⟨xs₀, leaf⟩, ho, h⟩ := opt_bind_eq_some h
  obtain ⟨hxs, hleaf⟩ := Expr.openPisAtFvars_good hw ho
  cases h
  exact ⟨hxs, goodList_drop hleaf.getAppArgs _⟩

theorem minorTy_map (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) :
    (g.mapKeys f).minorTy c (x.mapKeys f) d = (g.minorTy c x d).map (Expr.mapKeys f) := by
  unfold ClassGen.minorTy
  dsimp only [ClassGen.mapKeys_cls, ClassCtor.mapKeys_nF, ClassCtor.mapKeys_tyD,
    ClassCtor.mapKeys_tyN, ClassCtor.mapKeys_kinds, ClassCtor.mapKeys_cv, ConstantVal.mapKeys_name]
  rw [getD_cls_map]
  dsimp only [TargetMajor.mapKeys_nPc, TargetMajor.mapKeys_lvls, TargetMajor.mapKeys_ds]
  refine opt_bind_map_eq (Expr.mapDoms f) (Expr.mapKeys f) (openPisAtFvars_mapKeys _ _ _) fun p => ?_
  obtain ⟨fvs, res⟩ := p
  dsimp only [Expr.mapDoms]
  refine opt_bind_map_eq (List.map (Expr.mapKeys f)) (Expr.mapKeys f)
    (targetPiDomsWith_map _ _) fun ws => ?_
  refine opt_bind_map_eq (Expr.mapBinders f) (Expr.mapKeys f)
    (list_mapM_binders_map _ fun l _ => ?_) fun ihs => ?_
  · dsimp only
    rw [getD_exprs_map]
    refine opt_bind_map_eq (fun (q : List (Expr md) × List (Expr md)) =>
        (q.1.map (Expr.mapKeys f), q.2.map (Expr.mapKeys f)))
      (fun ((t, m) : Expr md × BinderMeta) => (t.mapKeys f, m)) (ihParts_map _ _ _ _ _) fun q => ?_
    obtain ⟨xs, idx⟩ := q
    simp only [opt_pure, Option.map_some, bm_map, motVar_map]
    rw [← closeTelescope_mapKeys]
    simp only [map_binder_mapKeys, getD_exprs_map, Expr.mapKeys_mkAppN, List.map_append,
      List.map_cons, List.map_nil]
  · simp only [opt_pure, Option.map_some, motVar_map]
    rw [← closeTelescope_mapKeys]
    simp only [mapBinders_append, map_binder_mapKeys, Expr.mapKeys_mkAppN, List.map_append,
      List.map_cons, List.map_nil, Expr.getAppArgs_mapKeys, List.map_drop, Expr.mapKeys]

theorem minorTy_good {g : ClassGen md} (hg : g.Good P) {c : Nat}
    {x : ClassCtor md} (hx : x.Good P) {d : Nat} {r : Expr md}
    (h : g.minorTy c x d = some r) : r.Good P := by
  unfold ClassGen.minorTy at h
  dsimp only at h
  have hds : Expr.GoodList P (g.cls.getD c default).ds := by
    rw [List.getD_eq_getElem?_getD]
    cases hm : g.cls[c]? with
    | none => exact Expr.goodList_nil
    | some M => exact (hg.2.1 M (List.mem_of_getElem? hm)).2.1
  obtain ⟨⟨fvs, res⟩, ho, h⟩ := opt_bind_eq_some h
  obtain ⟨hfvs, hres⟩ := Expr.openPisAtFvars_good hx.2.1 ho
  obtain ⟨ws, hws_eq, h⟩ := opt_bind_eq_some h
  have hws : Expr.GoodList P ws := targetPiDomsWith_good hfvs hx.2.2 hws_eq
  obtain ⟨ihs, hihs_eq, h⟩ := opt_bind_eq_some h
  cases h
  have hihs : Expr.BindersGood P ihs :=
    list_mapM_option_good (Q := fun b : Expr md × BinderMeta => b.1.Good P)
      (fun l _ b hb => by
        dsimp only at hb
        obtain ⟨⟨xs, idx⟩, hpart, hb⟩ := opt_bind_eq_some hb
        cases hb
        obtain ⟨hxs, hidx⟩ := ihParts_good (getD_good hws default_expr_good _) hpart
        refine closeTelescope_good _ (map_binder_good g hxs) ?_
        refine Expr.Good.mkAppN (motVar_good g _) ?_
        refine Expr.goodList_append.mpr ⟨hidx, Expr.goodList_cons.mpr ⟨?_, Expr.goodList_nil⟩⟩
        exact Expr.Good.mkAppN (getD_good hfvs default_expr_good _) hxs)
      hihs_eq
  refine closeTelescope_good d (bindersGood_append.mpr ⟨map_binder_good g hfvs, hihs⟩) ?_
  refine Expr.Good.mkAppN (motVar_good g c) ?_
  refine Expr.goodList_append.mpr
    ⟨goodList_drop hres.getAppArgs _, Expr.goodList_cons.mpr ⟨?_, Expr.goodList_nil⟩⟩
  exact Expr.Good.mkAppN hx.1.1 (Expr.goodList_append.mpr ⟨hds, hfvs⟩)

theorem classGenRecTy_map (g : ClassGen md) (c : Nat) :
    classGenRecTy (g.mapKeys f) c = (classGenRecTy g c).map (Expr.mapKeys f) := by
  unfold classGenRecTy
  dsimp only [ClassGen.mapKeys_pre]
  rw [mapBinders_length]
  refine opt_bind_map_eq (Expr.mapDoms f) (Expr.mapKeys f) (major_map _ _ _) fun p => ?_
  obtain ⟨ifs, maj⟩ := p
  simp only [Expr.mapDoms, List.length_map, bm_map, motVar_map, opt_pure, Option.map_some]
  rw [← closeTelescope_mapKeys]
  simp only [mapBinders_append, Expr.mapBinders_cons, Expr.mapBinders_nil, map_binder_mapKeys,
    Expr.mapKeys_mkAppN, List.map_append, List.map_cons, List.map_nil, Expr.mapKeys]

theorem classGenRecTy_good (hpre : P.Pre) {g : ClassGen md} (hg : g.Good P) {c : Nat} {r : Expr md}
    (h : classGenRecTy g c = some r) : r.Good P := by
  unfold classGenRecTy at h
  dsimp only at h
  obtain ⟨⟨ifs, maj⟩, hm, h⟩ := opt_bind_eq_some h
  obtain ⟨hifs, hmaj⟩ := major_good hpre hg hm
  cases h
  refine closeTelescope_good 0 ?_ ?_
  · exact bindersGood_append.mpr ⟨bindersGood_append.mpr ⟨hg.2.2.2.2.2, map_binder_good g hifs⟩,
      bindersGood_cons.mpr ⟨hmaj, bindersGood_nil⟩⟩
  · exact Expr.Good.mkAppN (motVar_good g c)
      (Expr.goodList_append.mpr ⟨hifs, Expr.goodList_cons.mpr ⟨hmaj, Expr.goodList_nil⟩⟩)

/-! ## (4) `prefixBinders` -/

theorem slots_getD_minor_good {slots : List (ClassSlot md)} (hs : ∀ sl ∈ slots, sl.Good P)
    {s c : Nat} {C : Key md} {ihs : List (Nat × Nat)}
    (h : slots.getD s default = .minor c C ihs) : C.Good P := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hget : slots[s]? with
  | none => rw [hget] at h; exact nomatch h
  | some sl =>
    rw [hget] at h
    simp only [Option.getD_some] at h
    subst h
    exact hs _ (List.mem_of_getElem? hget)

theorem find?_ctor_map (hf : InjOn f P) {xs : List (ClassCtor md)} (hxs : ∀ x ∈ xs, x.Good P)
    {C : Key md} (hC : C.Good P) :
    (xs.map (ClassCtor.mapKeys f)).find? (·.cv.name == C.map f) =
      (xs.find? (·.cv.name == C)).map (ClassCtor.mapKeys f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hxs
    simp only [List.map_cons, List.find?_cons, ClassCtor.mapKeys_cv, ConstantVal.mapKeys_name,
      Key.map_beq hf hxs.1.1.1 hC]
    cases (x.cv.name == C) <;> simp [ih hxs.2]

theorem prefixBinders_map (hf : InjOn f P) {g : ClassGen md} (hg : g.Good P) :
    (g.mapKeys f).prefixBinders = g.prefixBinders.map (Expr.mapBinders f) := by
  unfold ClassGen.prefixBinders
  dsimp only [ClassGen.mapKeys_slots, ClassGen.mapKeys_nP, ClassGen.mapKeys_params]
  rw [List.length_map]
  refine opt_bind_map_eq (Expr.mapBinders f) (Expr.mapBinders f)
    (list_mapM_binders_map (List.range g.slots.length) fun s _ => ?_) fun slotBs => ?_
  · dsimp only
    rw [getD_slots_map]
    cases hsl : g.slots.getD s default with
    | motive k =>
      dsimp only [ClassSlot.mapKeys, bm_map]
      refine opt_bind_map_eq (Expr.mapKeys f)
        (fun ((t, m) : Expr md × BinderMeta) => (t.mapKeys f, m)) ?_ ?_
      · rw [motiveTy_map]
        congr 2
        congr 1
        refine List.filter_congr fun s' _ => ?_
        rw [getD_slots_map]
        cases g.slots.getD s' default <;> rfl
      · intro _
        rfl
    | minor c C ihs =>
      dsimp only [ClassSlot.mapKeys, ClassGen.mapKeys_ctors, bm_map]
      rw [getD_ctors_map]
      have hC : C.Good P := slots_getD_minor_good hg.2.2.2.1 hsl
      have hxs : ∀ x ∈ g.ctors.getD c [], x.Good P :=
        getD_good (Q := fun (xs : List (ClassCtor md)) => ∀ x ∈ xs, x.Good P)
          hg.2.2.2.2.1 (d := []) (fun _ h => nomatch h) c
      refine opt_bind_map_eq (ClassCtor.mapKeys f)
        (fun ((t, m) : Expr md × BinderMeta) => (t.mapKeys f, m))
        (find?_ctor_map hf hxs hC) fun x => ?_
      refine opt_bind_map_eq (Expr.mapKeys f)
        (fun ((t, m) : Expr md × BinderMeta) => (t.mapKeys f, m))
        (minorTy_map _ _ _ _) ?_
      intro _
      rfl
  · simp only [opt_pure, Option.map_some]
    rw [map_binder_mapKeys, ← mapBinders_append]

theorem prefixBinders_good (hpre : P.Pre) {g : ClassGen md} (hg : g.Good P)
    {bs : List (Expr md × BinderMeta)} (h : g.prefixBinders = some bs) :
    Expr.BindersGood P bs := by
  unfold ClassGen.prefixBinders at h
  obtain ⟨slotBs, hsb, h⟩ := opt_bind_eq_some h
  cases h
  refine bindersGood_append.mpr ⟨map_binder_good g hg.1, ?_⟩
  refine list_mapM_option_good (Q := fun b : Expr md × BinderMeta => b.1.Good P)
    (fun s _ b hb => ?_) hsb
  dsimp only at hb
  cases hsl : g.slots.getD s default with
  | motive _ =>
    rw [hsl] at hb
    obtain ⟨mty, hm, hb⟩ := opt_bind_eq_some hb
    cases hb
    exact motiveTy_good hpre hg hm
  | minor c C _ =>
    rw [hsl] at hb
    obtain ⟨x, hxf, hb⟩ := opt_bind_eq_some hb
    have hx : x.Good P :=
      getD_good (Q := fun (xs : List (ClassCtor md)) => ∀ x ∈ xs, x.Good P) hg.2.2.2.2.1 (d := [])
        (fun _ h => nomatch h) c x (List.mem_of_find?_eq_some hxf)
    obtain ⟨mty, hm, hb⟩ := opt_bind_eq_some hb
    cases hb
    exact minorTy_good hg hx hm

/-! ## (5) `classGenRule` -/

theorem zip_map_right {α β γ : Type} (h : β → γ) :
    ∀ (as : List α) (bs : List β),
      as.zip (bs.map h) = (as.zip bs).map fun p => (p.1, h p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [zip_map_right h as bs]

theorem find?_slot_map (hf : InjOn f P) (c : Nat) {C : Key md} (hC : C.Good P) :
    ∀ {l : List (Nat × ClassSlot md)}, (∀ p ∈ l, p.2.Good P) →
      (l.map fun p => (p.1, p.2.mapKeys f)).find? (fun p =>
          match p.2 with | .minor c' C' _ => c' == c && C' == C.map f | _ => false) =
        (l.find? fun p =>
          match p.2 with | .minor c' C' _ => c' == c && C' == C | _ => false).map
          fun p => (p.1, p.2.mapKeys f)
  | [], _ => rfl
  | (s, sl) :: rest, hl => by
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    cases sl with
    | motive k =>
      simp only [List.map_cons, List.find?_cons, ClassSlot.mapKeys]
      exact find?_slot_map hf c hC hl.2
    | minor c' C' ihs =>
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      dsimp only [ClassSlot.mapKeys]
      rw [Key.map_beq hf hl.1 hC]
      cases (c' == c && C' == C) with
      | false => exact find?_slot_map hf c hC hl.2
      | true => rfl

theorem pvars_map (g : ClassGen md) (rP : Nat) :
    ((List.range rP).map fun i =>
        if i < (g.mapKeys f).nP then (g.mapKeys f).params.getD i default
        else (g.mapKeys f).slotVar (i - (g.mapKeys f).nP)) =
      ((List.range rP).map fun i =>
        if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)).map
        (Expr.mapKeys f) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i < g.nP
  · simp only [Function.comp_def, ClassGen.mapKeys_nP, ClassGen.mapKeys_params, h, ↓reduceIte,
      getD_exprs_map]
  · simp only [Function.comp_def, ClassGen.mapKeys_nP, ClassGen.mapKeys_params, h, ↓reduceIte,
      slotVar_map]

theorem pvars_good {g : ClassGen md} (hg : Expr.GoodList P g.params) (rP : Nat) :
    Expr.GoodList P ((List.range rP).map fun i =>
      if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  split
  · exact getD_good hg default_expr_good i
  · exact slotVar_good g _

theorem classGenRule_map (hf : InjOn f P) {g : ClassGen md} (hg : g.Good P)
    {recOf : Nat → Option (Key md)} {recOf' : Nat → Option (Key md')}
    (hrec : ∀ t, recOf' t = (recOf t).map (Key.map f))
    (rlvls : List Level) (c : Nat) {x : ClassCtor md} (hx : x.Good P) :
    classGenRule (g.mapKeys f) recOf' rlvls c (x.mapKeys f) =
      (classGenRule g recOf rlvls c x).map (Expr.mapKeys f) := by
  unfold classGenRule
  dsimp only [ClassGen.mapKeys_pre, ClassGen.mapKeys_slots, ClassCtor.mapKeys_cv,
    ConstantVal.mapKeys_name, ClassCtor.mapKeys_nF, ClassCtor.mapKeys_tyD,
    ClassCtor.mapKeys_tyN, ClassCtor.mapKeys_kinds]
  rw [mapBinders_length, List.length_map]
  have hfind : ((List.range g.slots.length).zip (g.slots.map (ClassSlot.mapKeys f))).find?
        (fun p => match p.2 with | .minor c' C _ => c' == c && C == x.cv.name.map f | _ => false) =
      (((List.range g.slots.length).zip g.slots).find?
        (fun p => match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false)).map
        (fun p => (p.1, p.2.mapKeys f)) := by
    rw [zip_map_right (ClassSlot.mapKeys f)]
    exact find?_slot_map hf c hx.1.1 (fun p hp => hg.2.2.2.1 p.2 (List.of_mem_zip hp).2)
  refine opt_bind_map_eq (fun (p : Nat × ClassSlot md) => (p.1, p.2.mapKeys f))
    (Expr.mapKeys f) hfind fun p => ?_
  obtain ⟨s, _⟩ := p
  dsimp only
  refine opt_bind_map_eq (Expr.mapDoms f) (Expr.mapKeys f) (openPisAtFvars_mapKeys _ _ _) fun q => ?_
  obtain ⟨fvs, _⟩ := q
  dsimp only [Expr.mapDoms]
  refine opt_bind_map_eq (List.map (Expr.mapKeys f)) (Expr.mapKeys f)
    (targetPiDomsWith_map _ _) fun ws => ?_
  refine opt_bind_map_eq (List.map (Expr.mapKeys f)) (Expr.mapKeys f)
    (list_filterMapM_option_map (Expr.mapKeys f) (List.range x.nF) fun i _ => ?_) fun ihs => ?_
  · cases x.kinds.getD i .ordinary with
    | ordinary => rfl
    | recursive t tele =>
      dsimp only
      rw [getD_exprs_map]
      refine opt_bind_map_eq (fun (u : List (Expr md) × List (Expr md)) =>
          (u.1.map (Expr.mapKeys f), u.2.map (Expr.mapKeys f)))
        (Option.map (Expr.mapKeys f)) (ihParts_map _ _ _ _ _) fun u => ?_
      obtain ⟨xs, idx⟩ := u
      dsimp only
      refine opt_bind_map_eq (Key.map f) (Option.map (Expr.mapKeys f)) (hrec t) fun r => ?_
      simp only [opt_pure, Option.map_some]
      rw [← closeLams_mapKeys]
      simp only [map_binder_mapKeys, getD_exprs_map, pvars_map, Expr.mapKeys_mkAppN,
        List.map_append, List.map_cons, List.map_nil, Expr.mapKeys]
  · simp only [opt_pure, Option.map_some, slotVar_map]
    rw [← closeLams_mapKeys]
    simp only [mapBinders_append, map_binder_mapKeys, Expr.mapKeys_mkAppN, List.map_append]

theorem classGenRule_good {g : ClassGen md} (hg : g.Good P)
    {recOf : Nat → Option (Key md)} (hrecG : ∀ t r, recOf t = some r → r.Good P)
    {rlvls : List Level} {c : Nat} {x : ClassCtor md} (hx : x.Good P) {r : Expr md}
    (h : classGenRule g recOf rlvls c x = some r) : r.Good P := by
  unfold classGenRule at h
  dsimp only at h
  obtain ⟨⟨s, _⟩, _, h⟩ := opt_bind_eq_some h
  obtain ⟨⟨fvs, _⟩, ho, h⟩ := opt_bind_eq_some h
  obtain ⟨hfvs, _⟩ := Expr.openPisAtFvars_good hx.2.1 ho
  obtain ⟨ws, hws_eq, h⟩ := opt_bind_eq_some h
  have hws : Expr.GoodList P ws := targetPiDomsWith_good hfvs hx.2.2 hws_eq
  obtain ⟨ihs, hihs_eq, h⟩ := opt_bind_eq_some h
  cases h
  have hpv := pvars_good hg.1 g.pre.length
  have hihs : Expr.GoodList P ihs :=
    list_filterMapM_option_good (Q := Expr.Good P)
      (fun i _ b hb => by
        cases hki : x.kinds.getD i .ordinary with
        | ordinary => rw [hki] at hb; exact nomatch hb
        | recursive t tele =>
          rw [hki] at hb
          dsimp only at hb
          obtain ⟨⟨xs, idx⟩, hpart, hb⟩ := opt_bind_eq_some hb
          obtain ⟨hxs, hidx⟩ := ihParts_good (getD_good hws default_expr_good i) hpart
          obtain ⟨rn, hrn, hb⟩ := opt_bind_eq_some hb
          cases hb
          refine closeLams_good _ (map_binder_good g hxs) ?_
          refine Expr.Good.mkAppN (hrecG t rn hrn) ?_
          refine Expr.goodList_append.mpr
            ⟨Expr.goodList_append.mpr ⟨hpv, hidx⟩,
              Expr.goodList_cons.mpr ⟨?_, Expr.goodList_nil⟩⟩
          exact Expr.Good.mkAppN (getD_good hfvs default_expr_good i) hxs)
      hihs_eq
  refine closeLams_good 0 (bindersGood_append.mpr ⟨hg.2.2.2.2.2, map_binder_good g hfvs⟩) ?_
  exact Expr.Good.mkAppN (slotVar_good g s) (Expr.goodList_append.mpr ⟨hfvs, hihs⟩)

end RenRecGen

end Ix.Kernel
