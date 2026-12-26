module

public import IxCK.Kernel.Verify.Frontend.InModelNestedRename
public import IxCK.Kernel.Verify.Frontend.InModelNestedAux

@[expose] public section

/-!
# The nested rung under a renaming injective on a scope (parametricity, step 3)
-/

namespace Ix.Kernel.Frontend.InModel

open Ix.Kernel

/-- Close a goal relating two failures (a `throw`, or a `throw` followed by the rest). -/
macro "exrel_throw" : tactic =>
  `(tactic| first | exact ExRel.throw' | exact ExRel.throw_bind)

variable {md md' : Mode} {P : KeyScope md} {f : md.Id → md'.Id}

@[simp] theorem IndTypeRec.mapKeys_isReflexive (t : IndTypeRec md) :
    (t.mapKeys f).isReflexive = t.isReflexive := rfl

@[simp] theorem IndTypeRec.mapKeys_isRec (t : IndTypeRec md) : (t.mapKeys f).isRec = t.isRec := rfl

@[simp] theorem IndTypeRec.mapKeys_default : IndTypeRec.mapKeys f (default : IndTypeRec md) = default := rfl
@[simp] theorem IndRecRec.mapKeys_default : IndRecRec.mapKeys f (default : IndRecRec md) = default := rfl
@[simp] theorem Mem.mapKeys_default : Mem.mapKeys f (default : Mem md) = default := rfl
@[simp] theorem ACtor.mapKeys_default : ACtor.mapKeys f (default : ACtor md) = default := rfl

/-- `getD` through a map that keeps the default. -/
theorem getD_map_default {α β : Type} [Inhabited α] [Inhabited β] {g : α → β} (hg : g default = default)
    (l : List α) (i : Nat) : (l.map g).getD i default = g (l.getD i default) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hg]

theorem ListRel.mergeSort_map {α β : Type} {L : List α} {g : α → β} {G : α → Prop}
    {r : α → α → Bool} {s : β → β → Bool} (hl : ∀ a ∈ L, ∀ b ∈ L, r a b = s (g a) (g b))
    (hG : ∀ a ∈ L, G a) : ListRel (fun x x' => x' = g x ∧ G x) (L.mergeSort r) ((L.map g).mergeSort s) := by
  rw [← List.map_mergeSort hl]
  exact ListRel.of_map fun a ha => hG a ((List.mergeSort_perm L r).mem_iff.mp ha)

/-- **A `while` loop on both sides**, each step related and decreasing a measure of the
original state (`Lean.Loop.forIn` unfolds once per step, `Loop.forIn_eq_of_monadTail`). -/
theorem ExRel.loopForIn {ε ε' α β : Type} {R : α → β → Prop} (μ : α → Nat) {l l' : Lean.Loop}
    {f : Unit → α → Except ε (ForInStep α)} {f' : Unit → β → Except ε' (ForInStep β)}
    (hf : ∀ a b, R a b → ExRel (fun s s' => match s, s' with
        | .yield x, .yield y => R x y ∧ μ x < μ a
        | .done x, .done y => R x y
        | _, _ => False) (f () a) (f' () b)) :
    ∀ (n : Nat) (i : α) (i' : β), μ i < n → R i i' →
      ExRel R (Lean.Loop.forIn l i f) (Lean.Loop.forIn l' i' f')
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, i', h, hi => by
    rw [Lean.Loop.forIn_eq_of_monadTail, Lean.Loop.forIn_eq_of_monadTail]
    refine ExRel.bind (hf i i' hi) fun s s' hs => ?_
    cases s with
    | done x =>
      cases s' with
      | done y => exact ExRel.pure' hs
      | yield y => exact hs.elim
    | yield x =>
      cases s' with
      | done y => exact hs.elim
      | yield y => exact ExRel.loopForIn μ hf n x y (by have := hs.2; omega) hs.1

theorem length_filter_lt_of_mem {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l → p x = false →
    (l.filter p).length < l.length
  | a :: as, x, hx, hpx => by
    rw [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hpx]
      have := List.length_filter_le p as
      simp only [Bool.false_eq_true, if_false, List.length_cons]; omega
    · have := length_filter_lt_of_mem hx hpx
      cases p a <;> simp only [Bool.false_eq_true, if_false, if_true, List.length_cons] <;> omega

theorem keyList_map_beq (hf : InjOn f P) {l1 l2 : List (Key md)} (h1 : ∀ k ∈ l1, k.Good P)
    (h2 : ∀ k ∈ l2, k.Good P) : (l1.map (Key.map f) == l2.map (Key.map f)) = (l1 == l2) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons a as ih =>
    cases l2 with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Key.map_inj hf (h1 a List.mem_cons_self) (h2 b List.mem_cons_self) h.1,
        ih (fun k hk => h1 k (List.mem_cons_of_mem _ hk)) (fun k hk => h2 k (List.mem_cons_of_mem _ hk)) h.2]

/-! ## Renamed good terms

The generated terms are built from the family, the members and the
constructors by the same code on both sides; `RG e e'` (`e'` is the
renaming of a good `e`) descends through that code one builder at a time
(`rg`). -/

/-- `e'` is the renaming of a good `e`. -/
def RG (P : KeyScope md) (f : md.Id → md'.Id) (e : Expr md) (e' : Expr md') : Prop :=
  e' = e.mapKeys f ∧ e.Good P

/-- `l'` is the renaming of a list of good terms. -/
def RGL (P : KeyScope md) (f : md.Id → md'.Id) (l : List (Expr md)) (l' : List (Expr md')) : Prop :=
  l' = l.map (Expr.mapKeys f) ∧ Expr.GoodList P l

/-- An optional term and its renaming. -/
def ORG (P : KeyScope md) (f : md.Id → md'.Id) (o : Option (Expr md)) (o' : Option (Expr md')) : Prop :=
  o' = o.map (Expr.mapKeys f) ∧ ∀ e, o = some e → e.Good P


theorem mkEq_good (hP : P.Pre) {ℓ : Level} {α a b : Expr md} (hα : α.Good P) (ha : a.Good P)
    (hb : b.Good P) : (mkEq ℓ α a b).Good P :=
  Expr.good_mkAppN_iff.2 ⟨hP _ (by decide), fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩

theorem mkRefl_good (hP : P.Pre) {ℓ : Level} {α a : Expr md} (hα : α.Good P) (ha : a.Good P) :
    (mkRefl ℓ α a).Good P :=
  Expr.good_mkAppN_iff.2 ⟨hP _ (by decide), fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩

theorem mkEqRec_good (hP : P.Pre) {ℓm ℓα : Level} {α a mo rf b h : Expr md} (hα : α.Good P)
    (ha : a.Good P) (hmo : mo.Good P) (hrf : rf.Good P) (hb : b.Good P) (hh : h.Good P) :
    (mkEqRec ℓm ℓα α a mo rf b h).Good P :=
  Expr.good_mkAppN_iff.2 ⟨hP _ (by decide), fun x hx => by
    simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩

@[simp] theorem Mem.mapKeys_pins_length (mem : Mem md) : (mem.mapKeys f).pins.length = mem.pins.length :=
  List.length_map ..

namespace RG

theorem eq_of {e : Expr md} {e' : Expr md'} (h : RG P f e e') : e' = e.mapKeys f := h.1
theorem of_good {e : Expr md} (h : e.Good P) : RG P f e (e.mapKeys f) := ⟨rfl, h⟩
theorem bvar (n : Nat) : RG P f (.bvar n : Expr md) (.bvar n) := ⟨rfl, trivial⟩
theorem sort (u : Level) : RG P f (.sort u : Expr md) (.sort u) := ⟨rfl, trivial⟩
theorem const {k : Key md} {k' : Key md'} (hk : k' = k.map f) (hg : k.Good P) {ls ls' : List Level}
    (hls : ls' = ls) : RG P f (.const k ls) (.const k' ls') := by
  subst hk hls; exact ⟨rfl, hg⟩
theorem cP {k : Key md} {k' : Key md'} (hk : k' = k.map f) (hg : k.Good P) (lps : List LevelParam) :
    RG P f (constP k lps) (constP k' lps) := const hk hg rfl
theorem app {a b : Expr md} {a' b' : Expr md'} (ha : RG P f a a') (hb : RG P f b b') :
    RG P f (.app a b) (.app a' b') := by
  obtain ⟨rfl, ha⟩ := ha; obtain ⟨rfl, hb⟩ := hb; exact ⟨rfl, ha, hb⟩
theorem lam {a b : Expr md} {a' b' : Expr md'} (ha : RG P f a a') (hb : RG P f b b') (m : BinderMeta) :
    RG P f (.lam a b m) (.lam a' b' m) := by
  obtain ⟨rfl, ha⟩ := ha; obtain ⟨rfl, hb⟩ := hb; exact ⟨rfl, ha, hb⟩
theorem pi {a b : Expr md} {a' b' : Expr md'} (ha : RG P f a a') (hb : RG P f b b') (m : BinderMeta) :
    RG P f (.forallE a b m) (.forallE a' b' m) := by
  obtain ⟨rfl, ha⟩ := ha; obtain ⟨rfl, hb⟩ := hb; exact ⟨rfl, ha, hb⟩
theorem lift {e : Expr md} {e' : Expr md'} (h : RG P f e e') (n c : Nat) :
    RG P f (e.liftLooseBVars n c) (e'.liftLooseBVars n c) := by
  obtain ⟨rfl, h⟩ := h; exact ⟨(Expr.mapKeys_liftLooseBVars n c e).symm, Expr.Good.liftLooseBVars h n c⟩
theorem appN {g : Expr md} {g' : Expr md'} {as : List (Expr md)} {as' : List (Expr md')}
    (hg : RG P f g g') (has : RGL P f as as') : RG P f (Expr.mkAppN g as) (Expr.mkAppN g' as') := by
  obtain ⟨rfl, hg⟩ := hg; obtain ⟨rfl, has⟩ := has
  exact ⟨(Expr.mapKeys_mkAppN g as).symm, Expr.good_mkAppN_iff.2 ⟨hg, has⟩⟩
theorem pis {bs : List (Expr md)} {bs' : List (Expr md')} {b : Expr md} {b' : Expr md'}
    (hbs : RGL P f bs bs') (hb : RG P f b b') : RG P f (mkPis bs b) (mkPis bs' b') := by
  obtain ⟨rfl, hbs⟩ := hbs; obtain ⟨rfl, hb⟩ := hb
  exact ⟨(mkPis_mapKeys bs b).symm, Expr.good_mkPis hbs hb⟩
theorem lams {bs : List (Expr md)} {bs' : List (Expr md')} {b : Expr md} {b' : Expr md'}
    (hbs : RGL P f bs bs') (hb : RG P f b b') : RG P f (mkLams bs b) (mkLams bs' b') := by
  obtain ⟨rfl, hbs⟩ := hbs; obtain ⟨rfl, hb⟩ := hb
  exact ⟨(mkLams_mapKeys bs b).symm, Expr.good_mkLams hbs hb⟩
theorem eq (hP : P.Pre) {ℓ : Level} {α a b : Expr md} {α' a' b' : Expr md'} (hα : RG P f α α')
    (ha : RG P f a a') (hb : RG P f b b') : RG P f (mkEq ℓ α a b) (mkEq ℓ α' a' b') := by
  obtain ⟨rfl, hα⟩ := hα; obtain ⟨rfl, ha⟩ := ha; obtain ⟨rfl, hb⟩ := hb
  exact ⟨(mkEq_mapKeys ℓ α a b).symm, mkEq_good hP hα ha hb⟩
theorem refl (hP : P.Pre) {ℓ : Level} {α a : Expr md} {α' a' : Expr md'} (hα : RG P f α α')
    (ha : RG P f a a') : RG P f (mkRefl ℓ α a) (mkRefl ℓ α' a') := by
  obtain ⟨rfl, hα⟩ := hα; obtain ⟨rfl, ha⟩ := ha
  exact ⟨(mkRefl_mapKeys ℓ α a).symm, mkRefl_good hP hα ha⟩
theorem eqRec (hP : P.Pre) {ℓm ℓα : Level} {α a mo rf b h : Expr md} {α' a' mo' rf' b' h' : Expr md'}
    (hα : RG P f α α') (ha : RG P f a a') (hmo : RG P f mo mo') (hrf : RG P f rf rf') (hb : RG P f b b')
    (hh : RG P f h h') : RG P f (mkEqRec ℓm ℓα α a mo rf b h) (mkEqRec ℓm ℓα α' a' mo' rf' b' h') := by
  obtain ⟨rfl, hα⟩ := hα; obtain ⟨rfl, ha⟩ := ha; obtain ⟨rfl, hmo⟩ := hmo
  obtain ⟨rfl, hrf⟩ := hrf; obtain ⟨rfl, hb⟩ := hb; obtain ⟨rfl, hh⟩ := hh
  exact ⟨(mkEqRec_mapKeys ℓm ℓα α a mo rf b h).symm, mkEqRec_good hP hα ha hmo hrf hb hh⟩
theorem spec (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P) (o : Nat) {e : Expr md}
    {e' : Expr md'} (h : RG P f e e') : RG P f (specAll fam o e) (specAll (fam.mapKeys f) o e') := by
  obtain ⟨rfl, h⟩ := h; exact ⟨specAll_mapKeys hf hfam o h, specAll_good hfam o h⟩
theorem aux {fam : Family md} (hfam : fam.Good P) (tag o : Nat) {idx : List (Expr md)}
    {idx' : List (Expr md')} (h : RGL P f idx idx') :
    RG P f (auxAt fam tag o idx) (auxAt (fam.mapKeys f) tag o idx') := by
  obtain ⟨rfl, h⟩ := h; exact ⟨auxAt_mapKeys fam tag o idx, auxAt_good hfam h⟩
theorem carr (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P) {mem : Mem md} (hmem : mem.Good P)
    (o : Nat) {idx : List (Expr md)} {idx' : List (Expr md')} (h : RGL P f idx idx') (model : Bool) :
    RG P f (carrierAt fam mem o idx model) (carrierAt (fam.mapKeys f) (mem.mapKeys f) o idx' model) := by
  obtain ⟨rfl, h⟩ := h; exact ⟨carrierAt_mapKeys hf hfam hmem o idx model, carrierAt_good hmem h model⟩
theorem carrD (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P) {mems : List (Mem md)}
    (hmD : ∀ t, (mems.getD t default).Good P) (t o : Nat) {idx : List (Expr md)} {idx' : List (Expr md')}
    (h : RGL P f idx idx') (model : Bool) :
    RG P f (carrierAt fam (mems.getD t default) o idx model)
      (carrierAt (fam.mapKeys f) ((mems.getD t default).mapKeys f) o idx' model) :=
  carr hf hfam (hmD t) o h model
theorem rn_map_bif (hf : InjOn f P) {bn : List (Key md)} (hbn : ∀ k ∈ bn, k.Good P) {e : Expr md}
    (he : e.Good P) :
    (e.mapKeys f).renameConsts (fun x => bif (bn.map (Key.map f)).contains x then modelName x else x) =
      (e.renameConsts fun x => bif bn.contains x then modelName x else x).mapKeys f := by
  simpa only [Bool.cond_eq_ite] using rn_map hf hbn he
theorem rn (hf : InjOn f P) {bn : List (Key md)} (hbn : ∀ k ∈ bn, k.Good P) {e : Expr md}
    {e' : Expr md'} (h : RG P f e e') :
    RG P f (e.renameConsts fun x => bif bn.contains x then modelName x else x)
      (e'.renameConsts fun x => bif (bn.map (Key.map f)).contains x then modelName x else x) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rn_map_bif hf hbn h, rn_good h⟩
theorem cond {c : Bool} {a b : Expr md} {a' b' : Expr md'} (ha : c = true → RG P f a a')
    (hb : c = false → RG P f b b') : RG P f (bif c then a else b) (bif c then a' else b') := by
  cases c
  · exact hb rfl
  · exact ha rfl
theorem ite {c : Prop} [Decidable c] {a b : Expr md} {a' b' : Expr md'} (ha : c → RG P f a a')
    (hb : ¬ c → RG P f b b') : RG P f (if c then a else b) (if c then a' else b') := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact ha h
  · rw [if_neg h, if_neg h]; exact hb h
theorem idxB {mem : Mem md} (hmem : mem.Good P) (j : Nat) :
    RG P f (mem.idxBs.getD j default) ((mem.mapKeys f).idxBs.getD j default) :=
  ⟨getD_mapKeys_default _ _, Expr.GoodList.getD_default hmem.2.2 j⟩
theorem idxBD {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P) (t j : Nat) :
    RG P f ((mems.getD t default).idxBs.getD j default) (((mems.getD t default).mapKeys f).idxBs.getD j default) :=
  idxB (hmD t) j
theorem dom {c : ACtor md} (hc : c.Good P) (i : Nat) :
    RG P f (c.doms.getD i default) ((c.mapKeys f).doms.getD i default) :=
  ⟨getD_mapKeys_default _ _, Expr.GoodList.getD_default hc.2.1 i⟩

theorem idxBm {mems : List (Mem md)} {mem : Mem md} (hx : mem ∈ mems) (hmG : ∀ m ∈ mems, m.Good P)
    (j : Nat) : RG P f (mem.idxBs.getD j default) ((mem.mapKeys f).idxBs.getD j default) :=
  idxB (hmG mem hx) j
theorem domm {cs : List (ACtor md)} {c : ACtor md} (hx : c ∈ cs) (hcG : ∀ c ∈ cs, c.Good P) (i : Nat) :
    RG P f (c.doms.getD i default) ((c.mapKeys f).doms.getD i default) :=
  dom (hcG c hx) i
/-- A field's domain past its telescope (`teleBody`), renamed. -/
theorem tbody {c : ACtor md} (hc : c.Good P) (i : Nat) :
    RG P f (teleBody c i) (teleBody (c.mapKeys f) i) := by
  have hs := stripAllPis_good (Expr.GoodList.getD_default hc.2.1 i)
  refine ⟨?_, hs.2⟩
  simp only [teleBody, ACtor.mapKeys_doms, getD_mapKeys_default, stripAllPis_mapKeys, Expr.mapTele]
theorem tbodym {cs : List (ACtor md)} {c : ACtor md} (hx : c ∈ cs) (hcG : ∀ c ∈ cs, c.Good P) (i : Nat) :
    RG P f (teleBody c i) (teleBody (c.mapKeys f) i) :=
  tbody (hcG c hx) i
end RG

namespace RGL

theorem nil : RGL P f ([] : List (Expr md)) [] := ⟨rfl, fun _ h => nomatch h⟩
theorem cons {e : Expr md} {e' : Expr md'} {l : List (Expr md)} {l' : List (Expr md')}
    (h : RG P f e e') (hl : RGL P f l l') : RGL P f (e :: l) (e' :: l') := by
  obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, hl⟩ := hl
  exact ⟨rfl, Expr.goodList_cons.2 ⟨h, hl⟩⟩
theorem append {l1 l2 : List (Expr md)} {l1' l2' : List (Expr md')} (h1 : RGL P f l1 l1')
    (h2 : RGL P f l2 l2') : RGL P f (l1 ++ l2) (l1' ++ l2') := by
  obtain ⟨rfl, h1⟩ := h1; obtain ⟨rfl, h2⟩ := h2
  exact ⟨(List.map_append ..).symm, Expr.goodList_append.2 ⟨h1, h2⟩⟩
theorem vars (o n : Nat) : RGL P f (varsAt o n : List (Expr md)) (varsAt o n) :=
  ⟨(varsAt_mapKeys o n).symm, Expr.goodList_varsAt' o n⟩
theorem of_good {l : List (Expr md)} (h : Expr.GoodList P l) : RGL P f l (l.map (Expr.mapKeys f)) :=
  ⟨rfl, h⟩
theorem map {α : Type} {l l' : List α} {g : α → Expr md} {g' : α → Expr md'} (hl : l' = l)
    (h : ∀ x ∈ l, RG P f (g x) (g' x)) : RGL P f (l.map g) (l'.map g') := by
  subst hl
  refine ⟨?_, fun e he => ?_⟩
  · rw [List.map_map]; exact List.map_congr_left fun x hx => (h x hx).1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact (h x hx).2
/-- A map over a renamed list, each element good. -/
theorem mapG {α β : Type} {G : α → Prop} {l : List α} {k : α → β} {g : α → Expr md}
    {g' : β → Expr md'} (hG : ∀ x ∈ l, G x) (h : ∀ x, G x → RG P f (g x) (g' (k x))) :
    RGL P f (l.map g) ((l.map k).map g') := by
  rw [List.map_map]; exact map rfl fun x hx => h x (hG x hx)
/-- A map over a list of terms and its renaming. -/
theorem mapR {l : List (Expr md)} {l' : List (Expr md')} {g : Expr md → Expr md} {g' : Expr md' → Expr md'}
    (hl : RGL P f l l') (h : ∀ x x', RG P f x x' → RG P f (g x) (g' x')) :
    RGL P f (l.map g) (l'.map g') := by
  obtain ⟨rfl, hl⟩ := hl
  rw [List.map_map]; exact map rfl fun x hx => h x _ ⟨rfl, hl x hx⟩
theorem filterMap {α : Type} {l l' : List α} {g : α → Option (Expr md)} {g' : α → Option (Expr md')}
    (hl : l' = l) (h : ∀ x ∈ l, ORG P f (g x) (g' x)) : RGL P f (l.filterMap g) (l'.filterMap g') := by
  rw [hl]; clear hl
  induction l with
  | nil => exact nil
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    rw [List.filterMap_cons, List.filterMap_cons, h1]
    cases hgx : g x with
    | none => exact ih'
    | some e => exact cons ⟨rfl, h2 e hgx⟩ ih'
theorem take {l : List (Expr md)} {l' : List (Expr md')} (h : RGL P f l l') (n : Nat) :
    RGL P f (l.take n) (l'.take n) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨by simp only [List.map_take], fun e he => h e (List.mem_of_mem_take he)⟩
theorem args {e : Expr md} {e' : Expr md'} (h : RG P f e e') : RGL P f e.getAppArgs e'.getAppArgs := by
  obtain ⟨rfl, h⟩ := h; exact ⟨Expr.getAppArgs_mapKeys e, Expr.Good.getAppArgs h⟩
theorem lifts {l : List (Expr md)} {l' : List (Expr md')} (h : RGL P f l l') (n c : Nat) :
    RGL P f (l.map (·.liftLooseBVars n c)) (l'.map (·.liftLooseBVars n c)) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp [List.map_map, Function.comp_def, Expr.mapKeys_liftLooseBVars], fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact Expr.Good.liftLooseBVars (h x hx) n c
theorem liftAll {l : List (Expr md)} {l' : List (Expr md')} (h : RGL P f l l') (n : Nat) :
    RGL P f (liftAll n l) (liftAll n l') := lifts h n 0
theorem set {l : List (Expr md)} {l' : List (Expr md')} (h : RGL P f l l') (i : Nat) {e : Expr md}
    {e' : Expr md'} (he : RG P f e e') : RGL P f (l.set i e) (l'.set i e') := by
  obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, he⟩ := he
  refine ⟨by simp only [List.map_set], fun x hx => ?_⟩
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact he
theorem idx {c : ACtor md} (hc : c.Good P) : RGL P f c.idx (c.mapKeys f).idx := ⟨rfl, hc.2.2⟩
theorem pins {mem : Mem md} (hmem : mem.Good P) : RGL P f mem.pins (mem.mapKeys f).pins := ⟨rfl, hmem.2.1⟩
theorem idxBs {mem : Mem md} (hmem : mem.Good P) : RGL P f mem.idxBs (mem.mapKeys f).idxBs :=
  ⟨rfl, hmem.2.2⟩
theorem doms {c : ACtor md} (hc : c.Good P) : RGL P f c.doms (c.mapKeys f).doms := ⟨rfl, hc.2.1⟩
theorem pinsD {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P) (t : Nat) :
    RGL P f (mems.getD t default).pins ((mems.getD t default).mapKeys f).pins := pins (hmD t)
/-- A carrier occurrence's index arguments (`matchCarrier`). -/
theorem mc (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P) (i : Nat) {d : Expr md}
    {d' : Expr md'} (h : RG P f d d') :
    RGL P f (((matchCarrier fam i d).map (·.2)).getD [])
      (((matchCarrier (fam.mapKeys f) i d').map (·.2)).getD []) := by
  obtain ⟨rfl, h⟩ := h
  rw [matchCarrier_mapKeys hf hfam i h]
  cases hm : matchCarrier fam i d with
  | none => exact nil
  | some p =>
    obtain ⟨t, idx⟩ := p
    exact ⟨rfl, fun y hy => Expr.Good.getAppArgs h y (matchCarrier_args hm y hy)⟩
/-- A field's index arguments off its domain (`fieldIdx`). -/
theorem fieldIdx (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P) (i o' c : Nat) {d : Expr md}
    {d' : Expr md'} (h : RG P f d d') :
    RGL P f ((((matchCarrier fam i d).map (·.2)).getD []).map (·.liftLooseBVars o' c))
      ((((matchCarrier (fam.mapKeys f) i d').map (·.2)).getD []).map (·.liftLooseBVars o' c)) :=
  lifts (mc hf hfam i h) o' c
/-- A field's index arguments off its domain, the parameters lifted past `o` binders
(`fieldIdxAt`). -/
theorem fieldIdxAt (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P) (i c o o' c' : Nat) {d : Expr md}
    {d' : Expr md'} (h : RG P f d d') :
    RGL P f (((((matchCarrier fam i d).map (·.2)).getD []).map (·.liftLooseBVars o c)).map
        (·.liftLooseBVars o' c'))
      (((((matchCarrier (fam.mapKeys f) i d').map (·.2)).getD []).map (·.liftLooseBVars o c)).map
        (·.liftLooseBVars o' c')) :=
  lifts (lifts (mc hf hfam i h) o c) o' c'
/-- A field's telescope domains (`teleDoms`), renamed. -/
theorem tele {c : ACtor md} (hc : c.Good P) (i : Nat) :
    RGL P f (teleDoms c i) (teleDoms (c.mapKeys f) i) := by
  have hs := stripAllPis_good (Expr.GoodList.getD_default hc.2.1 i)
  refine ⟨?_, Expr.goodList_piBinders hs.1⟩
  simp only [teleDoms, ACtor.mapKeys_doms, getD_mapKeys_default, stripAllPis_mapKeys, Expr.mapTele,
    piBinders_mapBinders']
theorem telem {cs : List (ACtor md)} {c : ACtor md} (hx : c ∈ cs) (hcG : ∀ c ∈ cs, c.Good P) (i : Nat) :
    RGL P f (teleDoms c i) (teleDoms (c.mapKeys f) i) :=
  tele (hcG c hx) i
/-- A telescope at another frame (`liftTele`). -/
theorem liftT {tele : List (Expr md)} {tele' : List (Expr md')} (h : RGL P f tele tele') (i o o' : Nat) :
    RGL P f (liftTele tele i o o') (liftTele tele' i o o') := by
  obtain ⟨rfl, h⟩ := h
  unfold Ix.Kernel.Frontend.InModel.liftTele
  rw [List.length_map]
  exact map rfl fun j _ =>
    RG.lift (RG.lift ⟨getD_mapKeys_default _ _, Expr.GoodList.getD_default h j⟩ _ _) _ _

end RGL

theorem RG.funext (hP : P.Pre) {ℓA ℓB : Level} {A B f0 g h : Expr md} {A' B' f0' g' h' : Expr md'}
    (hA : RG P f A A') (hB : RG P f B B') (hf0 : RG P f f0 f0') (hg : RG P f g g') (hh : RG P f h h') :
    RG P f (mkFunext ℓA ℓB A B f0 g h) (mkFunext ℓA ℓB A' B' f0' g' h') := by
  simp only [mkFunext]
  let ℓF : Level := .imax ℓA ℓB
  let hF := RG.pi hA hB bm
  let hr := RG.lam hF (RG.lam (RG.lift hF 1 0) (RG.pi (RG.lift hA 2 0)
    (RG.eq (ℓ := ℓB) hP (RG.lift hB 2 1) (RG.app (RG.bvar 2) (RG.bvar 0)) (RG.app (RG.bvar 1) (RG.bvar 0))) bm) bm) bm
  let hQ := RG.appN (RG.const (k := quotName) (ls := [ℓF]) rfl (hP _ (by decide)) rfl) (RGL.cons hF (RGL.cons hr RGL.nil))
  let hext := fun (o : Nat) {q : Expr md} {q' : Expr md'} (hq : RG P f q q') =>
    let hFo := RG.lift hF (o + 1) 0
    let hro := RG.lift hr (o + 1) 0
    let hBo := RG.lift hB o 1
    let hev := RG.lam hFo (RG.app (RG.bvar 0) (RG.bvar 1)) bm
    let hresp := RG.lam hFo (RG.lam (RG.lift hFo 1 0) (RG.lam
      (RG.appN (RG.lift hro 2 0) (RGL.cons (RG.bvar 1) (RGL.cons (RG.bvar 0) RGL.nil)))
      (RG.app (RG.bvar 0) (RG.bvar 3)) bm) bm) bm
    RG.lam (RG.lift hA o 0) (RG.appN (RG.const (k := quotLiftName) (ls := [ℓF, ℓB]) rfl (hP _ (by decide)) rfl)
      (RGL.cons hFo (RGL.cons hro (RGL.cons hBo (RGL.cons hev (RGL.cons hresp (RGL.cons (RG.lift hq 1 0) RGL.nil))))))) bm
  let hqF := RG.appN (RG.const (k := quotMkName) (ls := [ℓF]) rfl (hP _ (by decide)) rfl)
    (RGL.cons hF (RGL.cons hr (RGL.cons hf0 RGL.nil)))
  let hqG := RG.appN (RG.const (k := quotMkName) (ls := [ℓF]) rfl (hP _ (by decide)) rfl)
    (RGL.cons hF (RGL.cons hr (RGL.cons hg RGL.nil)))
  let hhq := RG.appN (RG.const (k := quotSoundName) (ls := [ℓF]) rfl (hP _ (by decide)) rfl)
    (RGL.cons hF (RGL.cons hr (RGL.cons hf0 (RGL.cons hg (RGL.cons hh RGL.nil)))))
  exact RG.eqRec hP hQ hqF
    (RG.lam hQ (RG.lam (RG.eq (ℓ := ℓF) hP (RG.lift hQ 1 0) (RG.lift hqF 1 0) (RG.bvar 0))
      (RG.eq (ℓ := ℓF) hP (RG.lift hF 2 0) (hext 2 (RG.lift hqF 2 0)) (hext 2 (RG.bvar 1))) bm) bm)
    (RG.refl (ℓ := ℓF) hP hF (hext 0 hqF)) hqG hhq

theorem RG.funextTele (hP : P.Pre) (u : Level) {tele : List (Expr md)} {tele' : List (Expr md')}
    (ht : RGL P f tele tele') (sorts : List Level) {cod f0 g h : Expr md} {cod' f0' g' h' : Expr md'}
    (hc : RG P f cod cod') (hf0 : RG P f f0 f0') (hg : RG P f g g') (hh : RG P f h h') :
    RG P f (mkFunextTele u tele sorts cod f0 g h) (mkFunextTele u tele' sorts cod' f0' g' h') := by
  obtain ⟨rfl, htG⟩ := ht
  induction tele generalizing sorts f0 f0' g g' with
  | nil => exact hh
  | cons A rest ih =>
    cases sorts with
    | nil => exact hh
    | cons ℓA srest =>
      have hA : RG P f A (A.mapKeys f) := ⟨rfl, htG A List.mem_cons_self⟩
      have hrest : RGL P f rest (rest.map (Expr.mapKeys f)) :=
        ⟨rfl, fun x hx => htG x (List.mem_cons_of_mem _ hx)⟩
      simp only [List.map_cons, mkFunextTele]
      exact RG.funext hP hA (RG.pis hrest hc) hf0 hg
        (RG.lam hA (ih srest (RG.app (RG.lift hf0 1 0) (RG.bvar 0)) (RG.app (RG.lift hg 1 0) (RG.bvar 0)) hrest.2) bm)

theorem RG.congrFunTele (hP : P.Pre) {u ℓF : Level} (nT : Nat) {fTy f0 g h cod : Expr md}
    {fTy' f0' g' h' cod' : Expr md'} (hfTy : RG P f fTy fTy') (hf0 : RG P f f0 f0')
    (hg : RG P f g g') (hh : RG P f h h') (hcod : RG P f cod cod') :
    RG P f (Ix.Kernel.Frontend.InModel.congrFunTele u ℓF nT fTy f0 g h cod)
      (Ix.Kernel.Frontend.InModel.congrFunTele u ℓF nT fTy' f0' g' h' cod') := by
  simp only [Ix.Kernel.Frontend.InModel.congrFunTele]
  refine RG.ite (fun _ => hh) (fun _ => ?_)
  exact RG.eqRec hP hfTy hf0
    (RG.lam hfTy (RG.lam (RG.eq hP (RG.lift hfTy 1 0) (RG.lift hf0 1 0) (RG.bvar 0))
      (RG.eq hP (RG.lift hcod 2 0)
        (RG.appN (RG.lift hf0 2 0) (RGL.vars 2 nT))
        (RG.appN (RG.bvar 1) (RGL.vars 2 nT))) bm) bm)
    (RG.refl hP hcod (RG.appN hf0 (RGL.vars 0 nT))) hg hh

theorem RG.congrPackFun (hP : P.Pre) {ℓF : Level} {fTy auxTy : Expr md} {fTy' auxTy' : Expr md'}
    (hfTy : RG P f fTy fTy') (haux : RG P f auxTy auxTy')
    {pk : Nat → Expr md → Expr md} {pk' : Nat → Expr md' → Expr md'}
    (hpk : ∀ o e e', RG P f e e' → RG P f (pk o e) (pk' o e'))
    {u_k z_k h_k : Expr md} {u_k' z_k' h_k' : Expr md'}
    (hu : RG P f u_k u_k') (hz : RG P f z_k z_k') (hh : RG P f h_k h_k') :
    RG P f (Ix.Kernel.Frontend.InModel.congrPackFun ℓF fTy auxTy pk u_k z_k h_k)
      (Ix.Kernel.Frontend.InModel.congrPackFun ℓF fTy' auxTy' pk' u_k' z_k' h_k') := by
  simp only [Ix.Kernel.Frontend.InModel.congrPackFun]
  exact RG.eqRec hP hfTy hu
    (RG.lam hfTy (RG.lam (RG.eq hP (RG.lift hfTy 1 0) (RG.lift hu 1 0) (RG.bvar 0))
      (RG.eq hP (RG.lift haux 2 0) (hpk 2 _ _ (RG.lift hu 2 0)) (hpk 2 _ _ (RG.bvar 1))) bm) bm)
    (RG.refl hP haux (hpk 0 _ _ hu)) hz hh

theorem RG.rhsPacked (hP : P.Pre) {ℓ u ℓF : Level} (nT : Nat)
    {tele idx : List (Expr md)} {tele' idx' : List (Expr md')}
    (htele : RGL P f tele tele') (hidx : RGL P f idx idx')
    {cod carr uVal zVal rVal hVal mot : Expr md} {cod' carr' uVal' zVal' rVal' hVal' mot' : Expr md'}
    (hcod : RG P f cod cod') (hcarr : RG P f carr carr') (hu : RG P f uVal uVal')
    (hz : RG P f zVal zVal') (hr : RG P f rVal rVal') (hh : RG P f hVal hVal')
    (hmot : RG P f mot mot') :
    RG P f (mkRhsPacked ℓ u ℓF nT tele idx cod carr uVal zVal rVal hVal mot)
      (mkRhsPacked ℓ u ℓF nT tele' idx' cod' carr' uVal' zVal' rVal' hVal' mot') := by
  simp only [mkRhsPacked]
  let huApp := RG.appN (RG.lift hu nT 0) (RGL.vars 0 nT)
  let hzApp := RG.appN (RG.lift hz nT 0) (RGL.vars 0 nT)
  let hrApp := RG.appN (RG.lift hr nT 0) (RGL.vars 0 nT)
  let hhAt := RG.congrFunTele hP (u := u) (ℓF := ℓF) nT (RG.lift hcarr nT 0) (RG.lift hu nT 0)
    (RG.lift hz nT 0) (RG.lift hh nT 0) hcod
  exact RG.lams htele (RG.eqRec hP hcod huApp
    (RG.lam hcod (RG.lam (RG.eq hP (RG.lift hcod 1 0) (RG.lift huApp 1 0) (RG.bvar 0))
      (RG.appN hmot (RGL.append (RGL.liftAll hidx 2) (RGL.cons (RG.bvar 1) RGL.nil))) bm) bm)
    hrApp hzApp hhAt)

namespace ORG
theorem none : ORG P f (none : Option (Expr md)) none := ⟨rfl, fun _ h => nomatch h⟩
theorem some {e : Expr md} {e' : Expr md'} (h : RG P f e e') : ORG P f (some e) (some e') := by
  obtain ⟨rfl, h⟩ := h; exact ⟨rfl, fun _ he => Option.some.inj he ▸ h⟩
end ORG

/-- The same `bif` on both sides, any relation. -/
theorem rel_cond {α β : Type} {R : α → β → Prop} {c : Bool} {a b : α} {a' b' : β}
    (ha : c = true → R a a') (hb : c = false → R b b') : R (bif c then a else b) (bif c then a' else b') := by
  cases c
  · exact hb rfl
  · exact ha rfl

/-- The same `if` on both sides, any relation. -/
theorem rel_ite {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {a b : α} {a' b' : β}
    (ha : c → R a a') (hb : ¬ c → R b b') : R (if c then a else b) (if c then a' else b') := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact ha h
  · rw [if_neg h, if_neg h]; exact hb h

/-- A congruence chain's moved positions and their renaming. -/
def MRel (P : KeyScope md) (f : md.Id → md'.Id) (mv : List (Nat × Expr md × Expr md × Level))
    (mv' : List (Nat × Expr md' × Expr md' × Level)) : Prop :=
  mv' = movedMap f mv ∧ ∀ x ∈ mv, x.2.1.Good P ∧ x.2.2.1.Good P

/-- An optional moved position and its renaming. -/
def OMRel (P : KeyScope md) (f : md.Id → md'.Id) (o : Option (Nat × Expr md × Expr md × Level))
    (o' : Option (Nat × Expr md' × Expr md' × Level)) : Prop :=
  o' = o.map (fun x => (x.1, x.2.1.mapKeys f, x.2.2.1.mapKeys f, x.2.2.2)) ∧
    ∀ x, o = some x → x.2.1.Good P ∧ x.2.2.1.Good P

theorem OMRel.none : OMRel P f none none := ⟨rfl, fun _ h => nomatch h⟩
theorem OMRel.some (i : Nat) {e ty : Expr md} {e' ty' : Expr md'} (he : RG P f e e') (hty : RG P f ty ty')
    (ℓ : Level) : OMRel P f (some (i, e, ty, ℓ)) (some (i, e', ty', ℓ)) := by
  obtain ⟨rfl, he⟩ := he; obtain ⟨rfl, hty⟩ := hty
  exact ⟨rfl, fun x hx => by cases hx; exact ⟨he, hty⟩⟩

theorem MRel.filterMap {α : Type} {l l' : List α} {g : α → Option (Nat × Expr md × Expr md × Level)}
    {g' : α → Option (Nat × Expr md' × Expr md' × Level)} (hl : l' = l)
    (h : ∀ x ∈ l, OMRel P f (g x) (g' x)) : MRel P f (l.filterMap g) (l'.filterMap g') := by
  rw [hl]; clear hl
  induction l with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨ih1, ih2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    rw [List.filterMap_cons, List.filterMap_cons, h1]
    cases hgx : g x with
    | none => exact ⟨ih1, ih2⟩
    | some y =>
      refine ⟨by simp [ih1, movedMap], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h2 _ hgx
      · exact ih2 z hz

/-- **A congruence chain** and its renaming (by its recursion). -/
theorem RG.congrGo (hP : P.Pre) {ℓα : Level} {α : Expr md} {α' : Expr md'} (hα : RG P f α α')
    {F : Nat → List (Expr md) → Expr md} {F' : Nat → List (Expr md') → Expr md'}
    (hF : ∀ o l l', RGL P f l l' → RG P f (F o l) (F' o l'))
    {ls rs : List (Expr md)} (hlsG : Expr.GoodList P ls) (hrsG : Expr.GoodList P rs)
    {moved : List (Nat × Expr md × Expr md × Level)} (hmv : ∀ x ∈ moved, x.2.1.Good P ∧ x.2.2.1.Good P) :
    ∀ n k, moved.length - k = n →
      RG P f (congrChain.go ℓα α F ls rs moved k)
        (congrChain.go ℓα α' F' (ls.map (Expr.mapKeys f)) (rs.map (Expr.mapKeys f)) (movedMap f moved) k) := by
  have hls : RGL P f ls (ls.map (Expr.mapKeys f)) := ⟨rfl, hlsG⟩
  have hgetD : ∀ (l : List (Expr md)), Expr.GoodList P l → ∀ i,
      RG P f (l.getD i default) ((l.map (Expr.mapKeys f)).getD i default) :=
    fun l hl i => ⟨getD_mapKeys_default l i, Expr.GoodList.getD_default hl i⟩
  intro n
  induction n with
  | zero =>
    intro k hk
    have hnone : moved[k]? = none := List.getElem?_eq_none (by omega)
    have hnone' : (movedMap f moved)[k]? = none := by simp [movedMap, hnone]
    unfold congrChain.go
    split
    · split
      · exact RG.refl hP hα (hF 0 _ _ hls)
      · rename_i h; rw [hnone'] at h; exact nomatch h
    · rename_i h; rw [hnone] at h; exact nomatch h
  | succ n ih =>
    intro k hk
    unfold congrChain.go
    split
    · rename_i h
      have h' : (movedMap f moved)[k]? = none := by simp [movedMap, h]
      split
      · exact RG.refl hP hα (hF 0 _ _ hls)
      · rename_i h2; rw [h'] at h2; exact nomatch h2
    · rename_i pos e ty ℓ h
      have hh : (movedMap f moved)[k]? = some (pos, e.mapKeys f, ty.mapKeys f, ℓ) := by
        simp [movedMap, h]
      split
      · rename_i h2; rw [hh] at h2; exact nomatch h2
      · rename_i pos' e' ty' ℓ' h2
        rw [hh] at h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        have hmem := hmv _ (List.mem_of_getElem? h)
        have hk1 : k < moved.length := (List.getElem?_eq_some_iff.mp h).1
        have hty : RG P f ty (ty.mapKeys f) := RG.of_good hmem.2
        have hmid : RGL P f ((List.range ls.length).map fun i =>
              if ((moved.drop k).any fun x => x.1 == i) = true then rs.getD i default else ls.getD i default)
            ((List.range (ls.map (Expr.mapKeys f)).length).map fun i =>
              if (((movedMap f moved).drop k).any fun x => x.1 == i) = true then
                (rs.map (Expr.mapKeys f)).getD i default else (ls.map (Expr.mapKeys f)).getD i default) := by
          refine RGL.map (by rw [List.length_map]) fun i _ => ?_
          rw [movedMap_drop_any]
          exact rel_ite (fun _ => hgetD rs hrsG i) (fun _ => hgetD ls hlsG i)
        exact RG.eqRec hP hty (hgetD ls hlsG pos)
          (RG.lam hty (RG.lam (RG.eq hP (RG.lift hty 1 0) (RG.lift (hgetD ls hlsG pos) 1 0) (RG.bvar 0))
            (RG.eq hP (RG.lift hα 2 0) (hF 2 _ _ (RGL.liftAll hls 2))
              (hF 2 _ _ (RGL.set (RGL.liftAll hmid 2) pos (RG.bvar 1)))) bm) bm)
          (ih (k + 1) (by omega)) (hgetD rs hrsG pos) (RG.of_good hmem.1)

theorem RG.congr (hP : P.Pre) {ℓα : Level} {α : Expr md} {α' : Expr md'} (hα : RG P f α α')
    {F : Nat → List (Expr md) → Expr md} {F' : Nat → List (Expr md') → Expr md'}
    (hF : ∀ o l l', RGL P f l l' → RG P f (F o l) (F' o l'))
    {ls rs : List (Expr md)} {ls' rs' : List (Expr md')} (hls : RGL P f ls ls') (hrs : RGL P f rs rs')
    {moved : List (Nat × Expr md × Expr md × Level)} {moved' : List (Nat × Expr md' × Expr md' × Level)}
    (hmv : MRel P f moved moved') :
    RG P f (congrChain ℓα α F ls rs moved) (congrChain ℓα α' F' ls' rs' moved') := by
  obtain ⟨rfl, hlsG⟩ := hls; obtain ⟨rfl, hrsG⟩ := hrs; obtain ⟨rfl, hmvG⟩ := hmv
  exact RG.congrGo hP hα hF hlsG hrsG hmvG _ 0 rfl

/-- **The adapted minor's transport chain** (`_impl.rec`'s real-member minors) and
its renaming, by its recursion over the packed positions. -/
theorem RG.go (hP : P.Pre) {ℓ : Level} {fl : ACtor md → Nat → Level} {fl' : ACtor md' → Nat → Level}
    {c : ACtor md} {c' : ACtor md'} (hcn : c'.nF = c.nF) (hfl : ∀ k, fl' c' k = fl c k)
    {fv : Nat → Expr md} {fv' : Nat → Expr md'} (hfv : ∀ i, RG P f (fv i) (fv' i)) {packed : List Nat}
    {ma : Nat → List (Expr md) → Expr md} {ma' : Nat → List (Expr md') → Expr md'}
    (hma : ∀ o l l', RGL P f l l' → RG P f (ma o l) (ma' o l'))
    {pu : Nat → Expr md × Expr md × Expr md} {pu' : Nat → Expr md' × Expr md' × Expr md'}
    (hpu : ∀ i, RG P f (pu i).1 (pu' i).1 ∧ RG P f (pu i).2.1 (pu' i).2.1 ∧ RG P f (pu i).2.2 (pu' i).2.2) :
    ∀ (ks done : List Nat) {acc : Expr md} {acc' : Expr md'}, RG P f acc acc' →
      RG P f (genNested.go ℓ fl c fv packed ma pu ks done acc)
        (genNested.go ℓ fl' c' fv' packed ma' pu' ks done acc')
  | [], _, _, _, h => by simp only [genNested.go]; exact h
  | k :: rest, done, acc, acc', h => by
    simp only [genNested.go]
    obtain ⟨h1, h2, h3⟩ := hpu k
    revert h1 h2 h3
    rcases pu k with ⟨a, b, d⟩
    rcases pu' k with ⟨a', b', d'⟩
    intro h1 h2 h3
    rw [hfl k]
    refine RG.go hP hcn hfl hfv hma hpu rest _ (RG.eqRec hP h3 h1 ?_ h (hfv k) h2)
    refine RG.lam h3 (RG.lam (RG.eq hP (RG.lift h3 1 0) (RG.lift h1 1 0) (RG.bvar 0)) (hma 2 _ _ ?_) bm) bm
    refine RGL.map (by rw [hcn]) fun i _ => ?_
    exact rel_ite (fun _ => RG.bvar 1) fun _ => rel_ite (fun _ => RG.lift (hfv i) 2 0) fun _ =>
      rel_ite (fun _ => RG.lift (hpu i).1 2 0) fun _ => RG.lift (hfv i) 2 0

/-- Optional terms per position, and their renaming. -/
def FORG (P : KeyScope md) (f : md.Id → md'.Id) (zs : Nat → Option (Expr md))
    (zs' : Nat → Option (Expr md')) : Prop :=
  ∀ i, ORG P f (zs i) (zs' i)

theorem FORG.none : FORG P f (fun _ => (none : Option (Expr md))) (fun _ => none) := fun _ => ORG.none

theorem ORG.lift {o : Option (Expr md)} {o' : Option (Expr md')} (h : ORG P f o o') (n c : Nat) :
    ORG P f (o.map (·.liftLooseBVars n c)) (o'.map (·.liftLooseBVars n c)) := by
  obtain ⟨rfl, h⟩ := h
  cases o with
  | none => exact ORG.none
  | some e => exact ORG.some (RG.lift ⟨rfl, h e rfl⟩ n c)

theorem RG.getDz {zs : Nat → Option (Expr md)} {zs' : Nat → Option (Expr md')} (h : FORG P f zs zs')
    (k : Nat) {d : Expr md} {d' : Expr md'} (hd : RG P f d d') : RG P f ((zs k).getD d) ((zs' k).getD d') := by
  obtain ⟨h1, h2⟩ := h k
  rw [h1]
  cases hz : zs k with
  | none => exact hd
  | some e => exact ⟨rfl, h2 e hz⟩

theorem goodRecD {recs : List (IndRecRec md)} (hrD : ∀ k, (recs.getD k default).cv.name.Good P) (k : Nat) :
    (modelName (recs.getD k default).cv.name).Good P := hrD k

theorem RG.constRecD {recs : List (IndRecRec md)} (hrD : ∀ k, (recs.getD k default).cv.name.Good P)
    (k : Nat) (ls : List Level) :
    RG P f (.const (modelName (recs.getD k default).cv.name) ls)
      (.const (modelName (Key.map f (recs.getD k default).cv.name)) ls) :=
  RG.const rfl (goodRecD hrD k) rfl

theorem MRel.map {α : Type} {l : List α} {g : α → Nat × Expr md × Expr md × Level}
    {g' : α → Nat × Expr md' × Expr md' × Level} (h : ∀ x ∈ l, OMRel P f (some (g x)) (some (g' x))) :
    MRel P f (l.map g) (l.map g') := by
  rw [← List.filterMap_eq_map, ← List.filterMap_eq_map]
  exact MRel.filterMap rfl h

/-- **The iota statement's transport chain** (a real member's `goT`) and its renaming. -/
theorem RG.goT (hP : P.Pre) {ℓ : Level} {mems : List (Mem md)} {mems' : List (Mem md')}
    (hmj : ∀ t, (mems'.getD t default).j = (mems.getD t default).j)
    {fam : Family md} (hfam : fam.Good P)
    {fl : ACtor md → Nat → Level} {fl' : ACtor md' → Nat → Level}
    {cpn : Nat → Key md} {cpn' : Nat → Key md'} (hcpn : ∀ j, cpn' j = (cpn j).map f)
    (hcpnG : ∀ j, (cpn j).Good P)
    {ai : Key md → Nat → List (Expr md) → List (Expr md) → Expr md}
    {ai' : Key md' → Nat → List (Expr md') → List (Expr md') → Expr md'}
    (hai : ∀ nm o l l' a a', nm.Good P → RGL P f l l' → RGL P f a a' → RG P f (ai nm o l a) (ai' (nm.map f) o l' a'))
    {c : ACtor md} {c' : ACtor md'} (hck : c'.kinds = c.kinds) (hct : c'.teles = c.teles)
    (hfl : ∀ k, fl' c' k = fl c k)
    {nF oP : Nat} {packed : List Nat}
    {telOf : Nat → Nat → List (Expr md)} {telOf' : Nat → Nat → List (Expr md')}
    (htel : ∀ o i, RGL P f (telOf o i) (telOf' o i))
    {idxOf : Nat → Nat → List (Expr md)} {idxOf' : Nat → Nat → List (Expr md')}
    (hidx : ∀ o i, RGL P f (idxOf o i) (idxOf' o i))
    {uOf : Nat → Nat → Expr md} {uOf' : Nat → Nat → Expr md'}
    (hu : ∀ o i, RG P f (uOf o i) (uOf' o i))
    {cOf : Nat → Nat → Expr md} {cOf' : Nat → Nat → Expr md'}
    (hcOf : ∀ o i, RG P f (cOf o i) (cOf' o i))
    {o' : Nat} {zOf hOf : Nat → Expr md}
    {zOf' hOf' : Nat → Expr md'} (hz : ∀ i, RG P f (zOf i) (zOf' i)) (hh : ∀ i, RG P f (hOf i) (hOf' i))
    {pk : Nat → Nat → Expr md → Expr md} {pk' : Nat → Nat → Expr md' → Expr md'}
    (hpk : ∀ o i e e', RG P f e e' → RG P f (pk o i e) (pk' o i e'))
    {ma : Nat → List (Expr md) → Expr md} {ma' : Nat → List (Expr md') → Expr md'}
    (hma : ∀ o l l', RGL P f l l' → RG P f (ma o l) (ma' o l')) :
    ∀ (ks done : List Nat) {acc : Expr md} {acc' : Expr md'}, RG P f acc acc' →
      RG P f (genNested.goT mems fam ℓ fl cpn ai c nF oP packed telOf idxOf uOf cOf o' zOf hOf pk ma ks done acc)
        (genNested.goT mems' (fam.mapKeys f) ℓ fl' cpn' ai' c' nF oP packed telOf' idxOf' uOf' cOf' o' zOf' hOf' pk'
          ma' ks done acc')
  | [], _, _, _, h => by simp only [genNested.goT]; exact h
  | k :: rest, done, acc, acc', h => by
    simp only [genNested.goT]
    rw [hck, hct, hfl k, hmj, hcpn]
    have haux := RG.pis (htel o' k) (RG.aux hfam ((c.kinds.getD k none).getD 0) (oP + o' + c.teles.getD k 0) (hidx o' k))
    have hcp : RG P f
        (if (c.teles.getD k 0 == 0) = true then
          ai (cpn (mems.getD ((c.kinds.getD k none).getD 0) default).j) (oP + o') (idxOf o' k) [uOf o' k, zOf k, hOf k]
         else Ix.Kernel.Frontend.InModel.congrPackFun (fl c k) (cOf o' k)
          (mkPis (telOf o' k) (auxAt fam ((c.kinds.getD k none).getD 0) (oP + o' + c.teles.getD k 0) (idxOf o' k)))
          (fun d x => pk d k x) (uOf o' k) (zOf k) (hOf k))
        (if (c.teles.getD k 0 == 0) = true then
          ai' ((cpn (mems.getD ((c.kinds.getD k none).getD 0) default).j).map f) (oP + o') (idxOf' o' k) [uOf' o' k, zOf' k, hOf' k]
         else Ix.Kernel.Frontend.InModel.congrPackFun (fl c k) (cOf' o' k)
          (mkPis (telOf' o' k) (auxAt (fam.mapKeys f) ((c.kinds.getD k none).getD 0) (oP + o' + c.teles.getD k 0) (idxOf' o' k)))
          (fun d x => pk' d k x) (uOf' o' k) (zOf' k) (hOf' k)) :=
      rel_ite
        (fun _ => hai _ _ _ _ _ _ (hcpnG _) (hidx o' k) (RGL.cons (hu o' k) (RGL.cons (hz k) (RGL.cons (hh k) RGL.nil))))
        (fun _ => RG.congrPackFun hP (hcOf o' k) haux (fun d _ _ he => hpk d k _ _ he) (hu o' k) (hz k) (hh k))
    refine RG.goT hP hmj hfam hcpn hcpnG hai hck hct hfl htel hidx hu hcOf hz hh hpk hma rest _
      (RG.eqRec hP haux (hpk 0 k _ _ (hu o' k)) ?_ h (hpk 0 k _ _ (hz k)) hcp)
    refine RG.lam haux (RG.lam (RG.eq hP (RG.lift haux 1 0) (hpk 1 k _ _ (RG.lift (hu o' k) 1 0))
      (RG.bvar 0)) (hma 2 _ _ ?_) bm) bm
    refine RGL.map rfl fun i _ => ?_
    exact rel_ite (fun _ => RG.bvar 1) fun _ =>
      rel_ite (fun _ => rel_ite (fun _ => hpk _ _ _ _ (RG.lift (hz i) _ _))
        fun _ => hpk _ _ _ _ (RG.lift (hu o' i) _ _)) fun _ => RG.lift (RG.bvar _) _ _

/-- **The iota proof's nested generalisations** and their renaming. -/
theorem RG.nest (hP : P.Pre) {ℓ : Level} {fl : ACtor md → Nat → Level} {fl' : ACtor md' → Nat → Level}
    {c : ACtor md} {c' : ACtor md'} (hfl : ∀ k, fl' c' k = fl c k)
    {nF : Nat} {uOf eOf cOf : Nat → Nat → Expr md}
    {uOf' eOf' cOf' : Nat → Nat → Expr md'} (hu : ∀ o i, RG P f (uOf o i) (uOf' o i))
    (he : ∀ o i, RG P f (eOf o i) (eOf' o i)) (hc : ∀ o i, RG P f (cOf o i) (cOf' o i))
    {st : Nat → (Nat → Option (Expr md)) → (Nat → Option (Expr md)) → Expr md × Expr md × Expr md}
    {st' : Nat → (Nat → Option (Expr md')) → (Nat → Option (Expr md')) → Expr md' × Expr md' × Expr md'}
    (hst : ∀ o zs zs' hs hs', FORG P f zs zs' → FORG P f hs hs' →
      RG P f (st o zs hs).1 (st' o zs' hs').1 ∧ RG P f (st o zs hs).2.1 (st' o zs' hs').2.1 ∧
        RG P f (st o zs hs).2.2 (st' o zs' hs').2.2) :
    ∀ (ks : List Nat) (o' : Nat) {zs hs : Nat → Option (Expr md)} {zs' hs' : Nat → Option (Expr md')},
      FORG P f zs zs' → FORG P f hs hs' →
      RG P f (genNested.nest ℓ fl c nF uOf cOf eOf st ks o' zs hs)
        (genNested.nest ℓ fl' c' nF uOf' cOf' eOf' st' ks o' zs' hs')
  | [], o', zs, hs, zs', hs', hz, hh => by
    simp only [genNested.nest]
    obtain ⟨h1, h2, -⟩ := hst o' zs zs' hs hs' hz hh
    exact RG.refl hP h1 h2
  | k :: rest, o', zs, hs, zs', hs', hz, hh => by
    simp only [genNested.nest]
    rw [hfl k]
    obtain ⟨h1, h2, h3⟩ := hst (o' + 2)
      (fun i => if (i == k) = true then some (Expr.bvar 1) else (zs i).map (·.liftLooseBVars 2 0))
      (fun i => if (i == k) = true then some (Expr.bvar 1) else (zs' i).map (·.liftLooseBVars 2 0))
      (fun i => if (i == k) = true then some (Expr.bvar 0) else (hs i).map (·.liftLooseBVars 2 0))
      (fun i => if (i == k) = true then some (Expr.bvar 0) else (hs' i).map (·.liftLooseBVars 2 0))
      (fun i => rel_ite (fun _ => ORG.some (RG.bvar 1)) (fun _ => ORG.lift (hz i) 2 0))
      (fun i => rel_ite (fun _ => ORG.some (RG.bvar 0)) (fun _ => ORG.lift (hh i) 2 0))
    exact RG.eqRec hP (hc o' k) (hu o' k)
      (RG.lam (hc o' k) (RG.lam (RG.eq hP (RG.lift (hc o' k) 1 0) (RG.lift (hu o' k) 1 0) (RG.bvar 0))
        (RG.eq hP h1 h2 h3) bm) bm)
      (RG.nest hP hfl hu he hc hst rest o' (fun i => rel_ite (fun _ => ORG.some (hu o' k)) (fun _ => hz i))
        (fun i => rel_ite (fun _ => ORG.some (RG.refl hP (hc o' k) (hu o' k))) (fun _ => hh i)))
      (RG.lift (RG.bvar _) o' 0) (he o' k)

/-- A container group's constructors, in the container family's order, renamed. -/
theorem gctors_map (cs : List (ACtor md)) (tags : List Nat) :
    List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) (cs.map (ACtor.mapKeys f))) [] tags =
      (List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) cs) [] tags).map
        (ACtor.mapKeys f) := by
  suffices ∀ acc : List (ACtor md),
      List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) (cs.map (ACtor.mapKeys f)))
          (acc.map (ACtor.mapKeys f)) tags =
        (List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) cs) acc tags).map
          (ACtor.mapKeys f) from this []
  induction tags with
  | nil => intro acc; rfl
  | cons t ts ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [← ih, List.map_append, List.filter_map]
    rfl

theorem mem_gctors {cs : List (ACtor md)} {tags : List Nat} {c : ACtor md}
    (h : c ∈ List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) cs) [] tags) : c ∈ cs := by
  suffices ∀ acc : List (ACtor md),
      c ∈ List.foldl (fun acc t => acc ++ List.filter (fun x => x.mem == t) cs) acc tags → c ∈ acc ∨ c ∈ cs from
    (this [] h).resolve_left (fun h => nomatch h)
  clear h
  induction tags with
  | nil => intro acc h; exact Or.inl h
  | cons t ts ih =>
    intro acc h
    rcases ih _ h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_filter.mp h).1
    · exact Or.inr h

theorem dispatch_RG {e : Expr md} {e' : Expr md'} (h : RG P f e e') : RG P f e e' := h
theorem dispatch_RGL {l : List (Expr md)} {l' : List (Expr md')} (h : RGL P f l l') : RGL P f l l' := h
theorem dispatch_ORG {o : Option (Expr md)} {o' : Option (Expr md')} (h : ORG P f o o') : ORG P f o o' := h
theorem dispatch_MRel {m : List (Nat × Expr md × Expr md × Level)} {m' : List (Nat × Expr md' × Expr md' × Level)}
    (h : MRel P f m m') : MRel P f m m' := h
theorem dispatch_OMRel {o : Option (Nat × Expr md × Expr md × Level)}
    {o' : Option (Nat × Expr md' × Expr md' × Level)} (h : OMRel P f o o') : OMRel P f o o' := h
theorem dispatch_KeyGood {k : Key md} (h : k.Good P) : k.Good P := h
theorem dispatch_MemGood {m : Mem md} (h : m.Good P) : m.Good P := h
theorem eq_of_RG {e : Expr md} {e' : Expr md'} (h : RG P f e e') : e' = e.mapKeys f := h.1
theorem eq_of_RGL {l : List (Expr md)} {l' : List (Expr md')} (h : RGL P f l l') :
    l' = l.map (Expr.mapKeys f) := h.1

/-- **Descend through the generated code**: one builder per step, both
sides at once; what it cannot take apart (a `match`, a list over the
renamed members) is left as a goal. Dispatches by outer goal predicate
so each builder only runs on matching goals without eager context scans. -/
macro "rg" : tactic => `(tactic| repeat' (first
  | rfl
  | assumption
  | intro _
  | (with_reducible apply dispatch_RG; first
      | (with_reducible apply RG.bvar)
      | (with_reducible apply RG.sort)
      | (with_reducible apply RG.appN)
      | (with_reducible apply RG.cP)
      | (with_reducible apply RG.const)
      | (with_reducible apply RG.pis)
      | (with_reducible apply RG.lams)
      | (with_reducible apply RG.lift)
      | (with_reducible apply RG.app)
      | (with_reducible apply RG.lam)
      | (with_reducible apply RG.pi)
      | (with_reducible apply RG.aux)
      | (with_reducible apply RG.carrD)
      | (with_reducible apply RG.carr)
      | (with_reducible apply RG.spec)
      | (with_reducible apply RG.rn)
      | (with_reducible apply RG.eq)
      | (with_reducible apply RG.refl)
      | (with_reducible apply RG.eqRec)
      | (with_reducible apply RG.getDz)
      | (with_reducible apply RG.constRecD)
      | (with_reducible apply RG.idxBD)
      | (with_reducible apply RG.idxB; assumption)
      | (with_reducible apply RG.idxBm)
      | (with_reducible apply RG.dom; assumption)
      | (with_reducible apply RG.domm)
      | (with_reducible apply RG.tbody; assumption)
      | (with_reducible apply RG.tbodym)
      | (with_reducible apply RG.funextTele)
      | (with_reducible apply RG.congrFunTele)
      | (with_reducible apply RG.congrPackFun)
      | (with_reducible apply RG.rhsPacked)
      | (with_reducible apply RG.congr)
      | (with_reducible apply RG.go)
      | (with_reducible apply RG.goT)
      | (with_reducible apply RG.nest)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite)
      | (with_reducible apply RG.of_good; assumption))
  | (with_reducible apply dispatch_RGL; first
      | (with_reducible apply RGL.vars)
      | (with_reducible apply RGL.nil)
      | (with_reducible apply RGL.cons)
      | (with_reducible apply RGL.append)
      | (with_reducible apply RGL.take)
      | (with_reducible apply RGL.args)
      | (with_reducible apply RGL.liftAll)
      | (with_reducible apply RGL.lifts)
      | (with_reducible apply RGL.liftT)
      | (with_reducible apply RGL.set)
      | (with_reducible apply RGL.fieldIdxAt)
      | (with_reducible apply RGL.fieldIdx)
      | (with_reducible apply RGL.mc)
      | (with_reducible apply RGL.tele; assumption)
      | (with_reducible apply RGL.telem)
      | (with_reducible apply RGL.idx)
      | (with_reducible apply RGL.pinsD)
      | (with_reducible apply RGL.pins)
      | (with_reducible apply RGL.idxBs)
      | (with_reducible apply RGL.doms)
      | (with_reducible apply RGL.mapG; assumption)
      | (with_reducible refine RGL.mapR ?_ ?_; rotate_left; intro _ _ _)
      | (with_reducible refine RGL.map ?_ ?_; rotate_left; intro _ _)
      | (with_reducible refine RGL.filterMap ?_ ?_; rotate_left; intro _ _)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite)
      | (with_reducible apply RGL.of_good; assumption))
  | (with_reducible apply dispatch_ORG; first
      | (with_reducible apply ORG.none)
      | (with_reducible apply ORG.some)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite))
  | (with_reducible apply dispatch_MRel; first
      | (with_reducible refine MRel.filterMap ?_ ?_; rotate_left; intro _ _)
      | (with_reducible apply MRel.map))
  | (with_reducible apply dispatch_OMRel; first
      | (with_reducible apply OMRel.none)
      | (with_reducible apply OMRel.some)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite))
  | ((with_reducible apply dispatch_KeyGood); first
      | (with_reducible apply goodRecD; assumption)
      | exact ‹KeyScope.Pre _› _ (by decide)
      | exact And.left ‹_›)
  | ((with_reducible apply dispatch_MemGood); first
      | (exact ‹∀ t, (List.getD _ t default).Good _› _))
  | (with_reducible apply FORG.none)
  | (with_reducible apply rel_cond)
  | (with_reducible apply rel_ite)
  | (with_reducible refine ⟨?_, ?_⟩)
  | (with_reducible apply eq_of_RG; assumption)
  | (with_reducible apply eq_of_RGL; assumption)
  | (simp only [Mem.mapKeys_tag, Mem.mapKeys_real?, Mem.mapKeys_j, Mem.mapKeys_nIdx, Mem.mapKeys_lv,
      Mem.mapKeys_pins_length, ACtor.mapKeys_mem, ACtor.mapKeys_kinds, ACtor.mapKeys_teles, ACtor.mapKeys_nF,
      ACtor.mapKeys_clv, ACtor.mapKeys_J, ACtor.mapKeys_jIn, ACtor.mapKeys_cname, Group.mapKeys_tags,
      Group.mapKeys_lv, Group.mapKeys_nPI, Group.mapKeys_large, getD_map_default Mem.mapKeys_default,
      getD_map_default IndRecRec.mapKeys_default, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_name,
      piBinders_mapBinders', mapBinders_getD])
  | (split <;> (rename_i h; try simp only [h]))))

/-- Prove an emitted type `need`ed through `replacePiBody`. -/
theorem ExRel.need_rpb (s s' : String) (k : Nat) {ty b : Expr md} {b' : Expr md'} (hb : RG P f b b') :
    ExRel (fun (a : Expr md) (a' : Expr md') => a' = a.mapKeys f ∧ True) (InModel.need s (Expr.replacePiBody k ty b))
      (InModel.need s' (Expr.replacePiBody k (ty.mapKeys f) b')) := by
  rw [hb.1, Expr.replacePiBody_mapKeys]; exact ExRel.need s s' fun _ _ => trivial

/-- A model value `need`ed through `pisToLams`, renamed and good. -/
theorem ExRel.need_pisRG (s s' : String) (k : Nat) {ty body : Expr md} {ty' body' : Expr md'}
    (ht : RG P f ty ty') (hb : RG P f body body') :
    ExRel (RG P f) (InModel.need s (Expr.pisToLams k ty body))
      (InModel.need s' (Expr.pisToLams k ty' body')) := by
  obtain ⟨rfl, ht⟩ := ht; obtain ⟨rfl, hb⟩ := hb
  rw [Expr.pisToLams_mapKeys]
  cases h : Expr.pisToLams k ty body with
  | none => exact ExRel.throw'
  | some a => exact ExRel.pure' ⟨rfl, Expr.pisToLams_good ht hb h⟩

/-- The state of the model-definition emission: the declarations and the heights. -/
def PS (P : KeyScope md) (f : md.Id → md'.Id) (s : Array (Declaration md) × List (Key md × Nat))
    (s' : Array (Declaration md') × List (Key md' × Nat)) : Prop :=
  s'.1 = s.1.map (Declaration.mapKeys f) ∧ s'.2 = keyMap f s.2 ∧ ∀ x ∈ s.2, x.1.Good P

/-- **One model definition pushed** on both sides (its hint through the heights). -/
theorem PS.push (hf : InjOn f P) {ctx : Ctx md} {ctx' : Ctx md'} (hctx : CtxAgree f P ctx ctx')
    {s : Array (Declaration md) × List (Key md × Nat)} {s' : Array (Declaration md') × List (Key md' × Nat)}
    (hs : PS P f s s') {nm : Key md} {nm' : Key md'} (hnm : nm' = nm.map f) (hnmG : nm.Good P)
    (l : List LevelParam) {ty : Expr md} {ty' : Expr md'} (hty : ty' = ty.mapKeys f) {v : Expr md}
    {v' : Expr md'} (hv : RG P f v v') :
    PS P f
      (s.1.push (.defnDecl ⟨nm, l, ty⟩ v (hintFor (fun x => match List.find? (fun y => y.1 == x) s.2 with
          | some (_, h) => h
          | none => ctx.heights x) v)),
        (nm, hintHeight (hintFor (fun x => match List.find? (fun y => y.1 == x) s.2 with
          | some (_, h) => h
          | none => ctx.heights x) v)) :: s.2)
      (s'.1.push (.defnDecl ⟨nm', l, ty'⟩ v' (hintFor (fun x => match List.find? (fun y => y.1 == x) s'.2 with
          | some (_, h) => h
          | none => ctx'.heights x) v')),
        (nm', hintHeight (hintFor (fun x => match List.find? (fun y => y.1 == x) s'.2 with
          | some (_, h) => h
          | none => ctx'.heights x) v')) :: s'.2) := by
  obtain ⟨out, hs⟩ := s
  obtain ⟨out', hs'⟩ := s'
  obtain ⟨h1, h2, hsG⟩ := hs
  simp only at h1 h2 hsG ⊢
  subst h1 h2 hnm hty
  obtain ⟨rfl, hvG⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · simp only [Array.map_push, Declaration.mapKeys]
    exact congrArg (fun h => (Array.map (Declaration.mapKeys f) out).push
      (Declaration.defnDecl _ (Expr.mapKeys f v) h)) (hint_eq hf hctx hsG hvG)
  · simp only [keyMap_cons]
    exact congrArg (fun h => (Key.map f nm, hintHeight h) :: keyMap f hs) (hint_eq hf hctx hsG hvG)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hnmG
    · exact hsG x hx

/-- A theorem pushed on both sides. -/
theorem PS.pushThm {s : Array (Declaration md) × List (Key md × Nat)}
    {s' : Array (Declaration md') × List (Key md' × Nat)} (hs : PS P f s s') {nm : Key md} {nm' : Key md'}
    (hnm : nm' = nm.map f) (l : List LevelParam) {ty v : Expr md} {ty' v' : Expr md'}
    (hty : ty' = ty.mapKeys f) (hv : v' = v.mapKeys f) :
    PS P f (s.1.push (.thmDecl ⟨nm, l, ty⟩ v), s.2) (s'.1.push (.thmDecl ⟨nm', l, ty'⟩ v'), s'.2) := by
  obtain ⟨h1, h2, hsG⟩ := hs
  subst hnm hty hv
  exact ⟨by rw [h1, Array.map_push]; rfl, h2, hsG⟩

/-- The projection-artifact loop's state: the emission state and the stop flag. -/
def PS3 (P : KeyScope md) (f : md.Id → md'.Id) (s : Array (Declaration md) × List (Key md × Nat) × Bool)
    (s' : Array (Declaration md') × List (Key md' × Nat) × Bool) : Prop :=
  PS P f (s.1, s.2.1) (s'.1, s'.2.1) ∧ s'.2.2 = s.2.2

theorem PS3.of {a : Array (Declaration md)} {b : List (Key md × Nat)} {a' : Array (Declaration md')}
    {b' : List (Key md' × Nat)} {c : Bool} (h : PS P f (a, b) (a', b')) : PS3 P f (a, b, c) (a', b', c) :=
  ⟨h, rfl⟩

/-- `pisToLams` at renamed good arguments. -/
theorem pisToLams_RG {k : Nat} {ty b : Expr md} {ty' b' : Expr md'} (ht : RG P f ty ty')
    (hb : RG P f b b') : Expr.pisToLams k ty' b' = (Expr.pisToLams k ty b).map (Expr.mapKeys f) := by
  obtain ⟨rfl, -⟩ := ht; obtain ⟨rfl, -⟩ := hb
  exact Expr.pisToLams_mapKeys k ty b

/-- A theorem pushed on a renamed array. -/
theorem push_thm_map {o : Array (Declaration md)} {nm : Key md} {nm' : Key md'} (hnm : nm' = nm.map f)
    (l : List LevelParam) {ty v : Expr md} {ty' v' : Expr md'} (hty : ty' = ty.mapKeys f)
    (hv : v' = v.mapKeys f) :
    (o.map (Declaration.mapKeys f)).push (.thmDecl ⟨nm', l, ty'⟩ v') =
      (o.push (.thmDecl ⟨nm, l, ty⟩ v)).map (Declaration.mapKeys f) := by
  subst hnm hty hv; rw [Array.map_push]; rfl

theorem ExRel.matchOpt {ε ε' α β γ γ' : Type} {R : α → β → Prop}
    {o : Option γ} {o' : Option γ'}
    {fn : Except ε α} {fs : γ → Except ε α}
    {fn' : Except ε' β} {fs' : γ' → Except ε' β}
    {g : γ → γ'} (ho : o' = o.map g)
    (hnone : o = none → ExRel R fn fn')
    (hsome : ∀ x, o = some x → ExRel R (fs x) (fs' (g x))) :
    ExRel R (match o with | none => fn | some x => fs x)
            (match o' with | none => fn' | some y => fs' y) := by
  subst ho
  cases h : o with
  | none => exact hnone h
  | some x => exact hsome x h

/-! ## Shared `genNested` expression builders and atomic `RG`/`RGL` rules

Character-for-character definitional mirrors of the shared `let` builders in
`genNested` (post `← Bool.cond_eq_ite`), so the three parallel phase modules
(`InModelGenNestedUnpack`, `InModelGenNestedRec`, `InModelGenNestedIotaProj`)
close every builder application in one step without unfolding it. -/

def gnSpecDoms (fam : Family md) (c : ACtor md) (o : Nat) : List (Expr md) :=
  (List.range c.nF).map fun i => specAll fam (o + i) ((c.doms.getD i default).liftLooseBVars o i)

def gnModelDoms (bn : List (Key md)) (c : ACtor md) (o : Nat) : List (Expr md) :=
  (List.range c.nF).map fun i =>
    Expr.renameConsts (fun x => bif bn.contains x then modelName x else x)
      ((c.doms.getD i default).liftLooseBVars o i)

def gnFieldIdx (fam : Family md) (c : ACtor md) (i o' : Nat) : List (Expr md) :=
  (((matchCarrier fam (i + c.teles.getD i 0) (teleBody c i)).map (·.2)).getD []).map
    (·.liftLooseBVars o' (c.teles.getD i 0))

def gnFieldIdxAt (fam : Family md) (c : ACtor md) (i o o' : Nat) : List (Expr md) :=
  ((((matchCarrier fam (i + c.teles.getD i 0) (teleBody c i)).map (·.2)).getD []).map
    (·.liftLooseBVars o (i + c.teles.getD i 0))).map (·.liftLooseBVars o' (c.teles.getD i 0))

def gnCtorIdxAt (c : ACtor md) (o o' : Nat) : List (Expr md) :=
  (c.idx.map (·.liftLooseBVars o c.nF)).map (·.liftLooseBVars o' 0)

def gnTagDispatch (T : Key md) (lps : List LevelParam) (nP : Nat) (u : Level)
    (o : Nat) (ℓs : Level) (branches : List (Expr md)) (i s : Expr md) : Expr md :=
  let motTag : Expr md := .lam
    (Expr.mkAppN (constP (tagName T) lps) (varsAt o nP))
    (.forallE
      (Expr.mkAppN (constP (auxName T) lps) (varsAt (o + 1) nP ++ [.bvar 0])) (.sort ℓs) bm) bm
  Expr.mkAppN (.const (auxKey (tagName T) .recursor) (Level.imax u (.succ ℓs) :: lps.map .param))
    (varsAt o nP ++ [motTag] ++ branches ++ [i, s])

def gnDispatchMotive (T : Key md) (lps : List LevelParam) (nP : Nat) (u : Level)
    (o : Nat) (ℓs : Level) (branchesAt : Nat → List (Expr md)) : Expr md :=
  Expr.lam (Expr.mkAppN (constP (tagName T) lps) (varsAt o nP))
    (.lam (Expr.mkAppN (constP (auxName T) lps) (varsAt (o + 1) nP ++ [.bvar 0]))
      (gnTagDispatch T lps nP u (o + 2) ℓs (branchesAt (o + 2)) (.bvar 1) (.bvar 0)) bm) bm

def gnIdxBsAt (fam : Family md) (mem : Mem md) (o : Nat) : List (Expr md) :=
  (List.range mem.nIdx).map fun j => (specAll fam j (mem.idxBs.getD j default)).liftLooseBVars o j

def gnIdxBsAtM (bn : List (Key md)) (mem : Mem md) (o : Nat) : List (Expr md) :=
  (List.range mem.nIdx).map fun j =>
    (Expr.renameConsts (fun x => bif bn.contains x then modelName x else x)
      (mem.idxBs.getD j default)).liftLooseBVars o j

def gnAppImpl (lps : List LevelParam) (nP : Nat) (nm : Key md) (o : Nat)
    (idx args : List (Expr md)) : Expr md :=
  Expr.mkAppN (constP nm lps) (varsAt o nP ++ idx ++ args)

def gnIhPos (c : ACtor md) (i : Nat) : Nat :=
  ((List.range i).filter fun i' => (c.kinds.getD i' none).isSome).length

def gnNIhOf (c : ACtor md) : Nat :=
  (c.kinds.filter (·.isSome)).length

def gnIhBinder (T : Key md) (lps : List LevelParam) (nP : Nat) (fam : Family md)
    (mot : Nat → Expr md) (c : ACtor md) (i t oP fo : Nat) : Expr md :=
  mkPis (liftTele (teleDoms c i) i oP (fo - i))
    (Expr.mkAppN (mot (c.teles.getD i 0))
      [Expr.mkAppN (constP (tagCtorName T t) lps)
         (varsAt (oP + fo + c.teles.getD i 0) nP ++ gnFieldIdxAt fam c i oP (fo - i)),
       Expr.mkAppN (.bvar (fo - 1 - i + c.teles.getD i 0)) (varsAt 0 (c.teles.getD i 0))])

theorem RGL.gnSpecDoms (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P)
    {c : ACtor md} (hc : c.Good P) (o : Nat) :
    RGL P f (gnSpecDoms fam c o) (gnSpecDoms (fam.mapKeys f) (c.mapKeys f) o) := by
  unfold InModel.gnSpecDoms; rg

theorem RGL.gnModelDoms (hf : InjOn f P) {bn : List (Key md)} (hbn : ∀ k ∈ bn, k.Good P)
    {c : ACtor md} (hc : c.Good P) (o : Nat) :
    RGL P f (gnModelDoms bn c o) (gnModelDoms (bn.map (Key.map f)) (c.mapKeys f) o) := by
  unfold InModel.gnModelDoms; rg

theorem RGL.gnFieldIdx (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P)
    {c : ACtor md} (hc : c.Good P) (i o' : Nat) :
    RGL P f (gnFieldIdx fam c i o') (gnFieldIdx (fam.mapKeys f) (c.mapKeys f) i o') := by
  unfold InModel.gnFieldIdx; rg

theorem RGL.gnFieldIdxAt (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P)
    {c : ACtor md} (hc : c.Good P) (i o o' : Nat) :
    RGL P f (gnFieldIdxAt fam c i o o') (gnFieldIdxAt (fam.mapKeys f) (c.mapKeys f) i o o') := by
  unfold InModel.gnFieldIdxAt; rg

theorem RGL.gnCtorIdxAt {c : ACtor md} (hc : c.Good P) (o o' : Nat) :
    RGL P f (gnCtorIdxAt c o o') (gnCtorIdxAt (c.mapKeys f) o o') := by
  unfold InModel.gnCtorIdxAt; rg

theorem RG.gnTagDispatch {T : Key md} (hT : T.Good P) (lps : List LevelParam) (nP : Nat)
    (u : Level) (o : Nat) (ℓs : Level) {bs : List (Expr md)} {bs' : List (Expr md')}
    {i s : Expr md} {i' s' : Expr md'}
    (hbs : RGL P f bs bs') (hi : RG P f i i') (hs : RG P f s s') :
    RG P f (gnTagDispatch T lps nP u o ℓs bs i s)
      (gnTagDispatch (T.map f) lps nP u o ℓs bs' i' s') := by
  unfold InModel.gnTagDispatch; rg

theorem RG.gnDispatchMotive {T : Key md} (hT : T.Good P) (lps : List LevelParam) (nP : Nat)
    (u : Level) (o : Nat) (ℓs : Level)
    {ba : Nat → List (Expr md)} {ba' : Nat → List (Expr md')}
    (hba : RGL P f (ba (o + 2)) (ba' (o + 2))) :
    RG P f (gnDispatchMotive T lps nP u o ℓs ba)
      (gnDispatchMotive (T.map f) lps nP u o ℓs ba') := by
  unfold InModel.gnDispatchMotive
  exact RG.lam (RG.appN (RG.cP (k := tagName T) rfl hT lps) (RGL.vars o nP))
    (RG.lam (RG.appN (RG.cP (k := auxName T) rfl hT lps) (RGL.append (RGL.vars (o + 1) nP) (RGL.cons (RG.bvar 0) RGL.nil)))
      (RG.gnTagDispatch hT lps nP u (o + 2) ℓs hba (RG.bvar 1) (RG.bvar 0)) bm) bm

theorem RGL.gnIdxBsAt (hf : InjOn f P) {fam : Family md} (hfam : fam.Good P)
    {mem : Mem md} (hmem : mem.Good P) (o : Nat) :
    RGL P f (gnIdxBsAt fam mem o) (gnIdxBsAt (fam.mapKeys f) (mem.mapKeys f) o) := by
  unfold InModel.gnIdxBsAt; rg

theorem RGL.gnIdxBsAtM (hf : InjOn f P) {bn : List (Key md)} (hbn : ∀ k ∈ bn, k.Good P)
    {mem : Mem md} (hmem : mem.Good P) (o : Nat) :
    RGL P f (gnIdxBsAtM bn mem o) (gnIdxBsAtM (bn.map (Key.map f)) (mem.mapKeys f) o) := by
  unfold InModel.gnIdxBsAtM; rg

theorem RGL.gnIdxBsAtMD (hf : InjOn f P) {bn : List (Key md)} (hbn : ∀ k ∈ bn, k.Good P)
    {mems : List (Mem md)} (hmD : ∀ t, (mems.getD t default).Good P) (t o : Nat) :
    RGL P f (InModel.gnIdxBsAtM bn (mems.getD t default) o)
      (InModel.gnIdxBsAtM (bn.map (Key.map f)) ((mems.map (Mem.mapKeys f)).getD t default) o) := by
  rw [getD_map_default Mem.mapKeys_default]
  exact RGL.gnIdxBsAtM hf hbn (hmD t) o

theorem RG.gnAppImpl (lps : List LevelParam) (nP : Nat) {nm : Key md} {nm' : Key md'}
    (hnm : nm' = nm.map f) (hnmG : nm.Good P) (o : Nat)
    {idx args : List (Expr md)} {idx' args' : List (Expr md')}
    (hidx : RGL P f idx idx') (hargs : RGL P f args args') :
    RG P f (gnAppImpl lps nP nm o idx args) (gnAppImpl lps nP nm' o idx' args') := by
  unfold InModel.gnAppImpl; rg

@[simp] theorem gnIhPos_mapKeys (c : ACtor md) (i : Nat) :
    gnIhPos (c.mapKeys f) i = gnIhPos c i := rfl

@[simp] theorem gnNIhOf_mapKeys (c : ACtor md) :
    gnNIhOf (c.mapKeys f) = gnNIhOf c := rfl

theorem RG.gnIhBinder (hf : InjOn f P) {T : Key md} (hT : T.Good P) (lps : List LevelParam)
    (nP : Nat) {fam : Family md} (hfam : fam.Good P)
    {mot : Nat → Expr md} {mot' : Nat → Expr md'}
    {c : ACtor md} (hc : c.Good P) (i t oP fo : Nat)
    (hmot : RG P f (mot (c.teles.getD i 0)) (mot' ((c.mapKeys f).teles.getD i 0))) :
    RG P f (gnIhBinder T lps nP fam mot c i t oP fo)
      (gnIhBinder (T.map f) lps nP (fam.mapKeys f) mot' (c.mapKeys f) i t oP fo) := by
  unfold InModel.gnIhBinder
  exact RG.pis (RGL.liftT (RGL.tele hc i) i oP (fo - i))
    (RG.appN hmot
      (RGL.cons (RG.appN (RG.cP (k := tagCtorName T t) rfl hT lps)
          (RGL.append (RGL.vars (oP + fo + c.teles.getD i 0) nP) (RGL.gnFieldIdxAt hf hfam hc i oP (fo - i))))
        (RGL.cons (RG.appN (RG.bvar _) (RGL.vars 0 _)) RGL.nil)))

/-- Extended `rg` tactic that closes the 11 shared `gn*` builders in one atomic step. -/
macro "rg_gn" : tactic => `(tactic| repeat' (first
  | rfl
  | assumption
  | intro _
  | (with_reducible apply dispatch_RG; first
      | (with_reducible apply RG.gnDispatchMotive)
      | (with_reducible apply RG.gnTagDispatch)
      | (with_reducible apply RG.gnAppImpl)
      | (with_reducible apply RG.gnIhBinder)
      | (with_reducible apply RG.bvar)
      | (with_reducible apply RG.sort)
      | (with_reducible apply RG.appN)
      | (with_reducible apply RG.cP)
      | (with_reducible apply RG.const)
      | (with_reducible apply RG.pis)
      | (with_reducible apply RG.lams)
      | (with_reducible apply RG.lift)
      | (with_reducible apply RG.app)
      | (with_reducible apply RG.lam)
      | (with_reducible apply RG.pi)
      | (with_reducible apply RG.aux)
      | (with_reducible apply RG.carrD)
      | (with_reducible apply RG.carr)
      | (with_reducible apply RG.spec)
      | (with_reducible apply RG.rn)
      | (with_reducible apply RG.eq)
      | (with_reducible apply RG.refl)
      | (with_reducible apply RG.eqRec)
      | (with_reducible apply RG.getDz)
      | (with_reducible apply RG.constRecD)
      | (with_reducible apply RG.idxBD)
      | (with_reducible apply RG.idxB; assumption)
      | (with_reducible apply RG.idxBm)
      | (with_reducible apply RG.dom; assumption)
      | (with_reducible apply RG.domm)
      | (with_reducible apply RG.tbody; assumption)
      | (with_reducible apply RG.tbodym)
      | (with_reducible apply RG.funextTele)
      | (with_reducible apply RG.congrFunTele)
      | (with_reducible apply RG.congrPackFun)
      | (with_reducible apply RG.rhsPacked)
      | (with_reducible apply RG.congr)
      | (with_reducible apply RG.go)
      | (with_reducible apply RG.goT)
      | (with_reducible apply RG.nest)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite)
      | (with_reducible apply RG.of_good; assumption))
  | (with_reducible apply dispatch_RGL; first
      | (with_reducible apply RGL.gnSpecDoms)
      | (with_reducible apply RGL.gnModelDoms)
      | (with_reducible apply RGL.gnFieldIdx)
      | (with_reducible apply RGL.gnFieldIdxAt)
      | (with_reducible apply RGL.gnCtorIdxAt)
      | (with_reducible apply RGL.gnIdxBsAt)
      | (with_reducible apply RGL.gnIdxBsAtMD)
      | (with_reducible apply RGL.gnIdxBsAtM)
      | (with_reducible apply RGL.vars)
      | (with_reducible apply RGL.nil)
      | (with_reducible apply RGL.cons)
      | (with_reducible apply RGL.append)
      | (with_reducible apply RGL.take)
      | (with_reducible apply RGL.args)
      | (with_reducible apply RGL.liftAll)
      | (with_reducible apply RGL.lifts)
      | (with_reducible apply RGL.liftT)
      | (with_reducible apply RGL.set)
      | (with_reducible apply RGL.fieldIdxAt)
      | (with_reducible apply RGL.fieldIdx)
      | (with_reducible apply RGL.mc)
      | (with_reducible apply RGL.tele; assumption)
      | (with_reducible apply RGL.telem)
      | (with_reducible apply RGL.idx)
      | (with_reducible apply RGL.pinsD)
      | (with_reducible apply RGL.pins)
      | (with_reducible apply RGL.idxBs)
      | (with_reducible apply RGL.doms)
      | (with_reducible apply RGL.mapG; assumption)
      | (with_reducible refine RGL.mapR ?_ ?_; rotate_left; intro _ _ _)
      | (with_reducible refine RGL.map ?_ ?_; rotate_left; intro _ _)
      | (with_reducible refine RGL.filterMap ?_ ?_; rotate_left; intro _ _)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite)
      | (with_reducible apply RGL.of_good; assumption))
  | (with_reducible apply dispatch_ORG; first
      | (with_reducible apply ORG.none)
      | (with_reducible apply ORG.some)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite))
  | (with_reducible apply dispatch_MRel; first
      | (with_reducible refine MRel.filterMap ?_ ?_; rotate_left; intro _ _)
      | (with_reducible apply MRel.map))
  | (with_reducible apply dispatch_OMRel; first
      | (with_reducible apply OMRel.none)
      | (with_reducible apply OMRel.some)
      | (with_reducible apply rel_cond)
      | (with_reducible apply rel_ite))
  | ((with_reducible apply dispatch_KeyGood); first
      | (with_reducible apply goodRecD; assumption)
      | exact ‹KeyScope.Pre _› _ (by decide)
      | exact And.left ‹_›)
  | ((with_reducible apply dispatch_MemGood); first
      | (exact ‹∀ t, (List.getD _ t default).Good _› _))
  | (with_reducible apply FORG.none)
  | (with_reducible apply rel_cond)
  | (with_reducible apply rel_ite)
  | (with_reducible refine ⟨?_, ?_⟩)
  | (with_reducible apply eq_of_RG; assumption)
  | (with_reducible apply eq_of_RGL; assumption)
  | (simp only [Mem.mapKeys_tag, Mem.mapKeys_real?, Mem.mapKeys_j, Mem.mapKeys_nIdx, Mem.mapKeys_lv,
      Mem.mapKeys_pins_length, ACtor.mapKeys_mem, ACtor.mapKeys_kinds, ACtor.mapKeys_teles, ACtor.mapKeys_nF,
      ACtor.mapKeys_clv, ACtor.mapKeys_J, ACtor.mapKeys_jIn, ACtor.mapKeys_cname, Group.mapKeys_tags,
      Group.mapKeys_lv, Group.mapKeys_nPI, Group.mapKeys_large, getD_map_default Mem.mapKeys_default,
      getD_map_default IndRecRec.mapKeys_default, IndRecRec.mapKeys_cv, ConstantVal.mapKeys_name,
      piBinders_mapBinders', mapBinders_getD, gnIhPos_mapKeys, gnNIhOf_mapKeys])
  | (split <;> (rename_i h; try simp only [h]))))

end Ix.Kernel.Frontend.InModel
