module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the uniform installer: the class reading (`BlockRenCls`)

The recursor stage's class reading (`checkBlockClasses`,
`IxCK/Kernel/Inductives/GenRec.lean`) at a renamed block: the recursors'
prefix read (`classRead`), the class keys (`classKeyOf`), the majors
(`targetMajorOf`, `targetMajorPins`), Lean's auxiliary list
(`computeAuxClasses`) and its comparison (`checkAuxClassesMatch`) all commute
with the renaming, with good results.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

namespace RenCls

/-! ## Generic list helpers -/

theorem getD_map_default (l : List (Expr md)) (i : Nat) :
    (l.map (Expr.mapKeys f)).getD i default = (l.getD i default).mapKeys f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem mapM_map_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α α' β : Type} {h : α → m β}
    {h' : α' → m β} {ga : α → α'} (hh : ∀ a, h' (ga a) = h a) :
    ∀ l : List α, (l.map ga).mapM h' = l.mapM h
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, hh a, mapM_map_eq hh l]

theorem option_mapM_map {α α' β β' : Type} {A : α → Prop} {h : α → Option β}
    {h' : α' → Option β'} {ga : α → α'} {g : β → β'} (hh : ∀ a, A a → h' (ga a) = (h a).map g) :
    ∀ l : List α, (∀ a ∈ l, A a) → (l.map ga).mapM h' = (l.mapM h).map (List.map g)
  | [], _ => rfl
  | a :: l, hl => by
    simp only [List.map_cons, List.mapM_cons, hh a (hl a List.mem_cons_self),
      option_mapM_map hh l (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    cases h a <;> cases l.mapM h <;> rfl

theorem option_mapM_good {α β : Type} {A : α → Prop} {G : β → Prop} {h : α → Option β}
    (hh : ∀ a b, A a → h a = some b → G b) :
    ∀ (l : List α) {r : List β}, (∀ a ∈ l, A a) → l.mapM h = some r → ∀ b ∈ r, G b
  | [], r, _, hr => by
    simp only [List.mapM_nil] at hr
    cases hr
    intro b hb
    cases hb
  | a :: l, r, hl, hr => by
    simp only [List.mapM_cons] at hr
    cases ha : h a with
    | none => rw [ha] at hr; exact nomatch hr
    | some b =>
      cases hl' : l.mapM h with
      | none => rw [ha, hl'] at hr; exact nomatch hr
      | some bs =>
        rw [ha, hl'] at hr
        obtain rfl : b :: bs = r := Option.some.inj hr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hh a x (hl a List.mem_cons_self) ha
        · exact option_mapM_good hh l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hl' x hx

theorem filterMap_map_eq {α α' β β' : Type} {A : α → Prop} {h : α → Option β}
    {h' : α' → Option β'} {ga : α → α'} {g : β → β'} (hh : ∀ a, A a → h' (ga a) = (h a).map g) :
    ∀ l : List α, (∀ a ∈ l, A a) → (l.map ga).filterMap h' = (l.filterMap h).map g
  | [], _ => rfl
  | a :: l, hl => by
    have ih := filterMap_map_eq hh l (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.filterMap_cons, hh a (hl a List.mem_cons_self)]
    cases h a <;> simp [ih]

theorem any_map_eq {α α' : Type} {g : α → α'} {p : α → Bool} {q : α' → Bool} :
    ∀ (l : List α), (∀ x ∈ l, q (g x) = p x) → (l.map g).any q = l.any p
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.any_cons, h a List.mem_cons_self,
      any_map_eq l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem all_map_eq {α α' : Type} {g : α → α'} {p : α → Bool} {q : α' → Bool} :
    ∀ (l : List α), (∀ x ∈ l, q (g x) = p x) → (l.map g).all q = l.all p
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.all_cons, h a List.mem_cons_self,
      all_map_eq l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem simE_mapM {α α' β β' : Type} {A : α → Prop} {G : β → Prop} {g : β → β'} {ga : α → α'}
    {h : α → CheckM md β} {h' : α' → CheckM md' β'}
    (hh : ∀ a, A a → SimE G g (h a) (h' (ga a))) :
    ∀ l : List α, (∀ a ∈ l, A a) →
      SimE (fun r => ∀ b ∈ r, G b) (List.map g) (l.mapM h) ((l.map ga).mapM h')
  | [], _ => by
    simp only [List.map_nil, List.mapM_nil]
    exact SimE.pure' (fun _ hb => nomatch hb) rfl
  | a :: l, hl => by
    simp only [List.map_cons, List.mapM_cons]
    refine SimE.bind (hh a (hl a List.mem_cons_self)) (fun b hb => ?_)
    refine SimE.bind (simE_mapM hh l (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
      (fun bs hbs => ?_)
    exact SimE.pure' (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hb) (hbs x)) rfl

theorem unwrapOr_some' {α : Type} (a : α) (e : CheckError md) :
    (unwrapOr (m := CheckM md) (some a) e) = pure a := rfl

theorem unwrapOr_none' {α : Type} (e : CheckError md) :
    (unwrapOr (m := CheckM md) (none : Option α) e) = throw e := rfl

theorem any_mentionsAnyConstMemo_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) {l : List (Expr md)} (hl : Expr.GoodList P l) :
    (l.map (Expr.mapKeys f)).any (fun x => x.mentionsAnyConstMemo (names.map (Key.map f))) =
      l.any (fun x => x.mentionsAnyConstMemo names) :=
  any_map_eq l fun x hx => Expr.mentionsAnyConstMemo_map hf hn (hl x hx)

theorem any_nestOccMemo_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) {l : List (Expr md)} (hl : Expr.GoodList P l) (lo hi : Nat) :
    (l.map (Expr.mapKeys f)).any (fun x => x.nestOccMemo (names.map (Key.map f)) lo hi) =
      l.any (fun x => x.nestOccMemo names lo hi) :=
  any_map_eq l fun x hx => Expr.nestOccMemo_map hf hn lo hi (hl x hx)

end RenCls

open RenCls

/-! ## The recursors' prefix read (`classRead`) -/

namespace RenCls

/-- One inductive hypothesis read off a minor premise's field (`classReadMinor`'s selector). -/
def ihSel (nP : Nat) (motPos : List Nat) (d : Nat) (x : Expr md) : Option (Nat × Nat) :=
  match x.fvarTypeD.piResult.getAppFn with
  | .fvar p' _ =>
    match classOfMotiveVar nP motPos p' with
    | some t =>
      match x.fvarTypeD.piResult.getAppArgs.getLast? with
      | some a =>
        match a.getAppFn with
        | .fvar j _ => if d ≤ j then some (j - d, t) else none
        | _ => none
      | none => none
    | none => none
  | _ => none

theorem classReadMinor_eq (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    classReadMinor nP motPos d dom = (do
      let n := dom.piBinders.1.length
      let (fvs, concl) ← openPisAtFvars n dom d
      let .fvar p _ := concl.getAppFn | none
      let c ← classOfMotiveVar nP motPos p
      let .const C _ := (← concl.getAppArgs.getLast?).getAppFn | none
      let ihs := (List.range fvs.length).filterMap fun q => ihSel nP motPos d (fvs.getD q default)
      pure (.minor c C ihs)) := rfl

/-- The slot read off one prefix binder (`classReadSlots`'s step). -/
def slotOf (nPc : Key md → Nat) (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    Option (ClassSlot md) :=
  match dom.piResult with
  | .sort _ => do
    let (bs, _) := dom.piBinders
    let (mdom, _) ← bs.getLast?
    let .const I us := mdom.getAppFn | none
    pure (ClassSlot.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)
  | _ => classReadMinor nP motPos d dom

/-- The motive positions after a slot. -/
def motNext (nP d : Nat) (motPos : List Nat) : ClassSlot md → List Nat
  | .motive _ => motPos ++ [d - nP]
  | .minor .. => motPos

theorem classReadSlots_succ (nPc : Key md → Nat) (nP n : Nat) (motPos : List Nat) (d : Nat)
    (dom body : Expr md) (bm : BinderMeta) :
    classReadSlots nPc nP (n + 1) motPos d (.forallE dom body bm) = (do
      let slot ← slotOf nPc nP motPos d dom
      let motPos' := motNext nP d motPos slot
      let rest ← classReadSlots nPc nP n motPos' (d + 1) (body.instantiate1 (.fvar d dom))
      pure (slot :: rest)) := by
  simp only [classReadSlots]
  unfold slotOf
  cases dom.piResult with
  | sort u =>
    generalize dom.piBinders = q
    obtain ⟨bs, r⟩ := q
    try dsimp only
    cases bs.getLast? with
    | none => rfl
    | some x =>
      obtain ⟨mdom, bm⟩ := x
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases mdom.getAppFn <;> rfl
  | _ =>
    cases classReadMinor nP motPos d dom with
    | none => rfl
    | some s => cases s <;> rfl

/-- The motive positions of a slot list. -/
def motPosOf (slots : List (ClassSlot md)) : List Nat :=
  (List.range slots.length).filter fun s =>
    match slots[s]? with | some (.motive _) => true | _ => false

theorem classRead_cons (nP : Nat) (nPc : Key md → Nat) (rc0 : RecShape md)
    (rest : List (RecShape md)) :
    classRead nP nPc (rc0 :: rest) = (do
      let rc0 ← (rc0 :: rest).head?
      if rc0.rP < nP then none
      let (_, body) ← openPisAtFvars nP rc0.cvR.type 0
      let slots ← classReadSlots nPc nP (rc0.rP - nP) [] nP body
      let motPos := motPosOf slots
      let recCls ← (rc0 :: rest).mapM (classReadRecCls nP motPos)
      pure ⟨slots, recCls⟩) := rfl

theorem ihSel_map (nP : Nat) (motPos : List Nat) (d : Nat) (x : Expr md) :
    ihSel nP motPos d (x.mapKeys f) = ihSel nP motPos d x := by
  unfold ihSel
  simp only [← Expr.mapKeys_fvarTypeD, ← Expr.mapKeys_piResult, Expr.getAppArgs_mapKeys,
    List.getLast?_map, ← Expr.mapKeys_getAppFn]
  generalize x.fvarTypeD.piResult = t
  cases t.getAppFn with
  | fvar p' _ =>
    simp only [Expr.mapKeys]
    cases classOfMotiveVar nP motPos p' with
    | none => rfl
    | some c =>
      simp only
      cases t.getAppArgs.getLast? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, ← Expr.mapKeys_getAppFn]
        cases a.getAppFn <;> rfl
  | _ => rfl

theorem classReadMinor_map (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    classReadMinor nP motPos d (dom.mapKeys f) =
      (classReadMinor nP motPos d dom).map (ClassSlot.mapKeys f) := by
  rw [classReadMinor_eq, classReadMinor_eq]
  simp only [Expr.piBinders_mapKeys, Expr.mapTele, Expr.mapBinders, List.length_map,
    openPisAtFvars_mapKeys]
  cases openPisAtFvars dom.piBinders.1.length dom d with
  | none => rfl
  | some q =>
    obtain ⟨fvs, concl⟩ := q
    simp only [Option.map_some, Expr.mapDoms, Option.bind_eq_bind, Option.bind_some,
      List.length_map, ← Expr.mapKeys_getAppFn]
    cases concl.getAppFn with
    | fvar p _ =>
      simp only [Expr.mapKeys]
      cases classOfMotiveVar nP motPos p with
      | none => rfl
      | some c =>
        simp only [Option.bind_some, Expr.getAppArgs_mapKeys, List.getLast?_map]
        cases concl.getAppArgs.getLast? with
        | none => rfl
        | some a =>
          simp only [Option.map_some, Option.bind_some, ← Expr.mapKeys_getAppFn]
          cases a.getAppFn with
          | const C _ =>
            simp only [Expr.mapKeys, getD_map_default, ihSel_map]
            rfl
          | _ => rfl
    | _ => rfl

theorem classReadMinor_good {nP : Nat} {motPos : List Nat} {d : Nat} {dom : Expr md}
    (hd : dom.Good P) {s : ClassSlot md} (h : classReadMinor nP motPos d dom = some s) :
    s.Good P := by
  rw [classReadMinor_eq] at h
  simp only at h
  cases h₁ : openPisAtFvars dom.piBinders.1.length dom d with
  | none => rw [h₁] at h; exact nomatch h
  | some q =>
    obtain ⟨fvs, concl⟩ := q
    obtain ⟨_, hc⟩ := Expr.openPisAtFvars_good hd h₁
    rw [h₁] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i p _ _
      cases hcm : classOfMotiveVar nP motPos p with
      | none => rw [hcm] at h; exact nomatch h
      | some c =>
        rw [hcm] at h
        simp only [Option.bind_some] at h
        cases hl : concl.getAppArgs.getLast? with
        | none => rw [hl] at h; exact nomatch h
        | some a =>
          rw [hl] at h
          simp only [Option.bind_some] at h
          have ha : a.Good P := hc.getAppArgs a (List.mem_of_getLast? hl)
          split at h
          · rename_i C _ hC
            cases h
            have hg := ha.getAppFn
            rw [hC] at hg
            exact hg
          · exact nomatch h
    · exact nomatch h

theorem slotOf_map {nPc : Key md → Nat} {nPc' : Key md' → Nat}
    (hnPc : ∀ I : Key md, I.Good P → nPc' (I.map f) = nPc I) (nP : Nat) (motPos : List Nat)
    (d : Nat) {dom : Expr md} (hd : dom.Good P) :
    slotOf nPc' nP motPos d (dom.mapKeys f) =
      (slotOf nPc nP motPos d dom).map (ClassSlot.mapKeys f) := by
  unfold slotOf
  rw [← Expr.mapKeys_piResult]
  cases dom.piResult with
  | sort u =>
    simp only [Expr.mapKeys]
    rw [Expr.piBinders_mapKeys]
    have hbs := (Expr.piBinders_good hd).1
    generalize dom.piBinders = q at hbs ⊢
    obtain ⟨bs, r⟩ := q
    simp only [Expr.mapTele, Expr.mapBinders, List.getLast?_map]
    cases hl : bs.getLast? with
    | none => rfl
    | some b =>
      obtain ⟨mdom, bm⟩ := b
      have hm : mdom.Good P := hbs _ (List.mem_of_getLast? hl)
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← Expr.mapKeys_getAppFn]
      have hg := hm.getAppFn
      cases hfn : mdom.getAppFn with
      | const I us =>
        rw [hfn] at hg
        simp only [Expr.mapKeys, Expr.getAppArgs_mapKeys, ← List.map_take, hnPc I hg]
        rfl
      | _ => rfl
  | _ => simp only [Expr.mapKeys]; exact classReadMinor_map nP motPos d dom

theorem slotOf_good {nPc : Key md → Nat} {nP : Nat} {motPos : List Nat} {d : Nat}
    {dom : Expr md} (hd : dom.Good P) {s : ClassSlot md}
    (h : slotOf nPc nP motPos d dom = some s) : s.Good P := by
  unfold slotOf at h
  split at h
  · have hbs := (Expr.piBinders_good hd).1
    generalize dom.piBinders = q at hbs h
    obtain ⟨bs, r⟩ := q
    simp only [Option.bind_eq_bind] at h
    cases hl : bs.getLast? with
    | none => rw [hl] at h; exact nomatch h
    | some b =>
      obtain ⟨mdom, bm⟩ := b
      have hm : mdom.Good P := hbs _ (List.mem_of_getLast? hl)
      rw [hl] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i I us hI
        cases h
        have hg := hm.getAppFn
        rw [hI] at hg
        exact ⟨hg, hm.getAppArgs.take _⟩
      · exact nomatch h
  · exact classReadMinor_good hd h

theorem motNext_map (nP d : Nat) (motPos : List Nat) (s : ClassSlot md) :
    motNext nP d motPos (s.mapKeys f) = motNext nP d motPos s := by
  cases s <;> rfl

theorem classReadSlots_map {nPc : Key md → Nat} {nPc' : Key md' → Nat}
    (hnPc : ∀ I : Key md, I.Good P → nPc' (I.map f) = nPc I) (nP : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) {e : Expr md}, e.Good P →
      classReadSlots nPc' nP n motPos d (e.mapKeys f) =
        (classReadSlots nPc nP n motPos d e).map (List.map (ClassSlot.mapKeys f))
  | 0, _, _, _, _ => rfl
  | n + 1, motPos, d, e, he => by
    cases e with
    | forallE dom body bm =>
      simp only [Expr.mapKeys]
      rw [classReadSlots_succ, classReadSlots_succ, slotOf_map hnPc nP motPos d he.1]
      cases slotOf nPc nP motPos d dom with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, motNext_map]
        have hfv : (Expr.fvar d (dom.mapKeys f) : Expr md') = (Expr.fvar d dom).mapKeys f := rfl
        rw [hfv, ← Expr.mapKeys_instantiate1,
          classReadSlots_map hnPc nP n _ (d + 1)
            (he.2.instantiate1 (show (Expr.fvar d dom : Expr md).Good P from he.1) 0)]
        cases classReadSlots nPc nP n (motNext nP d motPos s) (d + 1)
          (body.instantiate1 (.fvar d dom)) <;> rfl
    | _ => rfl

theorem classReadSlots_good {nPc : Key md → Nat} (nP : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) {e : Expr md}, e.Good P →
      ∀ {slots : List (ClassSlot md)}, classReadSlots nPc nP n motPos d e = some slots →
        ∀ s ∈ slots, s.Good P
  | 0, _, _, _, _, slots, h => by
    simp only [classReadSlots] at h
    cases h
    intro s hs
    cases hs
  | n + 1, motPos, d, e, he, slots, h => by
    cases e with
    | forallE dom body bm =>
      rw [classReadSlots_succ] at h
      simp only [Option.bind_eq_bind] at h
      cases hs : slotOf nPc nP motPos d dom with
      | none => rw [hs] at h; exact nomatch h
      | some s =>
        rw [hs] at h
        simp only [Option.bind_some] at h
        have hsg := slotOf_good he.1 hs
        cases hr : classReadSlots nPc nP n (motNext nP d motPos s) (d + 1)
            (body.instantiate1 (.fvar d dom)) with
        | none => rw [hr] at h; exact nomatch h
        | some rest =>
          rw [hr] at h
          obtain rfl : s :: rest = slots := Option.some.inj h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hsg
          · exact classReadSlots_good nP n _ (d + 1)
              (he.2.instantiate1 (show (Expr.fvar d dom : Expr md).Good P from he.1) 0) hr x hx
    | _ => exact nomatch h

theorem motPosOf_map (slots : List (ClassSlot md)) :
    motPosOf (slots.map (ClassSlot.mapKeys f)) = motPosOf slots := by
  unfold motPosOf
  simp only [List.length_map]
  apply List.filter_congr
  intro s _
  simp only [List.getElem?_map]
  cases slots[s]? with
  | none => rfl
  | some x => cases x <;> rfl

theorem classReadRecCls_map (nP : Nat) (motPos : List Nat) (rc : RecShape md) :
    classReadRecCls nP motPos (rc.mapKeys f) = classReadRecCls nP motPos rc := by
  unfold classReadRecCls
  simp only [RecShape.mapKeys_mI, RecShape.mapKeys_cvR, ConstantVal.mapKeys_type,
    openPisAtFvars_mapKeys]
  cases openPisAtFvars (rc.mI + 1) rc.cvR.type 0 with
  | none => rfl
  | some q =>
    obtain ⟨_, concl⟩ := q
    simp only [Option.map_some, Expr.mapDoms, Option.bind_eq_bind, Option.bind_some,
      ← Expr.mapKeys_getAppFn]
    cases concl.getAppFn <;> rfl

end RenCls

theorem ClassRead.classes_mapKeys (r : ClassRead md) :
    (r.mapKeys f).classes = r.classes.map (ClassKey.mapKeys f) := by
  obtain ⟨slots, rc⟩ := r
  simp only [ClassRead.classes, ClassRead.mapKeys]
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | motive k => simp only [List.map_cons, List.filterMap_cons, ih]; rfl
    | minor c C ihs => simp only [List.map_cons, List.filterMap_cons, ih]; rfl

theorem ClassRead.Good.classes {r : ClassRead md} (h : r.Good P) : ∀ k ∈ r.classes, k.Good P := by
  intro k hk
  simp only [ClassRead.classes, List.mem_filterMap] at hk
  obtain ⟨s, hs, hsk⟩ := hk
  cases s with
  | motive k' => cases hsk; exact h _ hs
  | minor => cases hsk

/-- **The recursors' prefix read at a renamed family** (`nPc` read at renamed keys as at the
originals). -/
theorem classRead_map {nPc : Key md → Nat} {nPc' : Key md' → Nat}
    (hnPc : ∀ I : Key md, I.Good P → nPc' (I.map f) = nPc I) (nP : Nat)
    {recs : List (RecShape md)} (hr : ∀ rc ∈ recs, rc.Good P) :
    classRead nP nPc' (recs.map (RecShape.mapKeys f)) =
      (classRead nP nPc recs).map (ClassRead.mapKeys f) := by
  cases recs with
  | nil => rfl
  | cons rc0 rest =>
    rw [List.map_cons, classRead_cons, classRead_cons]
    simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, RecShape.mapKeys_rP]
    by_cases hlt : rc0.rP < nP
    · simp only [hlt, ↓reduceIte]
      rfl
    · simp only [hlt, ↓reduceIte, RecShape.mapKeys_cvR, ConstantVal.mapKeys_type,
        openPisAtFvars_mapKeys]
      cases h₁ : openPisAtFvars nP rc0.cvR.type 0 with
      | none => rfl
      | some q =>
        obtain ⟨_, body⟩ := q
        have hb := (Expr.openPisAtFvars_good (hr rc0 List.mem_cons_self).1.2 h₁).2
        simp only [Option.map_some, Expr.mapDoms, Option.bind_some,
          classReadSlots_map hnPc nP _ _ _ hb]
        cases classReadSlots nPc nP (rc0.rP - nP) [] nP body with
        | none => rfl
        | some slots =>
          simp only [Option.map_some, Option.bind_some, motPosOf_map]
          rw [← List.map_cons, mapM_map_eq (classReadRecCls_map nP (motPosOf slots))]
          cases (rc0 :: rest).mapM (classReadRecCls nP (motPosOf slots)) <;> rfl

theorem classRead_good {nPc : Key md → Nat} {nP : Nat} {recs : List (RecShape md)}
    (hr : ∀ rc ∈ recs, rc.Good P) {rd : ClassRead md} (h : classRead nP nPc recs = some rd) :
    rd.Good P := by
  cases recs with
  | nil => exact nomatch h
  | cons rc0 rest =>
    rw [classRead_cons] at h
    simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some] at h
    by_cases hlt : rc0.rP < nP
    · simp only [hlt, ↓reduceIte] at h
      exact nomatch h
    · simp only [hlt, ↓reduceIte] at h
      cases h₁ : openPisAtFvars nP rc0.cvR.type 0 with
      | none => rw [h₁] at h; exact nomatch h
      | some q =>
        obtain ⟨_, body⟩ := q
        have hb := (Expr.openPisAtFvars_good (hr rc0 List.mem_cons_self).1.2 h₁).2
        rw [h₁] at h
        simp only [Option.bind_some] at h
        cases hs : classReadSlots nPc nP (rc0.rP - nP) [] nP body with
        | none => rw [hs] at h; exact nomatch h
        | some slots =>
          rw [hs] at h
          simp only [Option.bind_some] at h
          cases hc : (rc0 :: rest).mapM (classReadRecCls nP (motPosOf slots)) with
          | none => rw [hc] at h; exact nomatch h
          | some recCls =>
            rw [hc] at h
            obtain rfl : (⟨slots, recCls⟩ : ClassRead md) = rd := Option.some.inj h
            exact classReadSlots_good nP _ _ _ hb hs

theorem classNPcOf_map {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {p : BlockShape md} (hp : p.Good P) {I : Key md} (hI : I.Good P) :
    classNPcOf (p.mapKeys f) (mkFEnv env') (I.map f) = classNPcOf p (mkFEnv env) I := by
  unfold classNPcOf
  rw [BlockShape.mapKeys_memberNames, contains_map_ren hE.inj hp.memberNames hI,
    mkFEnv_find?_fun, mkFEnv_find?_fun, hE.find I hI]
  cases env.find? I with
  | none => rfl
  | some c => cases c <;> rfl

/-! ## The class keys (`classKeyOf`) -/

theorem targetCanonParams_map (params : List (Expr md)) (e : Expr md) :
    targetCanonParams (params.map (Expr.mapKeys f)) (e.mapKeys f) =
      (targetCanonParams params e).mapKeys f := by
  unfold targetCanonParams
  apply Expr.replaceFVarsMemo_map
  intro i
  simp only [List.length_map, List.getElem?_map]
  by_cases h : i < params.length
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Option.map_none]

theorem targetCanonParams_good {params : List (Expr md)} (hps : Expr.GoodList P params)
    {e : Expr md} (he : e.Good P) : (targetCanonParams params e).Good P := by
  unfold targetCanonParams
  refine Expr.replaceFVarsMemo_good (fun i r h => ?_) he
  split at h
  · exact GoodList.getElem? hps h
  · exact nomatch h

theorem classKeyCanon_map (params : List (Expr md)) (k : ClassKey md) :
    classKeyCanon (params.map (Expr.mapKeys f)) (k.mapKeys f) =
      (classKeyCanon params k).mapKeys f := by
  simp only [classKeyCanon, ClassKey.mapKeys, List.map_map, Function.comp_def,
    targetCanonParams_map]

theorem classKeyCanon_good {params : List (Expr md)} (hps : Expr.GoodList P params)
    {k : ClassKey md} (hk : k.Good P) : (classKeyCanon params k).Good P := by
  refine ⟨hk.1, fun x hx => ?_⟩
  simp only [classKeyCanon, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact targetCanonParams_good hps (hk.2 y hy)

/-- **One class key at a renamed key**. -/
theorem classKeyOf_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (nP : Nat) {params : List (Expr md)}
    (hps : Expr.GoodList P params) {k : ClassKey md} (hk : k.Good P) :
    SimE (ClassKey.Good P) (ClassKey.mapKeys f) (classKeyOf ops env nP params k)
      (classKeyOf ops' env' nP (params.map (Expr.mapKeys f)) (k.mapKeys f)) := by
  unfold classKeyOf
  rw [classKeyCanon_map]
  have hkc := classKeyCanon_good hps hk
  generalize classKeyCanon params k = k₀ at hkc ⊢
  simp only [ClassKey.mapKeys_ds, List.all_map, Function.comp_def, Expr.bvarB_mapKeys,
    Expr.fvarB_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (simE_mapM (fun a ha => hops.annotate hE nP a ha) k₀.ds hkc.2)
    (fun ds hds => ?_)
  exact SimE.pure' ⟨hkc.1, hds⟩ rfl

/-! ## The majors (`targetMajorOf`, `targetMajorPins`) -/

namespace RenCls

theorem nestCtorEntry_map (hf : InjOn f P) {C : Key md} (hC : C.Good P) {c : ConstantInfo md}
    (hc : c.Good P) :
    nestCtorEntry (C.map f) (c.mapKeys f) =
      (nestCtorEntry C c).map (fun x => (x.1.mapKeys f, x.2)) := by
  cases c with
  | ctorInfo cv nPc nF =>
    simp only [ConstantInfo.mapKeys, nestCtorEntry, ConstantVal.mapKeys_type, Expr.stripPis_mapKeys]
    cases hs : cv.type.stripPis (nPc + nF) with
    | none => rfl
    | some q =>
      obtain ⟨bs, body⟩ := q
      have hb := (Expr.stripPis_good hc.2 hs).2
      simp only [Option.map_some, Expr.mapTele, ← Expr.mapKeys_getAppFn]
      have hg := hb.getAppFn
      cases hfn : body.getAppFn with
      | const n us =>
        rw [hfn] at hg
        simp only [Expr.mapKeys, Key.map_beq hf hg hC]
        cases (n == C) <;> rfl
      | _ => rfl
  | _ => rfl

theorem nestCtorEntry_good {C : Key md} {c : ConstantInfo md} (hc : c.Good P)
    {x : ConstantVal md × Nat × Nat} (h : nestCtorEntry C c = some x) : x.1.Good P := by
  cases c with
  | ctorInfo cv nPc nF =>
    simp only [nestCtorEntry] at h
    split at h
    · split at h
      · split at h
        · cases h; exact hc
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  | _ => exact nomatch h

end RenCls

theorem targetCtorsOf_map {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {I : Key md} (hI : I.Good P) :
    targetCtorsOf (mkFEnv env') (I.map f) =
      (targetCtorsOf (mkFEnv env) I).map (fun x => (x.1, ctorsMap f x.2)) := by
  unfold targetCtorsOf
  rw [mkFEnv_find?_fun, mkFEnv_find?_fun, hE.find I hI]
  cases hc : env.find? I with
  | none => rfl
  | some c =>
    cases c with
    | indInfo v caps =>
      have hvc : v.Good P ∧ caps.Good P := hE.good I _ hI hc
      have hfm : (caps.ctors.map (Key.map f)).mapM
            (fun n => (env'.find? n).bind (nestCtorEntry (I.map f))) =
          (caps.ctors.mapM fun n => (env.find? n).bind (nestCtorEntry I)).map
            (List.map (fun x => (x.1.mapKeys f, x.2))) := by
        refine option_mapM_map (A := fun n => n.Good P) (fun n hn => ?_) caps.ctors hvc.2.2.2
        rw [hE.find n hn]
        cases hcn : env.find? n with
        | none => rfl
        | some c => exact nestCtorEntry_map hE.inj hI (hE.good n c hn hcn)
      simp only [Option.map_some, ConstantInfo.mapKeys, IndCaps.mapKeys, hfm]
      cases caps.ctors.mapM fun n => (env.find? n).bind (nestCtorEntry I) with
      | none => rfl
      | some cs =>
        cases cs with
        | nil => rfl
        | cons x xs =>
          obtain ⟨a, b, c⟩ := x
          simp [ctorsMap, Function.comp_def]
    | _ => rfl

theorem targetCtorsOf_good {env : Env md} (hgood : ∀ (k : Key md) (c : ConstantInfo md),
    k.Good P → env.find? k = some c → c.Good P) {I : Key md} (hI : I.Good P) {n : Nat}
    {cs : List (ConstantVal md × Nat)} (h : targetCtorsOf (mkFEnv env) I = some (n, cs)) :
    CtorsGood P cs := by
  unfold targetCtorsOf at h
  rw [mkFEnv_find?_fun] at h
  cases hfind : env.find? I with
  | none => rw [hfind] at h; exact nomatch h
  | some c =>
    rw [hfind] at h
    cases c with
    | indInfo v caps =>
      have hvc : v.Good P ∧ caps.Good P := hgood I _ hI hfind
      simp only at h
      cases hm : caps.ctors.mapM (fun n => (env.find? n).bind (nestCtorEntry I)) with
      | none => rw [hm] at h; exact nomatch h
      | some cs₀ =>
        rw [hm] at h
        have hall : ∀ x ∈ cs₀, x.1.Good P :=
          option_mapM_good (A := fun n => n.Good P)
            (G := fun x : ConstantVal md × Nat × Nat => x.1.Good P)
            (fun k x hk hkx => by
              cases hck : env.find? k with
              | none => rw [hck] at hkx; exact nomatch hkx
              | some c =>
                rw [hck] at hkx
                exact nestCtorEntry_good (hgood k c hk hck) hkx) caps.ctors hvc.2.2.2 hm
        cases cs₀ with
        | nil =>
          obtain ⟨_, rfl⟩ : caps.nparams = n ∧ [] = cs := by simpa using h
          intro c hc
          cases hc
        | cons x xs =>
          obtain ⟨a, b, c⟩ := x
          obtain ⟨_, rfl⟩ : b = n ∧ ((a, b, c) :: xs).map (fun c => (c.1, c.2.2)) = cs := by
            simpa using h
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          exact hall z hz
    | _ => exact nomatch h

theorem targetOutsideInst_sim {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {I : Key md} (hI : I.Good P) (us : List Level) (ds : List (Expr md)) :
    SimV (targetOutsideInst (m := CheckM md) (mkFEnv env) I us ds)
      (targetOutsideInst (m := CheckM md') (mkFEnv env') (I.map f) us
        (ds.map (Expr.mapKeys f))) := by
  unfold targetOutsideInst
  rw [mkFEnv_find?_fun, mkFEnv_find?_fun, hE.find I hI]
  cases env.find? I with
  | none => exact SimE.throw_bind
  | some c =>
    cases c with
    | indInfo cv caps =>
      simp only [Option.map_some, ConstantInfo.mapKeys, unwrapOr_some', pure_bind,
        ConstantVal.mapKeys_levelParams, ConstantVal.mapKeys_type, Expr.stripPis_mapKeys,
        Option.isSome_map, List.length_map, ← Expr.mapKeys_instantiateLevelParams,
        instPisWith_map]
      refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
      refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
      cases instPisWith ds (cv.type.instantiateLevelParams cv.levelParams us) with
      | none => exact SimE.throw_bind
      | some ty =>
        simp only [Option.map_some, unwrapOr_some', pure_bind, Expr.piBinders_mapKeys,
          Expr.mapTele, Expr.mapBinders, List.length_map]
        cases ty.piBinders.2 <;>
          simp only [Expr.mapKeys, unwrapOr_some', unwrapOr_none', pure_bind] <;>
          first | exact SimE.throw_bind | exact SimE.throw' | exact SimV.pureT _
    | _ => exact SimE.throw_bind

/-- **One major at a renamed block**: a member at its parameters, or a stored outside
container at an auxiliary instantiation. -/
theorem targetMajorOf_sim {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {p : BlockShape md} (hp : p.Good P) {ctorsAs : List (List (ConstantVal md × Nat))}
    (hcs : ∀ cs ∈ ctorsAs, CtorsGood P cs) {pfvs fvs : List (Expr md)}
    (hpf : Expr.GoodList P pfvs) (hfv : Expr.GoodList P fvs) {mty : Expr md} (hm : mty.Good P) :
    SimE (TargetMajor.Good P) (TargetMajor.mapKeys f)
      (targetMajorOf (m := CheckM md) (mkFEnv env) p ctorsAs pfvs fvs mty)
      (targetMajorOf (m := CheckM md') (mkFEnv env') (p.mapKeys f) (ctorsAs.map (ctorsMap f))
        (pfvs.map (Expr.mapKeys f)) (fvs.map (Expr.mapKeys f)) (mty.mapKeys f)) := by
  unfold targetMajorOf
  simp only [Expr.getAppArgs_mapKeys, ← Expr.mapKeys_getAppFn]
  have hargs := hm.getAppArgs
  have hfn := hm.getAppFn
  generalize mty.getAppArgs = args at hargs ⊢
  generalize mty.getAppFn = g at hfn ⊢
  cases g with
  | const I us =>
    have hI : I.Good P := hfn
    simp only [Expr.mapKeys, BlockShape.mapKeys_memberNames,
      findIdx?_beq_map hE.inj hp.memberNames hI]
    cases p.memberNames.findIdx? (· == I) with
    | some t =>
      simp only [BlockShape.mapKeys_members, List.getElem?_map]
      cases hms : p.members[t]? with
      | none => exact SimE.throw_bind
      | some ms =>
        simp only [Option.map_some, unwrapOr_some', pure_bind]
        cases hca : ctorsAs[t]? with
        | none => exact SimE.throw_bind
        | some ca =>
          simp only [Option.map_some, unwrapOr_some', pure_bind, BlockShape.mapKeys_lps,
            BlockShape.mapKeys_nP, ← List.map_take,
            list_beq_mapKeys hE.inj (hargs.take p.nP) (hfv.take p.nP)]
          refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
          exact SimE.pure' ⟨hI, hfv.take _, hcs ca (List.mem_of_getElem? hca), hpf,
            fun _ h => nomatch h⟩ (by simp [TargetMajor.mapKeys])
    | none =>
      simp only [quotName, roleKey, Key.map_beq_role]
      refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
      rw [targetCtorsOf_map hE hI]
      cases htc : targetCtorsOf (mkFEnv env) I with
      | none => exact SimE.throw'
      | some q =>
        obtain ⟨nPc, ctors⟩ := q
        have hctors := targetCtorsOf_good hE.good hI htc
        simp only [Option.map_some, ← List.map_take, List.length_map, List.all_map,
          Function.comp_def, Expr.bvarB_mapKeys, Expr.fvarB_mapKeys, BlockShape.mapKeys_nP,
          BlockShape.mapKeys_memberNames,
          any_nestOccMemo_map hE.inj hp.memberNames (hargs.take nPc)]
        refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
        refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
        refine SimE.bind (targetOutsideInst_sim hE hI us (args.take nPc)) (fun r _ => ?_)
        obtain ⟨nIdx, sI⟩ := r
        simp only [id, BlockShape.mapKeys_resSort]
        refine SimE.bind (SimE.liftFueled _ _) (fun b _ => ?_)
        refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
        exact SimE.pure' ⟨hI, hargs.take _, hctors, hpf, fun _ h => nomatch h⟩
          (by simp [TargetMajor.mapKeys])
  | _ => exact SimE.throw'

theorem targetPinTys_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (d : Nat) :
    ∀ (xs : List (Expr md)), Expr.GoodList P xs →
      SimV (targetPinTys ops env d xs) (targetPinTys ops' env' d (xs.map (Expr.mapKeys f)))
  | [], _ => SimV.pureT ()
  | x :: xs, h => by
    simp only [Expr.goodList_cons] at h
    simp only [List.map_cons, targetPinTys]
    refine SimE.bind (hops.inferType hE d x h.1) (fun _ _ => ?_)
    exact targetPinTys_sim hops hE d xs h.2

theorem targetMajorPins_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (rP : Nat) {M : TargetMajor md} (hM : M.Good P) :
    SimV (targetMajorPins ops env rP M) (targetMajorPins ops' env' rP (M.mapKeys f)) := by
  unfold targetMajorPins
  simp only [TargetMajor.mapKeys_member]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT ())
  simp only [TargetMajor.mapKeys_ds, TargetMajor.mapKeys_ind, TargetMajor.mapKeys_lvls]
  refine SimE.bind (targetPinTys_sim hops hE rP M.ds hM.2.1) (fun _ _ => ?_)
  have hmk : Expr.mkAppN (.const (M.ind.map f) M.lvls) (M.ds.map (Expr.mapKeys f)) =
      (Expr.mkAppN (.const M.ind M.lvls) M.ds).mapKeys f := by
    simp only [Expr.mapKeys_mkAppN, Expr.mapKeys]
  rw [hmk]
  exact SimE.bind (hops.inferType hE rP _
    (Expr.Good.mkAppN (show (Expr.const M.ind M.lvls : Expr md).Good P from hM.1) hM.2.1))
    (fun _ _ => SimV.pureT ())

/-- **The majors of a class list** at renamed keys. -/
theorem classMajors_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P)
    {ctorsAs : List (List (ConstantVal md × Nat))} (hcs : ∀ cs ∈ ctorsAs, CtorsGood P cs)
    {pfvs : List (Expr md)} (hpf : Expr.GoodList P pfvs) :
    ∀ (keys : List (ClassKey md)), (∀ k ∈ keys, k.Good P) →
      SimE (fun Ms => ∀ M ∈ Ms, M.Good P) (List.map (TargetMajor.mapKeys f))
        (classMajors ops (mkFEnv env) p ctorsAs pfvs keys)
        (classMajors ops' (mkFEnv env') (p.mapKeys f) (ctorsAs.map (ctorsMap f))
          (pfvs.map (Expr.mapKeys f)) (keys.map (ClassKey.mapKeys f)))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | k :: keys, hk => by
    have hk0 : k.Good P := hk k List.mem_cons_self
    simp only [List.map_cons, classMajors]
    have hmty : Expr.mkAppN (.const (k.mapKeys f).ind (k.mapKeys f).lvls) (k.mapKeys f).ds =
        (Expr.mkAppN (.const k.ind k.lvls) k.ds).mapKeys f := by
      simp only [Expr.mapKeys_mkAppN, Expr.mapKeys, ClassKey.mapKeys_ind, ClassKey.mapKeys_lvls,
        ClassKey.mapKeys_ds]
    rw [hmty]
    refine SimE.bind (targetMajorOf_sim hE hp hcs hpf hpf
      (Expr.Good.mkAppN (show (Expr.const k.ind k.lvls : Expr md).Good P from hk0.1) hk0.2))
      (fun M hM => ?_)
    rw [mkFEnv_env, mkFEnv_env, BlockShape.mapKeys_nP]
    refine SimE.bind (targetMajorPins_sim hops hE p.nP hM) (fun _ _ => ?_)
    refine SimE.bind (classMajors_sim hops hE hp hcs hpf keys
      (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))) (fun Ms hMs => ?_)
    exact SimE.pure' (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hM) (hMs x)) rfl

/-! ## Lean's auxiliary list (`computeAuxClasses`) -/

section Aux

variable {find? : Key md → Option (ConstantInfo md)} {find' : Key md' → Option (ConstantInfo md')}

theorem auxNestedOcc?_map (hf : InjOn f P)
    (hfind : ∀ k : Key md, k.Good P → find' (k.map f) = (find? k).map (ConstantInfo.mapKeys f))
    {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) {e : Expr md} (he : e.Good P) :
    auxNestedOcc? find' (names.map (Key.map f)) (e.mapKeys f) =
      (auxNestedOcc? find? names e).map
        (fun r => (r.1, r.2.1.map (Expr.mapKeys f), r.2.2.map (Key.map f))) := by
  unfold auxNestedOcc?
  rw [← Expr.mapKeys_getAppFn]
  have hfn := he.getAppFn
  have hargs := he.getAppArgs
  generalize e.getAppFn = g at hfn ⊢
  cases g with
  | const I us =>
    have hI : I.Good P := hfn
    simp only [Expr.mapKeys, contains_map_ren hf hn hI, quotName, roleKey, Key.map_beq_role]
    split
    · rfl
    · rw [hfind I hI]
      cases find? I with
      | none => rfl
      | some c =>
        cases c with
        | indInfo cv caps =>
          simp only [Option.map_some, ConstantInfo.mapKeys, IndCaps.mapKeys,
            Expr.getAppArgs_mapKeys, List.isEmpty_map, List.length_map,
            any_mentionsAnyConstMemo_map hf hn hargs]
          split <;> rfl
        | _ => rfl
  | _ => rfl

theorem auxNestedOcc?_good (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P →
    find? k = some c → c.Good P) {names : List (Key md)} {e : Expr md} (he : e.Good P)
    {us : List Level} {ps : List (Expr md)} {all : List (Key md)}
    (h : auxNestedOcc? find? names e = some (us, ps, all)) :
    Expr.GoodList P ps ∧ ∀ I ∈ all, I.Good P := by
  unfold auxNestedOcc? at h
  have hfn := he.getAppFn
  cases hg : e.getAppFn with
  | const I us' =>
    rw [hg] at h hfn
    have hI : I.Good P := hfn
    simp only at h
    split at h
    · exact nomatch h
    · cases hfi : find? I with
      | none => rw [hfi] at h; exact nomatch h
      | some c =>
        rw [hfi] at h
        cases c with
        | indInfo cv caps =>
          have hvc : cv.Good P ∧ caps.Good P := hgood I _ hI hfi
          simp only at h
          split at h
          · obtain ⟨_, rfl, rfl⟩ : us' = us ∧ e.getAppArgs = ps ∧ caps.all = all := by
              simpa using h
            exact ⟨he.getAppArgs, hvc.2.2.1⟩
          · exact nomatch h
        | _ => exact nomatch h
  | _ => rw [hg] at h; exact nomatch h

theorem auxAddMembers_map (hf : InjOn f P) {ps : List (Expr md)} (hps : Expr.GoodList P ps)
    (us : List Level) :
    ∀ (Is : List (Key md)) (acc : List (AuxClassEntry md)), (∀ I ∈ Is, I.Good P) →
      (∀ a ∈ acc, a.Good P) →
      auxAddMembers (ps.map (Expr.mapKeys f)) us (Is.map (Key.map f))
          (acc.map (AuxClassEntry.mapKeys f)) =
        (auxAddMembers ps us Is acc).map (AuxClassEntry.mapKeys f)
  | [], _, _, _ => rfl
  | I :: Is, acc, hI, hacc => by
    have hent : (⟨I.map f, us, ps.map (Expr.mapKeys f)⟩ : AuxClassEntry md') =
        AuxClassEntry.mapKeys f ⟨I, us, ps⟩ := rfl
    have hentG : (⟨I, us, ps⟩ : AuxClassEntry md).Good P := ⟨hI I List.mem_cons_self, hps⟩
    have hIs : ∀ J ∈ Is, J.Good P := fun J hJ => hI J (List.mem_cons_of_mem _ hJ)
    simp only [List.map_cons, auxAddMembers]
    rw [hent, any_map_eq (p := AuxClassEntry.equiv ⟨I, us, ps⟩) acc
      (fun a ha => AuxClassEntry.equiv_map hf hentG (hacc a ha))]
    split
    · exact auxAddMembers_map hf hps us Is acc hIs hacc
    · have happ : acc.map (AuxClassEntry.mapKeys f) ++ [AuxClassEntry.mapKeys f ⟨I, us, ps⟩] =
          (acc ++ [(⟨I, us, ps⟩ : AuxClassEntry md)]).map (AuxClassEntry.mapKeys f) := by
        simp only [List.map_append, List.map_cons, List.map_nil]
      rw [happ]
      refine auxAddMembers_map hf hps us Is _ hIs (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · exact hacc a ha
      · rw [List.mem_singleton] at ha
        exact ha ▸ hentG

theorem auxAddMembers_good {ps : List (Expr md)} (hps : Expr.GoodList P ps) (us : List Level) :
    ∀ (Is : List (Key md)) (acc : List (AuxClassEntry md)), (∀ I ∈ Is, I.Good P) →
      (∀ a ∈ acc, a.Good P) → ∀ a ∈ auxAddMembers ps us Is acc, a.Good P
  | [], _, _, hacc => hacc
  | I :: Is, acc, hI, hacc => by
    have hentG : (⟨I, us, ps⟩ : AuxClassEntry md).Good P := ⟨hI I List.mem_cons_self, hps⟩
    have hIs : ∀ J ∈ Is, J.Good P := fun J hJ => hI J (List.mem_cons_of_mem _ hJ)
    simp only [auxAddMembers]
    split
    · exact auxAddMembers_good hps us Is acc hIs hacc
    · refine auxAddMembers_good hps us Is _ hIs (fun a ha => ?_)
      rcases List.mem_append.mp ha with ha | ha
      · exact hacc a ha
      · rw [List.mem_singleton] at ha
        exact ha ▸ hentG

theorem auxNestedScan_good (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P →
    find? k = some c → c.Good P) {names : List (Key md)} :
    ∀ (e : Expr md) (o : Option (List (AuxClassEntry md))), e.Good P →
      (∀ acc, o = some acc → ∀ a ∈ acc, a.Good P) →
      ∀ acc, auxNestedScan find? names e o = some acc → ∀ a ∈ acc, a.Good P := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro o he ho
    cases o with
    | none => intro _ h; exact nomatch h
    | some acc =>
      simp only [auxNestedScan]
      split
      · cases hr : auxNestedOcc? find? names (.app g a) with
        | some r =>
          obtain ⟨us, ps, all⟩ := r
          obtain ⟨hps, hall⟩ := auxNestedOcc?_good hgood he hr
          simp only
          split
          · intro acc' h
            obtain rfl : auxAddMembers ps us all acc = acc' := Option.some.inj h
            exact auxAddMembers_good hps us all acc hall (ho acc rfl)
          · intro _ h; exact nomatch h
        | none =>
          simp only
          exact iha _ he.2 (ihg _ he.1 ho)
      · exact ho
  | lam t b _ iht ihb =>
    intro o he ho
    cases o with
    | none => intro _ h; exact nomatch h
    | some acc =>
      simp only [auxNestedScan]
      split
      · exact ihb _ he.2 (iht _ he.1 ho)
      · exact ho
  | forallE t b _ iht ihb =>
    intro o he ho
    cases o with
    | none => intro _ h; exact nomatch h
    | some acc =>
      simp only [auxNestedScan]
      split
      · exact ihb _ he.2 (iht _ he.1 ho)
      · exact ho
  | letE t v b _ iht ihv ihb =>
    intro o he ho
    cases o with
    | none => intro _ h; exact nomatch h
    | some acc =>
      simp only [auxNestedScan]
      split
      · exact ihb _ he.2.2 (ihv _ he.2.1 (iht _ he.1 ho))
      · exact ho
  | proj s i x ih =>
    intro o he ho
    cases o with
    | none => intro _ h; exact nomatch h
    | some acc =>
      simp only [auxNestedScan]
      split
      · exact ih _ he.2 ho
      · exact ho
  | bvar _ | fvar _ _ _ | sort _ | const _ _ | lit _ =>
    intro o _ ho
    cases o with
    | none => intro _ h; exact nomatch h
    | some acc => exact ho

theorem auxNestedScan_map (hf : InjOn f P)
    (hfind : ∀ k : Key md, k.Good P → find' (k.map f) = (find? k).map (ConstantInfo.mapKeys f))
    (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P → find? k = some c → c.Good P)
    {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) :
    ∀ (e : Expr md) (o : Option (List (AuxClassEntry md))), e.Good P →
      (∀ acc, o = some acc → ∀ a ∈ acc, a.Good P) →
      auxNestedScan find' (names.map (Key.map f)) (e.mapKeys f)
          (o.map (List.map (AuxClassEntry.mapKeys f))) =
        (auxNestedScan find? names e o).map (List.map (AuxClassEntry.mapKeys f)) := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro o he ho
    cases o with
    | none => rfl
    | some acc =>
      have hm := Expr.mentionsAnyConstMemo_map hf hn (e := .app g a) he
      have hocc := auxNestedOcc?_map hf hfind hn (e := .app g a) he
      simp only [Expr.mapKeys] at hm hocc
      simp only [Option.map_some, Expr.mapKeys, auxNestedScan, hm, hocc]
      split
      · cases hr : auxNestedOcc? find? names (.app g a) with
        | some r =>
          obtain ⟨us, ps, all⟩ := r
          obtain ⟨hps, hall⟩ := auxNestedOcc?_good hgood he hr
          simp only [Option.map_some, List.all_map, Function.comp_def,
            Expr.looseBVarsBounded_mapKeys]
          split
          · rw [auxAddMembers_map hf hps us all acc hall (ho acc rfl)]
            rfl
          · rfl
        | none =>
          simp only [Option.map_none]
          have h1 := ihg (some acc) he.1 ho
          simp only [Option.map_some] at h1
          rw [h1, iha _ he.2 (auxNestedScan_good hgood g (some acc) he.1 ho)]
      · rfl
  | lam t b bm iht ihb =>
    intro o he ho
    cases o with
    | none => rfl
    | some acc =>
      have hm := Expr.mentionsAnyConstMemo_map hf hn (e := .lam t b default)
        (show (Expr.lam t b default : Expr md).Good P from he)
      simp only [Expr.mapKeys] at hm
      simp only [Option.map_some, Expr.mapKeys, auxNestedScan, hm]
      split
      · have h1 := iht (some acc) he.1 ho
        simp only [Option.map_some] at h1
        rw [h1, ihb _ he.2 (auxNestedScan_good hgood t (some acc) he.1 ho)]
      · rfl
  | forallE t b bm iht ihb =>
    intro o he ho
    cases o with
    | none => rfl
    | some acc =>
      have hm := Expr.mentionsAnyConstMemo_map hf hn (e := .forallE t b default)
        (show (Expr.forallE t b default : Expr md).Good P from he)
      simp only [Expr.mapKeys] at hm
      simp only [Option.map_some, Expr.mapKeys, auxNestedScan, hm]
      split
      · have h1 := iht (some acc) he.1 ho
        simp only [Option.map_some] at h1
        rw [h1, ihb _ he.2 (auxNestedScan_good hgood t (some acc) he.1 ho)]
      · rfl
  | letE t v b lm iht ihv ihb =>
    intro o he ho
    cases o with
    | none => rfl
    | some acc =>
      have hm := Expr.mentionsAnyConstMemo_map hf hn (e := .letE t v b default)
        (show (Expr.letE t v b default : Expr md).Good P from he)
      simp only [Expr.mapKeys] at hm
      simp only [Option.map_some, Expr.mapKeys, auxNestedScan, hm]
      split
      · have h1 := iht (some acc) he.1 ho
        simp only [Option.map_some] at h1
        have ht := auxNestedScan_good (names := names) hgood t (some acc) he.1 ho
        rw [h1, ihv _ he.2.1 ht,
          ihb _ he.2.2 (auxNestedScan_good hgood v _ he.2.1 ht)]
      · rfl
  | proj s i x ih =>
    intro o he ho
    cases o with
    | none => rfl
    | some acc =>
      have hm := Expr.mentionsAnyConstMemo_map hf hn (e := .proj s i x) he
      simp only [Expr.mapKeys] at hm
      simp only [Option.map_some, Expr.mapKeys, auxNestedScan, hm]
      split
      · have h1 := ih (some acc) he.2 ho
        simp only [Option.map_some] at h1
        rw [h1]
      · rfl
  | bvar _ | fvar _ _ _ | sort _ | const _ _ | lit _ =>
    intro o _ _
    cases o <;> rfl

theorem auxNestedScanList_good (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P →
    find? k = some c → c.Good P) {names : List (Key md)} :
    ∀ (es : List (Expr md)) (o : Option (List (AuxClassEntry md))), Expr.GoodList P es →
      (∀ acc, o = some acc → ∀ a ∈ acc, a.Good P) →
      ∀ acc, auxNestedScanList find? names es o = some acc → ∀ a ∈ acc, a.Good P
  | [], _, _, ho => ho
  | x :: xs, o, hes, ho => by
    simp only [Expr.goodList_cons] at hes
    exact auxNestedScanList_good hgood xs _ hes.2 (auxNestedScan_good hgood x o hes.1 ho)

theorem auxNestedScanList_map (hf : InjOn f P)
    (hfind : ∀ k : Key md, k.Good P → find' (k.map f) = (find? k).map (ConstantInfo.mapKeys f))
    (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P → find? k = some c → c.Good P)
    {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) :
    ∀ (es : List (Expr md)) (o : Option (List (AuxClassEntry md))), Expr.GoodList P es →
      (∀ acc, o = some acc → ∀ a ∈ acc, a.Good P) →
      auxNestedScanList find' (names.map (Key.map f)) (es.map (Expr.mapKeys f))
          (o.map (List.map (AuxClassEntry.mapKeys f))) =
        (auxNestedScanList find? names es o).map (List.map (AuxClassEntry.mapKeys f))
  | [], _, _, _ => rfl
  | x :: xs, o, hes, ho => by
    simp only [Expr.goodList_cons] at hes
    simp only [List.map_cons, auxNestedScanList]
    rw [auxNestedScan_map hf hfind hgood hn x o hes.1 ho]
    exact auxNestedScanList_map hf hfind hgood hn xs _ hes.2
      (auxNestedScan_good hgood x o hes.1 ho)

theorem auxEntryCtorBodies_map
    (hfind : ∀ k : Key md, k.Good P → find' (k.map f) = (find? k).map (ConstantInfo.mapKeys f))
    (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P → find? k = some c → c.Good P)
    {e : AuxClassEntry md} (he : e.Good P) :
    auxEntryCtorBodies find' (e.mapKeys f) =
      (auxEntryCtorBodies find? e).map (List.map (Expr.mapKeys f)) := by
  unfold auxEntryCtorBodies
  rw [AuxClassEntry.mapKeys_ind, hfind e.ind he.1]
  cases hc : find? e.ind with
  | none => rfl
  | some c =>
    cases c with
    | indInfo cvI caps =>
      have hvc : cvI.Good P ∧ caps.Good P := hgood _ _ he.1 hc
      simp only [Option.map_some, ConstantInfo.mapKeys, IndCaps.mapKeys]
      refine option_mapM_map (A := fun cn => cn.Good P) (fun cn hcn => ?_) caps.ctors hvc.2.2.2
      simp only [hfind cn hcn]
      cases find? cn with
      | none => rfl
      | some c' =>
        cases c' with
        | ctorInfo cvC _ _ =>
          simp only [Option.map_some, ConstantInfo.mapKeys, ConstantVal.mapKeys_type,
            ConstantVal.mapKeys_levelParams, AuxClassEntry.mapKeys_ds,
            AuxClassEntry.mapKeys_lvls, ← Expr.mapKeys_instantiateLevelParams, instPisWith_map]
        | _ => rfl
    | _ => rfl

theorem auxEntryCtorBodies_good (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P →
    find? k = some c → c.Good P) {e : AuxClassEntry md} (he : e.Good P)
    {bodies : List (Expr md)} (h : auxEntryCtorBodies find? e = some bodies) :
    Expr.GoodList P bodies := by
  unfold auxEntryCtorBodies at h
  cases hc : find? e.ind with
  | none => rw [hc] at h; exact nomatch h
  | some c =>
    rw [hc] at h
    cases c with
    | indInfo cvI caps =>
      have hvc : cvI.Good P ∧ caps.Good P := hgood _ _ he.1 hc
      simp only at h
      refine option_mapM_good (A := fun cn => cn.Good P) (G := Expr.Good P)
        (fun cn b hcn hb => ?_) caps.ctors hvc.2.2.2 h
      cases hcc : find? cn with
      | none => rw [hcc] at hb; exact nomatch hb
      | some c' =>
        rw [hcc] at hb
        cases c' with
        | ctorInfo cvC _ _ =>
          have hcv : cvC.Good P := hgood _ _ hcn hcc
          exact instPisWith_good he.2 (hcv.2.instantiateLevelParams _ _) hb
        | _ => exact nomatch hb
    | _ => exact nomatch h

theorem auxNestedWalk_good (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P →
    find? k = some c → c.Good P) {names : List (Key md)} :
    ∀ (fuel i : Nat) (acc : List (AuxClassEntry md)), (∀ a ∈ acc, a.Good P) →
      ∀ r, auxNestedWalk find? names fuel i acc = some r → ∀ a ∈ r, a.Good P
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, i, acc, hacc, r, h => by
    simp only [auxNestedWalk] at h
    cases hai : acc[i]? with
    | none =>
      rw [hai] at h
      obtain rfl : acc = r := by simpa using h
      exact hacc
    | some e =>
      rw [hai] at h
      simp only at h
      have he := hacc e (List.mem_of_getElem? hai)
      cases hb : auxEntryCtorBodies find? e with
      | none => rw [hb] at h; exact nomatch h
      | some bodies =>
        rw [hb] at h
        simp only at h
        have hbg := auxEntryCtorBodies_good hgood he hb
        cases hs : auxNestedScanList find? names bodies (some acc) with
        | none => rw [hs] at h; exact nomatch h
        | some acc' =>
          rw [hs] at h
          simp only at h
          exact auxNestedWalk_good hgood fuel (i + 1) acc'
            (auxNestedScanList_good hgood bodies _ hbg
              (fun a0 ha0 => by cases ha0; exact hacc) acc' hs) r h

theorem auxNestedWalk_map (hf : InjOn f P)
    (hfind : ∀ k : Key md, k.Good P → find' (k.map f) = (find? k).map (ConstantInfo.mapKeys f))
    (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P → find? k = some c → c.Good P)
    {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) :
    ∀ (fuel i : Nat) (acc : List (AuxClassEntry md)), (∀ a ∈ acc, a.Good P) →
      auxNestedWalk find' (names.map (Key.map f)) fuel i (acc.map (AuxClassEntry.mapKeys f)) =
        (auxNestedWalk find? names fuel i acc).map (List.map (AuxClassEntry.mapKeys f))
  | 0, _, _, _ => rfl
  | fuel + 1, i, acc, hacc => by
    simp only [auxNestedWalk, List.getElem?_map]
    cases hai : acc[i]? with
    | none => rfl
    | some e =>
      have he := hacc e (List.mem_of_getElem? hai)
      simp only [Option.map_some, auxEntryCtorBodies_map hfind hgood he]
      cases hb : auxEntryCtorBodies find? e with
      | none => rfl
      | some bodies =>
        have hbg := auxEntryCtorBodies_good hgood he hb
        have hs := auxNestedScanList_map hf hfind hgood hn bodies (some acc) hbg
          (fun a0 ha0 => by cases ha0; exact hacc)
        simp only [Option.map_some] at hs
        simp only [Option.map_some]
        rw [hs]
        cases hs' : auxNestedScanList find? names bodies (some acc) with
        | none => rfl
        | some acc' =>
          simp only [Option.map_some]
          exact auxNestedWalk_map hf hfind hgood hn fuel (i + 1) acc'
            (auxNestedScanList_good hgood bodies _ hbg
              (fun a0 ha0 => by cases ha0; exact hacc) acc' hs')

/-- **Lean's auxiliary list at a renamed block**. -/
theorem computeAuxClasses_sim (hf : InjOn f P)
    (hfind : ∀ k : Key md, k.Good P → find' (k.map f) = (find? k).map (ConstantInfo.mapKeys f))
    (hgood : ∀ (k : Key md) (c : ConstantInfo md), k.Good P → find? k = some c → c.Good P)
    {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P) (nP : Nat)
    {params : List (Expr md)} (hps : Expr.GoodList P params)
    {raw : List (ConstantVal md × Nat)} (hraw : CtorsGood P raw) (maxE : Nat) :
    SimE (fun r => ∀ a ∈ r, a.Good P) (List.map (AuxClassEntry.mapKeys f))
      (computeAuxClasses (m := CheckM md) find? names nP params raw maxE)
      (computeAuxClasses (m := CheckM md') find' (names.map (Key.map f)) nP
        (params.map (Expr.mapKeys f)) (ctorsMap f raw) maxE) := by
  unfold computeAuxClasses
  simp only [List.length_map]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  have hb : (ctorsMap f raw).mapM (fun c => instPisWith (params.map (Expr.mapKeys f)) c.1.type) =
      (raw.mapM fun c => instPisWith params c.1.type).map (List.map (Expr.mapKeys f)) :=
    option_mapM_map (A := fun c => c.1.Good P) (fun c _ => instPisWith_map params c.1.type)
      raw (fun c hc => hraw c hc)
  rw [hb]
  refine SimE.bind (SimE.unwrapOr' (G := Expr.GoodList P) (fun bodies h =>
    option_mapM_good (A := fun c => c.1.Good P) (G := Expr.Good P)
      (fun c b hc hb => instPisWith_good hps hc.2 hb) raw (fun c hc => hraw c hc) h))
    (fun bodies hbodies => ?_)
  have hs := auxNestedScanList_map hf hfind hgood hn bodies (some []) hbodies
    (fun acc h a ha => by cases h; cases ha)
  simp only [Option.map_some, List.map_nil] at hs
  rw [hs]
  refine SimE.bind (SimE.unwrapOr' (G := fun acc => ∀ a ∈ acc, a.Good P) (fun seed h =>
    auxNestedScanList_good hgood bodies (some []) hbodies (fun acc h a ha => by cases h; cases ha)
      seed h)) (fun seed hseed => ?_)
  rw [auxNestedWalk_map hf hfind hgood hn (maxE + 1) 0 seed hseed]
  exact SimE.unwrapOr' (fun r h => auxNestedWalk_good hgood (maxE + 1) 0 seed hseed r h)

end Aux

/-- **The auxiliary-list comparison at renamed lists**. -/
theorem checkAuxClassesMatch_sim (hf : InjOn f P) {derived got : List (AuxClassEntry md)}
    (hd : ∀ a ∈ derived, a.Good P) (hg : ∀ a ∈ got, a.Good P) :
    SimV (checkAuxClassesMatch (m := CheckM md) derived got)
      (checkAuxClassesMatch (m := CheckM md') (derived.map (AuxClassEntry.mapKeys f))
        (got.map (AuxClassEntry.mapKeys f))) := by
  unfold checkAuxClassesMatch
  have h1 : ((derived.map (AuxClassEntry.mapKeys f)).zip (got.map (AuxClassEntry.mapKeys f))).all
        (fun p => AuxClassEntry.equiv p.1 p.2) =
      (derived.zip got).all (fun p => AuxClassEntry.equiv p.1 p.2) := by
    rw [List.zip_map]
    refine all_map_eq _ (fun x hx => ?_)
    have hm := List.of_mem_zip hx
    exact AuxClassEntry.equiv_map hf (hd _ hm.1) (hg _ hm.2)
  have h2 : (got.map (AuxClassEntry.mapKeys f)).all
        (fun g => (derived.map (AuxClassEntry.mapKeys f)).any (AuxClassEntry.equiv g)) =
      got.all (fun g => derived.any (AuxClassEntry.equiv g)) :=
    all_map_eq _ (fun x hx => any_map_eq _ (fun y hy => AuxClassEntry.equiv_map hf (hg x hx) (hd y hy)))
  simp only [List.length_map, h1, h2]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT ()) (fun _ => ?_)
  exact SimE.ite Iff.rfl (fun _ => SimE.throw') (fun _ => SimE.throw')

/-! ## The class reading (`checkBlockClasses`) -/

/-- **The class reading at a renamed block**: the read, the majors and Lean's auxiliary list,
renamed and good. -/
theorem checkBlockClasses_sim (hops : OpsSim P f L ops ops') {env₁ : Env md} {env₁' : Env md'}
    (hE : EnvRelG P f L env₁ env₁') {p : BlockShape md} (hp : p.Good P)
    {params : List (Expr md)} (hps : Expr.GoodList P params)
    {ctorsAs : List (List (ConstantVal md × Nat))} (hcs : ∀ cs ∈ ctorsAs, CtorsGood P cs) :
    SimE (fun r => r.1.Good P ∧ (∀ M ∈ r.2.1, M.Good P) ∧ ∀ a ∈ r.2.2, a.Good P)
      (fun r => (r.1.mapKeys f, r.2.1.map (TargetMajor.mapKeys f),
        r.2.2.map (AuxClassEntry.mapKeys f)))
      (checkBlockClasses ops (mkFEnv env₁) env₁ p params ctorsAs)
      (checkBlockClasses ops' (mkFEnv env₁') env₁' (p.mapKeys f) (params.map (Expr.mapKeys f))
        (ctorsAs.map (ctorsMap f))) := by
  unfold checkBlockClasses
  simp only [BlockShape.mapKeys_nP, BlockShape.mapKeys_recs]
  rw [classRead_map (nPc := classNPcOf p (mkFEnv env₁)) (fun I hI => classNPcOf_map hE hp hI)
    p.nP hp.2]
  refine SimE.bind (SimE.unwrapOr' (G := ClassRead.Good P)
    (fun rd h => classRead_good hp.2 h)) (fun rd hrd => ?_)
  rw [ClassRead.classes_mapKeys]
  refine SimE.bind (simE_mapM (fun k hk => classKeyOf_sim hops hE p.nP hps hk) rd.classes
    hrd.classes) (fun keys hkeys => ?_)
  refine SimE.bind (classMajors_sim hops hE hp hcs hps keys hkeys) (fun Ms hMs => ?_)
  simp only [BlockShape.mapKeys_k, ← List.map_take, ← List.map_drop, List.map_map,
    Function.comp_def, TargetMajor.mapKeys_member, List.all_map]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  simp only [mkFEnv_find?_fun, BlockShape.mapKeys_memberNames, BlockShape.mapKeys_allCtors,
    List.length_map]
  refine SimE.bind (computeAuxClasses_sim hE.inj hE.find hE.good hp.memberNames p.nP hps
    hp.allCtors _) (fun aux haux => ?_)
  have hgotG : ∀ a ∈ (Ms.drop p.k).map (fun M => (⟨M.ind, M.lvls, M.ds⟩ : AuxClassEntry md)),
      a.Good P := by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨M, hM, rfl⟩ := ha
    have hMg := hMs M (List.mem_of_mem_drop hM)
    exact ⟨hMg.1, hMg.2.1⟩
  have hgotMap : List.map
      (fun x => (⟨(TargetMajor.mapKeys f x).ind, (TargetMajor.mapKeys f x).lvls,
        (TargetMajor.mapKeys f x).ds⟩ : AuxClassEntry md')) (Ms.drop p.k) =
      ((Ms.drop p.k).map (fun M => (⟨M.ind, M.lvls, M.ds⟩ : AuxClassEntry md))).map
        (AuxClassEntry.mapKeys f) := by
    simp only [List.map_map, Function.comp_def, AuxClassEntry.mapKeys, TargetMajor.mapKeys_ind,
      TargetMajor.mapKeys_lvls, TargetMajor.mapKeys_ds]
  refine SimE.bind (SimE.congr (by rw [hgotMap]) (checkAuxClassesMatch_sim hE.inj haux hgotG))
    (fun _ _ => ?_)
  have hmates : auxMatesAgree (aux.map (AuxClassEntry.mapKeys f))
      (List.map (fun x => (⟨(TargetMajor.mapKeys f x).ind, (TargetMajor.mapKeys f x).lvls,
        (TargetMajor.mapKeys f x).ds⟩ : AuxClassEntry md')) (Ms.drop p.k)) =
      auxMatesAgree aux ((Ms.drop p.k).map (fun M => (⟨M.ind, M.lvls, M.ds⟩ : AuxClassEntry md))) := by
    rw [hgotMap]
    unfold auxMatesAgree
    dsimp only
    have hzip : ∀ (l₁ l₂ : List (AuxClassEntry md)),
        (l₁.map (AuxClassEntry.mapKeys f)).zip (l₂.map (AuxClassEntry.mapKeys f)) =
          (l₁.zip l₂).map (fun q => (q.1.mapKeys f, q.2.mapKeys f)) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂; cases l₂ <;> rfl
      | cons x xs ih =>
        intro l₂; cases l₂ with
        | nil => rfl
        | cons y ys => simp only [List.map_cons, List.zip_cons_cons, ih]
    have hall : ∀ {α : Type} {l : List α} {p q : α → Bool},
        (∀ x ∈ l, p x = q x) → l.all p = l.all q := by
      intro α l p q h
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.all_cons, h x List.mem_cons_self,
          ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rw [hzip, List.all_map]
    refine hall fun p1 hp1 => ?_
    dsimp only [Function.comp_def]
    rw [List.all_map]
    refine hall fun p2 hp2 => ?_
    dsimp only [Function.comp_def]
    have hp1a := haux p1.1 (List.of_mem_zip hp1).1
    have hp1g := hgotG p1.2 (List.of_mem_zip hp1).2
    have hp2a := haux p2.1 (List.of_mem_zip hp2).1
    have hp2g := hgotG p2.2 (List.of_mem_zip hp2).2
    have hds : ∀ {as bs : List (Expr md)}, Expr.GoodList P as → Expr.GoodList P bs →
        (as.map (Expr.mapKeys f) == bs.map (Expr.mapKeys f)) = (as == bs) := by
      intro as bs has hbs
      have heq : (as.map (Expr.mapKeys f) = bs.map (Expr.mapKeys f)) ↔ (as = bs) := by
        constructor
        · intro h
          induction as generalizing bs with
          | nil => cases bs with | nil => rfl | cons _ _ => cases h
          | cons a as ih =>
            cases bs with
            | nil => cases h
            | cons b bs =>
              simp only [List.map_cons, List.cons.injEq] at h
              simp only [Expr.goodList_cons] at has hbs
              rw [Expr.mapKeys_inj hE.inj has.1 hbs.1 h.1, ih has.2 hbs.2 h.2]
        · intro h; rw [h]
      cases h1 : (as.map (Expr.mapKeys f) == bs.map (Expr.mapKeys f)) <;>
      cases h2 : (as == bs)
      · rfl
      · exact absurd (heq.mpr (eq_of_beq h2)) (by rw [← beq_iff_eq]; simp [h1])
      · exact absurd (heq.mp (eq_of_beq h1)) (by rw [← beq_iff_eq]; simp [h2])
      · rfl
    simp only [AuxClassEntry.mapKeys_lvls, AuxClassEntry.mapKeys_ds,
      hds hp1a.2 hp2a.2, hds hp1g.2 hp2g.2]
  rw [hmates]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  simp only [List.length_map, ClassRead.mapKeys_recCls]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  exact SimE.pure' ⟨hrd, hMs, haux⟩ rfl

end Ix.Kernel
