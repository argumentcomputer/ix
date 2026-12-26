import IxCCAiur.Gadgets
import Aiur.Generic.SourceSemantics

/-! # Structural Heap-Value Bisimulation (`HeapValRel` & `EnvRel`) (`IxCCAiur.HeapValRel`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.SourceForward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

section HeapValRelSection

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 1.1 Structural Heap-Value Bisimulation (`HeapValRel` & `EnvRel`) -/

/-- Structural heap-value bisimulation between two heaps `h1, h2 : Heap F`:
identifies values with identical scalar/tuple/constructor structure whose pointers unfold
through `h1` and `h2` to type-matching, recursively related heap cells.
Raw pointer addresses are unobservable in Formal Aiur `SourceSemantics`, so `HeapValRel`
is preserved by every Aiur expression constructor AND every representation relation
(`BTVR`, `TVR`, `RepLimbs`, `ByteStreamRel`, `DataByteListRel`). -/
inductive HeapValRel (h1 h2 : Heap F) : SourceValue F → SourceValue F → Prop where
  | field (x : F) : HeapValRel h1 h2 (.field x) (.field x)
  | tuple {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (HeapValRel h1 h2) xs ys) :
      HeapValRel h1 h2 (.tuple xs) (.tuple ys)
  | construct {name ctor : String} {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (HeapValRel h1 h2) xs ys) :
      HeapValRel h1 h2 (.construct name ctor xs) (.construct name ctor ys)
  | ptr {target : Aiur.Ty} {a1 a2 : Nat} {v1 v2 : SourceValue F}
      (h1At : h1[a1]? = some v1) (h2At : h2[a2]? = some v2)
      (ht1 : v1.type = target) (ht2 : v2.type = target)
      (val : HeapValRel h1 h2 v1 v2) :
      HeapValRel h1 h2 (.ptr target a1) (.ptr target a2)

/-- Local-environment lifting of `HeapValRel`: identical binding names with `HeapValRel`-related
values in lockstep order. -/
abbrev EnvRel (h1 h2 : Heap F) (loc1 loc2 : Environment F Nat) : Prop :=
  List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ HeapValRel h1 h2 p1.2 p2.2) loc1 loc2

omit [Field F] [DecidableEq F] in
theorem HeapValRel.mono {h1 h1' h2 h2' : Heap F}
    (ext1 : Heap.Extends h1 h1') (ext2 : Heap.Extends h2 h2')
    {v1 v2 : SourceValue F} (hr : HeapValRel h1 h2 v1 v2) :
    HeapValRel h1' h2' v1 v2 := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (HeapValRel h1' h2') xs ys) with
  | field x => exact .field x
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | ptr h1At h2At ht1 ht2 _ ih =>
    exact .ptr (ext1.getElem?_eq h1At) (ext2.getElem?_eq h2At) ht1 ht2 ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [Field F] [DecidableEq F] in
theorem HeapValRel.mono_list {h1 h1' h2 h2' : Heap F}
    (ext1 : Heap.Extends h1 h1') (ext2 : Heap.Extends h2 h2')
    {xs ys : List (SourceValue F)} (hrs : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    List.Forall₂ (HeapValRel h1' h2') xs ys :=
  hrs.imp fun _ _ h => h.mono ext1 ext2

omit [Field F] [DecidableEq F] in
theorem EnvRel.mono {h1 h1' h2 h2' : Heap F}
    (ext1 : Heap.Extends h1 h1') (ext2 : Heap.Extends h2 h2')
    {loc1 loc2 : Environment F Nat} (hr : EnvRel h1 h2 loc1 loc2) :
    EnvRel h1' h2' loc1 loc2 :=
  hr.imp fun _ _ h => ⟨h.1, h.2.mono ext1 ext2⟩

omit [Field F] [DecidableEq F] in
theorem EnvRel.append {h1 h2 : Heap F}
    {a1 a2 b1 b2 : Environment F Nat}
    (ha : EnvRel h1 h2 a1 a2) (hb : EnvRel h1 h2 b1 b2) :
    EnvRel h1 h2 (a1 ++ b1) (a2 ++ b2) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

omit [Field F] [DecidableEq F] in
theorem EnvRel.zip {h1 h2 : Heap F} {ks : List String}
    {vs1 vs2 : List (SourceValue F)}
    (hvs : List.Forall₂ (HeapValRel h1 h2) vs1 vs2) :
    EnvRel h1 h2 (ks.zip vs1) (ks.zip vs2) := by
  induction ks generalizing vs1 vs2 with
  | nil => simp
  | cons k ks ih =>
    cases hvs with
    | nil => simp
    | cons hhd htl => exact .cons ⟨rfl, hhd⟩ (ih htl)

omit [Field F] [DecidableEq F] in
theorem EnvRel.find? {h1 h2 : Heap F} {loc1 loc2 : Environment F Nat}
    (hrel : EnvRel h1 h2 loc1 loc2) {nm : String} {v1 : SourceValue F}
    (hf : loc1.find? (·.1 == nm) = some (nm, v1)) :
    ∃ v2, loc2.find? (·.1 == nm) = some (nm, v2) ∧ HeapValRel h1 h2 v1 v2 := by
  induction hrel with
  | nil => simp at hf
  | @cons p1 p2 t1 t2 hhd _ ih =>
    rcases p1 with ⟨k1, u1⟩
    rcases p2 with ⟨k2, u2⟩
    obtain ⟨rfl, hval⟩ := hhd
    simp only [List.find?_cons] at hf ⊢
    cases hcmp : (k1 == nm) with
    | true =>
      rw [hcmp] at hf
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨u2, rfl, hval⟩
    | false =>
      rw [hcmp] at hf
      exact ih hf

omit [Field F] [DecidableEq F] in
theorem HeapValRel.type_eq {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) : v1.type = v2.type := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ => xs.map Value.type = ys.map Value.type) with
  | field _ => rfl
  | tuple _ ih => simp [Value.type, ih]
  | construct _ _ => simp [Value.type]
  | ptr _ _ _ _ _ _ => simp [Value.type]
  | nil => rfl
  | cons _ _ ih1 ih2 => simp [ih1, ih2]

omit [Field F] [DecidableEq F] in
theorem HeapValRel.types_eq {h1 h2 : Heap F} {xs ys : List (SourceValue F)}
    (hrs : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    xs.map Value.type = ys.map Value.type := by
  induction hrs with
  | nil => rfl
  | cons hd _ ih => simp [hd.type_eq, ih]

omit [Field F] [DecidableEq F] in
theorem HeapValRel.wellFormed_eq {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hr : HeapValRel h1 h2 v1 v2) :
    Generic.wellFormed enums v1 = Generic.wellFormed enums v2 := by
  induction hr using HeapValRel.rec
    (motive_2 := fun xs ys _ =>
      xs.map Value.type = ys.map Value.type ∧
      (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id) with
  | field _ => rfl
  | tuple _ ih => simp [Generic.wellFormed, ih.2]
  | construct _ ih =>
    simp only [Generic.wellFormed]
    cases enums _ >>= (fun d => d.constructors.find? (·.name == _)) with
    | none => rfl
    | some ctor => simp [ih.1, ih.2]
  | ptr _ _ _ _ _ _ => simp [Generic.wellFormed]
  | nil => exact ⟨rfl, rfl⟩
  | cons hhd _ ih1 ih2 =>
    refine ⟨by simp [hhd.type_eq, ih2.1], by simp [ih1, ih2.2]⟩

omit [Field F] [DecidableEq F] in
theorem HeapValRel.wellFormed_list_eq {enums : String → Option Aiur.EnumDecl}
    {h1 h2 : Heap F} {xs ys : List (SourceValue F)}
    (hrs : List.Forall₂ (HeapValRel h1 h2) xs ys) :
    (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
  induction hrs with
  | nil => rfl
  | cons hd _ ih => simp [hd.wellFormed_eq, ih]

omit [Field F] [DecidableEq F] in
theorem wellFormed_enum_mono {A : Type} {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ nm d, e1 nm = some d → e2 nm = some d) :
    ∀ (v : Value F A), Generic.wellFormed e1 v = true → Generic.wellFormed e2 v = true
  | .field _, _ => by simp [Generic.wellFormed]
  | .ptr _ _, _ => by simp [Generic.wellFormed]
  | .tuple xs, hwf => by
    simp only [Generic.wellFormed, List.all_eq_true, List.mem_map, id_eq] at hwf ⊢
    rintro _ ⟨x, hx, rfl⟩
    exact wellFormed_enum_mono hmono x (hwf _ ⟨x, hx, rfl⟩)
  | .construct nm c xs, hwf => by
    simp only [Generic.wellFormed, bind, Option.bind] at hwf ⊢
    cases he1 : e1 nm with
    | none => rw [he1] at hwf; cases hwf
    | some decl =>
      rw [he1] at hwf; dsimp only at hwf
      rw [hmono nm decl he1]; dsimp only
      cases hcf : decl.constructors.find? (·.name == c) with
      | none => rw [hcf] at hwf; cases hwf
      | some ctor =>
        rw [hcf] at hwf
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, id_eq] at hwf ⊢
        refine ⟨hwf.1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact wellFormed_enum_mono hmono x (hwf.2 _ ⟨x, hx, rfl⟩)
termination_by v => sizeOf v
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] [DecidableEq F] in
theorem HeapValRel.eq_of_pointerFree {h1 h2 : Heap F} {v1 v2 : SourceValue F}
    (hpf : v1.pointerFree = true) (hr : HeapValRel h1 h2 v1 v2) : v1 = v2 := by
  have hgo : ∀ {a b : SourceValue F}, HeapValRel h1 h2 a b → a.pointerFree = true → a = b := by
    intro a b hab
    exact HeapValRel.rec
      (motive_1 := fun a b _ => a.pointerFree = true → a = b)
      (motive_2 := fun xs ys _ => (xs.map Value.pointerFree).all id = true → xs = ys)
      (fun _ _ => rfl)
      (fun _ ih h => congrArg Value.tuple (ih (by simpa [Value.pointerFree] using h)))
      (fun _ ih h => congrArg (Value.construct _ _) (ih (by simpa [Value.pointerFree] using h)))
      (fun _ _ _ _ _ _ h => by simp [Value.pointerFree] at h)
      (fun _ => rfl)
      (fun _ _ ih1 ih2 h => by
        simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at h
        rw [ih1 h.1, ih2 h.2])
      hab
  exact hgo hr hpf

omit [Field F] [DecidableEq F] in
theorem HeapValRel.ofPointerFree {h1 h2 : Heap F} :
    ∀ {v : SourceValue F}, v.pointerFree = true → HeapValRel h1 h2 v v
  | .field x, _ => .field x
  | .ptr _ _, h => by simp [Value.pointerFree] at h
  | .tuple xs, h => by
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq] at h
    refine .tuple ?_
    have hgo : ∀ (l : List (SourceValue F)),
        (∀ x ∈ l, x.pointerFree = true) →
        (∀ x ∈ l, sizeOf x < 1 + sizeOf xs) →
        List.Forall₂ (HeapValRel h1 h2) l l := by
      intro l hl hsz
      induction l with
      | nil => exact .nil
      | cons a rest ih =>
        have hlt : sizeOf a < 1 + sizeOf xs := hsz a List.mem_cons_self
        exact .cons (HeapValRel.ofPointerFree (hl a List.mem_cons_self))
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (fun x hx => hsz x (List.mem_cons_of_mem _ hx)))
    exact hgo xs (fun x hx => h _ ⟨x, hx, rfl⟩)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
  | .construct nm c xs, h => by
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq] at h
    refine .construct ?_
    have hgo : ∀ (l : List (SourceValue F)),
        (∀ x ∈ l, x.pointerFree = true) →
        (∀ x ∈ l, sizeOf x < 1 + sizeOf nm + sizeOf c + sizeOf xs) →
        List.Forall₂ (HeapValRel h1 h2) l l := by
      intro l hl hsz
      induction l with
      | nil => exact .nil
      | cons a rest ih =>
        have hlt : sizeOf a < 1 + sizeOf nm + sizeOf c + sizeOf xs := hsz a List.mem_cons_self
        exact .cons (HeapValRel.ofPointerFree (hl a List.mem_cons_self))
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (fun x hx => hsz x (List.mem_cons_of_mem _ hx)))
    exact hgo xs (fun x hx => h _ ⟨x, hx, rfl⟩)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
termination_by v => sizeOf v

omit [Field F] [DecidableEq F] in
theorem constant_toValue_pointerFree :
    ∀ (c : Constant F), (c.toValue : SourceValue F).pointerFree = true
  | .field _ => by simp [Constant.toValue, Value.mapAddress, Value.pointerFree]
  | .ptr _ a => Empty.elim a
  | .tuple xs => by
    simp only [Constant.toValue, Value.mapAddress, Value.pointerFree, List.map_map,
      Function.comp_def, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact constant_toValue_pointerFree x
  | .construct nm c xs => by
    simp only [Constant.toValue, Value.mapAddress, Value.pointerFree, List.map_map,
      Function.comp_def, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact constant_toValue_pointerFree x
termination_by c => sizeOf c
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] [DecidableEq F] in
theorem HeapValRel.ofConstant {h1 h2 : Heap F} (c : Constant F) :
    HeapValRel h1 h2 c.toValue c.toValue :=
  HeapValRel.ofPointerFree (constant_toValue_pointerFree c)

omit [Field F] [DecidableEq F] in
theorem pointerFree_of_toConstant?_some :
    ∀ {v : SourceValue F} {c : Constant F}, v.toConstant? = some c → v.pointerFree = true
  | .field _, _, _ => by simp [Value.pointerFree]
  | .ptr _ _, _, h => by simp [Value.toConstant?] at h
  | .tuple xs, c, h => by
    simp only [Value.toConstant?, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨cs, hcs, _⟩ := h
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    have hgo : ∀ {l : List (SourceValue F)} {ds : List (Constant F)},
        l.mapM Value.toConstant? = some ds → ∀ a ∈ l, ∃ d, a.toConstant? = some d := by
      intro l; induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons hd tl ih =>
        intro ds hmp a ha
        simp only [List.mapM_cons, bind, Option.bind] at hmp
        cases h1 : hd.toConstant? with
        | none => rw [h1] at hmp; cases hmp
        | some d1 =>
          rw [h1] at hmp
          cases h2 : tl.mapM Value.toConstant? with
          | none => rw [h2] at hmp; cases hmp
          | some d2 =>
            rcases List.mem_cons.mp ha with rfl | hat
            · exact ⟨d1, h1⟩
            · exact ih h2 a hat
    obtain ⟨d, hd⟩ := hgo hcs x hx
    exact pointerFree_of_toConstant?_some hd
  | .construct nm ct xs, c, h => by
    simp only [Value.toConstant?, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨cs, hcs, _⟩ := h
    simp only [Value.pointerFree, List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    have hgo : ∀ {l : List (SourceValue F)} {ds : List (Constant F)},
        l.mapM Value.toConstant? = some ds → ∀ a ∈ l, ∃ d, a.toConstant? = some d := by
      intro l; induction l with
      | nil => intro _ _ _ ha; cases ha
      | cons hd tl ih =>
        intro ds hmp a ha
        simp only [List.mapM_cons, bind, Option.bind] at hmp
        cases h1 : hd.toConstant? with
        | none => rw [h1] at hmp; cases hmp
        | some d1 =>
          rw [h1] at hmp
          cases h2 : tl.mapM Value.toConstant? with
          | none => rw [h2] at hmp; cases hmp
          | some d2 =>
            rcases List.mem_cons.mp ha with rfl | hat
            · exact ⟨d1, h1⟩
            · exact ih h2 a hat
    obtain ⟨d, hd⟩ := hgo hcs x hx
    exact pointerFree_of_toConstant?_some hd
termination_by v => sizeOf v
decreasing_by
  all_goals have := List.sizeOf_lt_of_mem hx; simp_wf; omega

omit [Field F] [DecidableEq F] in
theorem HeapValRel.heapValueEq_of_same_left {h1 h2 : Heap F} {v1 v2 v2' : SourceValue F}
    (hr1 : HeapValRel h1 h2 v1 v2) (hr2 : HeapValRel h1 h2 v1 v2') :
    HeapValueEq h2 v2 v2' :=
  HeapValRel.rec
    (motive_1 := fun a b _ => ∀ c, HeapValRel h1 h2 a c → HeapValueEq h2 b c)
    (motive_2 := fun xs ys _ => ∀ zs, List.Forall₂ (HeapValRel h1 h2) xs zs → List.Forall₂ (HeapValueEq h2) ys zs)
    (fun _ c hc => by cases hc; exact .refl _)
    (fun _ ih c hc => by cases hc with | tuple items' => exact .tuple (ih _ items'))
    (fun _ ih c hc => by cases hc with | construct items' => exact .construct (ih _ items'))
    (fun h1At h2At _ ht2 _ ih c hc => by
      cases hc with
      | ptr h1At' h2At' _ ht2' val' =>
        rw [h1At] at h1At'; injection h1At' with hvEq; subst hvEq
        exact .ptr h2At h2At' ht2 ht2' (ih _ val'))
    (fun zs hzs => by cases hzs; exact .nil)
    (fun _ _ ih1 ih2 zs hzs => by cases hzs with | cons h1' h2' => exact .cons (ih1 _ h1') (ih2 _ h2'))
    hr1 v2' hr2

omit [Field F] [DecidableEq F] in
theorem HeapValRel.heapValueEq {h1 h2 : Heap F} {x1 y1 x2 y2 : SourceValue F}
    (heq : HeapValueEq h1 x1 y1)
    (hx : HeapValRel h1 h2 x1 x2) (hy : HeapValRel h1 h2 y1 y2) :
    HeapValueEq h2 x2 y2 :=
  HeapValueEq.rec
    (motive_1 := fun a b _ => ∀ a' b', HeapValRel h1 h2 a a' → HeapValRel h1 h2 b b' → HeapValueEq h2 a' b')
    (motive_2 := fun xs ys _ => ∀ xs' ys',
      List.Forall₂ (HeapValRel h1 h2) xs xs' → List.Forall₂ (HeapValRel h1 h2) ys ys' →
      List.Forall₂ (HeapValueEq h2) xs' ys')
    (fun _ a' b' ha hb => HeapValRel.heapValueEq_of_same_left ha hb)
    (fun _ ih a' b' ha hb => by
      cases ha with | tuple i1 =>
      cases hb with | tuple i2 =>
      exact .tuple (ih _ _ i1 i2))
    (fun _ ih a' b' ha hb => by
      cases ha with | construct i1 =>
      cases hb with | construct i2 =>
      exact .construct (ih _ _ i1 i2))
    (fun h1a h1b _ _ _ ih a' b' ha hb => by
      cases ha with | ptr h1a' h2a _ hta2 hva =>
      cases hb with | ptr h1b' h2b _ htb2 hvb =>
      rw [h1a] at h1a'; injection h1a' with e1; subst e1
      rw [h1b] at h1b'; injection h1b' with e2; subst e2
      exact .ptr h2a h2b hta2 htb2 (ih _ _ hva hvb))
    (fun xs' ys' h1' h2' => by cases h1'; cases h2'; exact .nil)
    (fun _ _ ih1 ih2 xs' ys' h1' h2' => by
      cases h1' with | cons ha1 ht1 =>
      cases h2' with | cons ha2 ht2 =>
      exact .cons (ih1 _ _ ha1 ha2) (ih2 _ _ ht1 ht2))
    heq x2 y2 hx hy


end HeapValRelSection

end IxCC.AiurBackend.SourceForward
