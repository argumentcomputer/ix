import IxCCAiur.InlineFuseProof
import IxCCAiur.HeapOrdered

/-! # `ValOk` from address ordering

`InlineFuseProof.ValOk` constrains a value in two ways: numeric bounds on `UInt8`/`UInt32`
types, and the address discipline of pointers reached through enum constructor fields. For
types that reach no `UInt8`/`UInt32` type (`ordTyOk S ty` with the enum names `S` closed under
constructor fields, `checkOrdEnums`), only the address discipline remains, and an address-ordered
value (`HeapOrdered`) satisfies `ValOk` (`valOk_of_heapOrdered`). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.RootValOk

open Aiur Aiur.Generic
open InlineFuseProof (ValOk findCtorFields)
open HeapOrdered (HeapOrdered)

mutual

/-- `ty` reaches no `UInt8`/`UInt32` type, and every parameterless named type it reaches is
`UInt64::U64` or in `S`. -/
def ordTyOk (S : List String) : Lower.Ty → Bool
  | .field => true
  | .param _ => true
  | .named en [] =>
    en != "UInt32::U32" && en != "UInt32::Compact" && en != "UInt8::U8" &&
      (en == "UInt64::U64" || S.contains en)
  | .named _ (_ :: _) => true
  | .array t n => !(t == TypedRep.u8Ty && n == 4) && ordTyOk S t
  | .tuple ts => ordTyOkList S ts
  | .ptr t => ordTyOk S t

def ordTyOkList (S : List String) : List Lower.Ty → Bool
  | [] => true
  | t :: ts => ordTyOk S t && ordTyOkList S ts

end

theorem ordTyOk_of_mem {S : List String} :
    ∀ {ts : List Lower.Ty}, ordTyOkList S ts = true → ∀ t ∈ ts, ordTyOk S t = true
  | [], _, _, hm => by cases hm
  | t :: ts, h, x, hm => by
    simp only [ordTyOkList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact ordTyOk_of_mem h.2 x htl

/-- Every constructor field type of every enum of `enums` named in `S` is `ordTyOk S`. -/
def checkOrdEnums (enums : List Aiur.Generic.EnumDecl) (S : List String) : Bool :=
  S.all fun en =>
    match enums.find? (·.name == en) with
    | some ed => ed.constructors.all fun c => ordTyOkList S c.fields
    | none => true

theorem ordTyOkList_of_findCtorFields {enums : List Aiur.Generic.EnumDecl} {S : List String}
    (hS : checkOrdEnums enums S = true) {en ctor : String} (hen : S.contains en = true)
    {fts : List Lower.Ty} (hf : findCtorFields enums en ctor = some fts) :
    ordTyOkList S fts = true := by
  have h1 := List.all_eq_true.mp hS en (List.contains_iff_mem.mp hen)
  unfold findCtorFields at hf
  cases hed : enums.find? (·.name == en) with
  | none => rw [hed] at hf; cases hf
  | some ed =>
    rw [hed] at hf h1
    simp only at h1 hf
    cases hc : ed.constructors.find? (·.name == ctor) with
    | none => rw [hc] at hf; cases hf
    | some c =>
      rw [hc] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      exact List.all_eq_true.mp h1 c (List.mem_of_find?_eq_some hc)

variable {F : Type} [Field F]

/-- The numeric cases of `ValOk` at a parameterless named type reached by `ordTyOk` are
vacuous: `ValOk` reduces to its enum-constructor case. -/
private theorem valOk_named_nonCtor {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat}
    {en : String} (h1 : en ≠ "UInt32::U32") (h2 : en ≠ "UInt32::Compact")
    (h3 : en ≠ "UInt8::U8") (v : SourceValue F)
    (hv : ∀ qen ctor vs, v ≠ .construct qen ctor vs) : ValOk enums h b (.named en []) v := by
  unfold ValOk
  simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    Bool.false_eq_true, ↓reduceIte]
  split
  · trivial
  · cases v with
    | construct qen ctor vs => exact absurd rfl (hv qen ctor vs)
    | field _ | ptr _ _ | tuple _ => trivial

/-- **`ValOk` from address ordering** for types that reach no `UInt8`/`UInt32` type. -/
theorem valOk_of_heapOrdered {enums : List Aiur.Generic.EnumDecl} {S : List String}
    (hS : checkOrdEnums enums S = true) {h : Heap F} :
    ∀ (b : Nat) (ty : Lower.Ty) (v : SourceValue F), ordTyOk S ty = true →
      HeapOrdered h b v → ValOk enums h b ty v
  | b, .named en [], .construct qen ctor vs, hty, hv => by
    simp only [ordTyOk, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at hty
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hty
    unfold ValOk
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    · rename_i hne
      intro _
      cases hf : findCtorFields enums en ctor with
      | none => trivial
      | some fts =>
        simp only
        have hen : S.contains en = true := by
          rcases h4 with h64 | hc
          · exact absurd (beq_iff_eq.mpr h64) hne
          · exact hc
        have hfts := ordTyOkList_of_findCtorFields hS hen hf
        unfold HeapOrdered at hv
        intro p hp
        have hm1 := (List.of_mem_zip hp).1
        have hm2 := (List.of_mem_zip hp).2
        exact valOk_of_heapOrdered hS b p.1 p.2 (ordTyOk_of_mem hfts p.1 hm1) (hv p.2 hm2)
  | _, .named en [], .field _, hty, _
  | _, .named en [], .ptr _ _, hty, _
  | _, .named en [], .tuple _, hty, _ => by
    simp only [ordTyOk, Bool.and_eq_true, bne_iff_ne] at hty
    exact valOk_named_nonCtor hty.1.1.1 hty.1.1.2 hty.1.2 _ (by intros; simp)
  | b, .array t n, .tuple vs, hty, hv => by
    simp only [ordTyOk, Bool.and_eq_true, Bool.not_eq_true'] at hty
    unfold ValOk
    simp only [hty.1, Bool.false_eq_true, ↓reduceIte]
    unfold HeapOrdered at hv
    intro x hx
    exact valOk_of_heapOrdered hS b t x hty.2 (hv x hx)
  | _, .array t n, .field _, hty, _
  | _, .array t n, .ptr _ _, hty, _
  | _, .array t n, .construct _ _ _, hty, _ => by
    simp only [ordTyOk, Bool.and_eq_true, Bool.not_eq_true'] at hty
    unfold ValOk
    simp only [hty.1, Bool.false_eq_true, ↓reduceIte]
  | b, .tuple ts, .tuple vs, hty, hv => by
    simp only [ordTyOk] at hty
    unfold ValOk
    unfold HeapOrdered at hv
    intro p hp
    exact valOk_of_heapOrdered hS b p.1 p.2 (ordTyOk_of_mem hty p.1 (List.of_mem_zip hp).1)
      (hv p.2 (List.of_mem_zip hp).2)
  | _, .tuple _, .field _, _, _
  | _, .tuple _, .ptr _ _, _, _
  | _, .tuple _, .construct _ _ _, _, _ => by unfold ValOk; trivial
  | b, .ptr t, .ptr _ addr, hty, hv => by
    simp only [ordTyOk] at hty
    unfold ValOk
    unfold HeapOrdered at hv
    obtain ⟨hlt, w, hw, hrec⟩ := hv
    exact ⟨hlt, w, hw, valOk_of_heapOrdered hS addr t w hty hrec⟩
  | _, .ptr _, .field _, _, _
  | _, .ptr _, .tuple _, _, _
  | _, .ptr _, .construct _ _ _, _, _ => by unfold ValOk; trivial
  | _, .field, _, _, _ => by unfold ValOk; trivial
  | _, .param _, _, _, _ => by unfold ValOk; trivial
  | _, .named _ (_ :: _), _, _, _ => by unfold ValOk; trivial
termination_by b _ v => (b, sizeOf v)
decreasing_by
  all_goals simp_wf
  · right
    have h1 := List.sizeOf_lt_of_mem hm2
    omega
  · right
    have h1 := List.sizeOf_lt_of_mem hx
    omega
  · right
    have h1 := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
    omega
  · left; assumption

/-- Argument lists: an ordered argument list of `ordTyOk` types satisfies `ValOk` pointwise. -/
theorem forall₂_valOk_of_heapOrdered {enums : List Aiur.Generic.EnumDecl} {S : List String}
    (hS : checkOrdEnums enums S = true) {h : Heap F} {b : Nat} :
    ∀ {ts : List Lower.Ty} {vs : List (SourceValue F)}, ordTyOkList S ts = true →
      ts.length = vs.length → (∀ v ∈ vs, HeapOrdered h b v) →
      List.Forall₂ (ValOk enums h b) ts vs
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], _ :: _, _, hl, _ => by simp at hl
  | t :: _, v :: _, ht, hl, hv => by
    simp only [ordTyOkList, Bool.and_eq_true] at ht
    exact .cons (valOk_of_heapOrdered hS b t v ht.1 (hv v (by simp)))
      (forall₂_valOk_of_heapOrdered hS ht.2 (by simpa using hl)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)))

/-- Named types with type arguments carry no `ValOk` constraint. -/
theorem valOk_named_args {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat}
    (en : String) (a : Lower.Ty) (as : List Lower.Ty) (v : SourceValue F) :
    ValOk enums h b (.named en (a :: as)) v := by
  unfold ValOk; trivial

/-- A cons list whose constructors have no fields or a head of type `hd` and a pointer tail to
the list type itself satisfies `ValOk` when its spine is address-ordered and `hd` constrains
no value. -/
theorem valOk_spine {enums : List Aiur.Generic.EnumDecl} {S : List String} {L : String}
    {hd : Lower.Ty} (hL : ordTyOk S (.named L []) = true)
    (hshape : ∀ c fts, findCtorFields enums L c = some fts →
      fts = [] ∨ fts = [hd, .ptr (.named L [])])
    (hhd : ∀ (h : Heap F) (b : Nat) (v : SourceValue F), ValOk enums h b hd v) {h : Heap F} :
    ∀ {b : Nat} {v : SourceValue F}, HeapOrdered.SpineOrd h b v → ValOk enums h b (.named L []) v := by
  simp only [ordTyOk, Bool.and_eq_true, bne_iff_ne] at hL
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hL
  intro b v hv
  induction hv with
  | nil =>
    unfold ValOk
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    · intro _
      cases hf : findCtorFields enums L _ with
      | none => trivial
      | some fts =>
        simp only
        intro p hp
        simp at hp
  | cons lt cell _ ih =>
    unfold ValOk
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    · intro _
      cases hf : findCtorFields enums L _ with
      | none => trivial
      | some fts =>
        simp only
        rcases hshape _ fts hf with rfl | rfl
        · intro p hp
          simp at hp
        · intro p hp
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with rfl | rfl
          · exact hhd _ _ _
          · unfold ValOk
            exact ⟨lt, _, cell, ih⟩

/-! ## Enum closure and the root-argument obligation -/

mutual

/-- Parameterless named types occurring in a type. -/
def tyNames : Lower.Ty → List String
  | .named en [] => [en]
  | .named _ (_ :: _) => []
  | .array t _ => tyNames t
  | .tuple ts => tyNamesList ts
  | .ptr t => tyNames t
  | .field => []
  | .param _ => []

def tyNamesList : List Lower.Ty → List String
  | [] => []
  | t :: ts => tyNames t ++ tyNamesList ts

end

/-- One closure step: add the names reached by the constructor fields of enums in `S`. -/
def reachStep (enums : List Aiur.Generic.EnumDecl) (S : List String) : List String :=
  (S ++ S.flatMap fun en =>
    match enums.find? (·.name == en) with
    | some ed => ed.constructors.flatMap fun c => tyNamesList c.fields
    | none => []).eraseDups

/-- Enum names reached from `tys`. Only a candidate: `ordParamsOk` re-checks closure with
`checkOrdEnums`. -/
def reachEnums (enums : List Aiur.Generic.EnumDecl) (tys : List Lower.Ty) : List String :=
  Nat.iterate (reachStep enums) (enums.length + 1) (tyNamesList tys).eraseDups

/-- The parameter types `tys` reach no `UInt8`/`UInt32` type through `enums`. -/
def ordParamsOk (enums : List Aiur.Generic.EnumDecl) (tys : List Lower.Ty) : Bool :=
  let S := reachEnums enums tys
  checkOrdEnums enums S && ordTyOkList S tys

/-- The root arguments `args` at heap `mid` satisfy `ValOk` at the root's parameter types in
the lowered `program`, whenever those types pass `ordParamsOk`. -/
def RootArgsOk (program : Aiur.Generic.Program Nat) (root : Fir.FunId) (mid : Heap F)
    (args : List (SourceValue F)) : Prop :=
  ∀ f, program.functions.find? (·.name == Lower.funName root) = some f →
    ordParamsOk program.enums (f.params.map Prod.snd) = true →
    List.Forall₂ (ValOk program.enums mid mid.length) (f.params.map Prod.snd) args

end IxCC.AiurBackend.RootValOk
