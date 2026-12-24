import IxCC.Lam.Erase.Input
import IxCC.Lam.Semantics
import IxCC.Src.Value

/-! # Erasing values

`eraseVal` on first-order SrcEval values: `irr` is □,
a number is a literal, a string literal is `Input.strImage`, a constructor keeps
its fields kept at the profile of its own levels (D18) under its checked key (`Decidable` retagged as
`Bool`), an unboxed structure is its kept field, and a quotient is its
unboxed element. Closures and partial applications have no image here:
their erasure depends on the context map of the term that built them
(erasure's Lam-only binders are captured), so the erasure proof relates
them up to environment layout. The tests compare first-order results through this
function.

One function erases every value, `eraseValWith`, given the image of a string literal. A string
literal's constructor form (E9) holds no string literal (`strExpand?_strFree`), so `strImage` erases
that form with the same function and no image for literals, and `eraseVal` is `eraseValWith` at
`strImage`. -/

namespace IxCC.Lam.Erase

open IxCC.Src

mutual

/-- Erasure of a value, with `str` the image of a string literal. -/
def eraseValWith (I : Input) (str : String → Option Val) : Value → Option Val
  | .lit n => some (.lit (.nat n))
  | .str s => str s
  | .irr .. => some .box
  | .con c ls _ fs =>
    let q := Profile.normalize (Src.profileOf ls) (I.lvls c)
    match I.decl? c with
    | some (.quot .ctor ..) => eraseNthWith I str 0 fs
    | some (.ctor _ _ ind _ _ _ _) =>
      match I.unbox? ind q with
      | some j => eraseNthWith I str j fs
      | none =>
        if I.hasArray && I.known.arrayMk == some c then
          match fs with
          | [] => none
          | [_] =>
            if ls == [0] then
              match I.known.listNil, I.known.listCons with
              | some cNil, some cCons =>
                (eraseNthWith I str 0 fs).bind fun l' =>
                  (Val.asList (.src cNil) (.src cCons) l').map (.con .arr)
              | _, _ => none
            else none
          | _ :: _ :: _ => none
        else (eraseKeptWith I str c q 0 fs).map (.con (I.ctorKey c))
    | _ => none
  | .clo .. | .pap .. => none

/-- The fields of constructor `c` kept at `q`, from index `i`. -/
def eraseKeptWith (I : Input) (str : String → Option Val) (c : CId) (q : Profile) (i : Nat) :
    List Value → Option (List Val)
  | [] => some []
  | v :: vs => do
    let rest ← eraseKeptWith I str c q (i + 1) vs
    if I.kept c q i then return (← eraseValWith I str v) :: rest else return rest

/-- The `j`-th field. -/
def eraseNthWith (I : Input) (str : String → Option Val) : Nat → List Value → Option Val
  | _, [] => none
  | 0, v :: _ => eraseValWith I str v
  | j + 1, _ :: vs => eraseNthWith I str j vs

end

mutual

/-- No string literal occurs among a value's constructor fields, where erasure reads. -/
def strFree : Value → Bool
  | .str _ => false
  | .con _ _ _ fs => strFreeList fs
  | _ => true

def strFreeList : List Value → Bool
  | [] => true
  | v :: vs => strFree v && strFreeList vs

end

mutual

/-- On a value free of string literals, the image of a string literal is not read. -/
theorem eraseValWith_strFree (I : Input) (str str' : String → Option Val) :
    ∀ v : Value, strFree v = true → eraseValWith I str v = eraseValWith I str' v
  | .lit _, _ => rfl
  | .str _, h => by simp [strFree] at h
  | .irr .., _ => rfl
  | .clo .., _ => rfl
  | .pap .., _ => rfl
  | .con c ls _ fs, h => by
    simp only [strFree] at h
    simp only [eraseValWith, eraseNthWith_strFree I str str' _ fs h,
      eraseKeptWith_strFree I str str' c _ 0 fs h]

theorem eraseKeptWith_strFree (I : Input) (str str' : String → Option Val) (c : CId)
    (q : Profile) : ∀ (i : Nat) (fs : List Value), strFreeList fs = true →
      eraseKeptWith I str c q i fs = eraseKeptWith I str' c q i fs
  | _, [], _ => rfl
  | i, v :: vs, h => by
    simp only [strFreeList, Bool.and_eq_true] at h
    simp only [eraseKeptWith, eraseValWith_strFree I str str' v h.1,
      eraseKeptWith_strFree I str str' c q (i + 1) vs h.2]

theorem eraseNthWith_strFree (I : Input) (str str' : String → Option Val) :
    ∀ (j : Nat) (fs : List Value), strFreeList fs = true →
      eraseNthWith I str j fs = eraseNthWith I str' j fs
  | _, [], _ => rfl
  | 0, v :: _, h => by
    simp only [strFreeList, Bool.and_eq_true] at h
    simp only [eraseNthWith, eraseValWith_strFree I str str' v h.1]
  | j + 1, _ :: vs, h => by
    simp only [strFreeList, Bool.and_eq_true] at h
    simp only [eraseNthWith, eraseNthWith_strFree I str str' j vs h.2]

end

theorem strFree_mkWord {p : Src.Program} {w : Width} {n : Nat} {v : Value} (h : p.mkWord? w n = some v) :
    strFree v = true := by
  simp only [Src.Program.mkWord?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rfl

theorem strFree_mkList {p : Src.Program} {sα : Src.Slot} :
    ∀ {xs : List Value} {l : Value}, (∀ x ∈ xs, strFree x = true) → p.mkList? sα xs = some l →
      strFree l = true
  | [], l, _, h => by
    simp only [Src.Program.mkList?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  | x :: xs, l, hx, h => by
    simp only [Src.Program.mkList?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, tl, htl, rfl⟩ := h
    simp only [strFree, strFreeList, Bool.and_true, Bool.and_eq_true]
    exact ⟨hx x List.mem_cons_self,
      strFree_mkList (fun y hy => hx y (List.mem_cons_of_mem _ hy)) htl⟩

theorem strFree_byteTowers {p : Src.Program} :
    ∀ {bs : List UInt8} {xs : List Value}, bs.mapM (fun b => p.mkWord? .w8 b.toNat) = some xs →
      ∀ x ∈ xs, strFree x = true
  | [], xs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    intro x hx
    cases hx
  | b :: bs, xs, h => by
    rw [List.mapM_cons] at h
    cases hb : p.mkWord? .w8 b.toNat with
    | none => simp [hb] at h
    | some x =>
      cases hbs : bs.mapM (fun b => p.mkWord? .w8 b.toNat) with
      | none => simp [hb, hbs] at h
      | some xs' =>
        simp only [hb, hbs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact strFree_mkWord hb
        · exact strFree_byteTowers hbs y hy

/-- **A string literal's constructor form holds no string literal.** -/
theorem strExpand?_strFree {p : Src.Program} {s : String} {v : Value} (h : p.strExpand? s = some v) :
    strFree v = true := by
  unfold Src.Program.strExpand? at h
  split at h
  · next cs b _ hb =>
    cases h
    unfold Src.Program.strBytes? at hb
    split at hb
    · next cb u8 bytes _ _ hbytes =>
      have hx : ∀ x ∈ bytes, strFree x = true := strFree_byteTowers hbytes
      simp only [Src.Program.mkArray?, bind, Option.bind_eq_some_iff, pure, Option.map_eq_some_iff,
        Option.some.injEq] at hb
      obtain ⟨_, ⟨_, _, l, hl, rfl⟩, rfl⟩ := hb
      simp [strFree, strFreeList, strFree_mkList hx hl]
    · cases hb
  · cases h

/-- The erasure of a string literal. Where E9 reads it as its constructor form
(`Src.Program.strExpand?`): the native array of its UTF-8 bytes where `Input.strArrB` holds, which
that form erases to there; elsewhere that form's erasure. A literal E9 does not read is the literal
itself. -/
def Input.strImage (I : Input) (s : String) : Option Val :=
  match I.pinProg.strExpand? s with
  | some v =>
    if I.strArrB then some (.con .arr (s.toUTF8.toList.map fun b => .lit (.nat b.toNat)))
    else eraseValWith I (fun _ => none) v
  | none => some (.lit (.str s))

/-- Erasure of a value. -/
def eraseVal (I : Input) (v : Value) : Option Val := eraseValWith I I.strImage v

/-- The fields of constructor `c` kept at `q`, from index `i`. -/
def eraseKept (I : Input) (c : CId) (q : Profile) (i : Nat) (fs : List Value) :
    Option (List Val) :=
  eraseKeptWith I I.strImage c q i fs

/-- The `j`-th field. -/
def eraseNth (I : Input) (j : Nat) (fs : List Value) : Option Val := eraseNthWith I I.strImage j fs

/-! ## Equations of `eraseVal`, `eraseKept` and `eraseNth` -/

section Eqns

variable (I : Input)

theorem eraseVal_eq_lit (n : Nat) : eraseVal I (.lit n) = some (.lit (.nat n)) := rfl

theorem eraseVal_eq_str (s : String) : eraseVal I (.str s) = I.strImage s := rfl

theorem eraseVal_eq_irr (t : Option Src.Term) (ρ : List Src.Slot) (ls : Levels) :
    eraseVal I (.irr t ρ ls) = some .box := rfl

theorem eraseVal_eq_clo (b : Src.Binder) (dom body : Src.Term) (ρ : List Src.Slot) (ls : Levels) :
    eraseVal I (.clo b dom body ρ ls) = none := rfl

theorem eraseVal_eq_pap (h : Src.Head) (ls : Levels) (args : List Src.Slot) :
    eraseVal I (.pap h ls args) = none := rfl

theorem eraseVal_eq_con (c : CId) (ls : Levels) (ps : List Src.Slot) (fs : List Value) :
    eraseVal I (.con c ls ps fs) =
      match I.decl? c with
      | some (.quot .ctor ..) => eraseNth I 0 fs
      | some (.ctor _ _ ind _ _ _ _) =>
        match I.unbox? ind (Profile.normalize (Src.profileOf ls) (I.lvls c)) with
        | some j => eraseNth I j fs
        | none =>
          if I.hasArray && I.known.arrayMk == some c then
            match fs with
            | [] => none
            | [_] =>
              if ls == [0] then
                match I.known.listNil, I.known.listCons with
                | some cNil, some cCons =>
                  (eraseNth I 0 fs).bind fun l' =>
                    (Val.asList (.src cNil) (.src cCons) l').map (.con .arr)
                | _, _ => none
              else none
            | _ :: _ :: _ => none
          else (eraseKept I c (Profile.normalize (Src.profileOf ls) (I.lvls c)) 0 fs).map
              (.con (I.ctorKey c))
      | _ => none := by
  cases fs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest' => rfl

theorem eraseKept_eq_nil (c : CId) (q : Profile) (i : Nat) : eraseKept I c q i [] = some [] := rfl

theorem eraseKept_eq_cons (c : CId) (q : Profile) (i : Nat) (v : Value) (vs : List Value) :
    eraseKept I c q i (v :: vs) = do
      let rest ← eraseKept I c q (i + 1) vs
      if I.kept c q i then return (← eraseVal I v) :: rest else return rest := rfl

theorem eraseNth_eq_nil (j : Nat) : eraseNth I j [] = none := rfl

theorem eraseNth_eq_zero (v : Value) (vs : List Value) : eraseNth I 0 (v :: vs) = eraseVal I v :=
  rfl

theorem eraseNth_eq_succ (j : Nat) (v : Value) (vs : List Value) :
    eraseNth I (j + 1) (v :: vs) = eraseNth I j vs := rfl

/-- Off `Input.strArrB`, a string literal E9 reads as its constructor form erases as that form. -/
theorem strImage_of_form {s : String} {v : Value} (h : I.pinProg.strExpand? s = some v)
    (hs : I.strArrB = false) : I.strImage s = eraseVal I v := by
  rw [Input.strImage, h, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact eraseValWith_strFree I _ _ v (strExpand?_strFree h)

end Eqns

end IxCC.Lam.Erase
