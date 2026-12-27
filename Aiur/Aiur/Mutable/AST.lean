import Std
import Aiur.AST
import Aiur.Declarations
import Aiur.ExceptFacts
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Monad

/-! # Mutable Aiur AST, Layouts, and Wire Encoding (`Aiur.Mutable.AST`)

Core syntax, type layouts, values, patterns, expressions, programs, embeddings
from pure `Aiur`, and certified wire-format roundtrip proofs for Mutable Aiur.
-/

namespace Aiur.Mutable

/-- Types of Mutable Aiur, extending `Aiur.Ty` with mutable RAM pointers `mutPtr`
and mutable RAM slices `mutSlice`. -/
inductive MutTy where
  | field
  | tuple (items : List MutTy)
  | ptr (target : MutTy)
  | mutPtr (target : MutTy)
  | mutSlice (target : MutTy)
  | enum (name : String)
  deriving Repr

mutual
  def MutTy.decEq : (left right : MutTy) → Decidable (left = right)
    | .field, .field => .isTrue rfl
    | .tuple xs, .tuple ys =>
        match MutTy.listDecEq xs ys with
        | .isTrue h => .isTrue (congrArg MutTy.tuple h)
        | .isFalse h => .isFalse (fun eq => h (MutTy.tuple.inj eq))
    | .ptr x, .ptr y =>
        match MutTy.decEq x y with
        | .isTrue h => .isTrue (congrArg MutTy.ptr h)
        | .isFalse h => .isFalse (fun eq => h (MutTy.ptr.inj eq))
    | .mutPtr x, .mutPtr y =>
        match MutTy.decEq x y with
        | .isTrue h => .isTrue (congrArg MutTy.mutPtr h)
        | .isFalse h => .isFalse (fun eq => h (MutTy.mutPtr.inj eq))
    | .mutSlice x, .mutSlice y =>
        match MutTy.decEq x y with
        | .isTrue h => .isTrue (congrArg MutTy.mutSlice h)
        | .isFalse h => .isFalse (fun eq => h (MutTy.mutSlice.inj eq))
    | .enum x, .enum y =>
        if h : x = y then .isTrue (by cases h; rfl)
        else .isFalse (fun eq => h (MutTy.enum.inj eq))
    | .field, .tuple _ | .field, .ptr _ | .field, .mutPtr _ | .field, .mutSlice _ | .field, .enum _ |
      .tuple _, .field | .tuple _, .ptr _ | .tuple _, .mutPtr _ | .tuple _, .mutSlice _ | .tuple _, .enum _ |
      .ptr _, .field | .ptr _, .tuple _ | .ptr _, .mutPtr _ | .ptr _, .mutSlice _ | .ptr _, .enum _ |
      .mutPtr _, .field | .mutPtr _, .tuple _ | .mutPtr _, .ptr _ | .mutPtr _, .mutSlice _ | .mutPtr _, .enum _ |
      .mutSlice _, .field | .mutSlice _, .tuple _ | .mutSlice _, .ptr _ | .mutSlice _, .mutPtr _ | .mutSlice _, .enum _ |
      .enum _, .field | .enum _, .tuple _ | .enum _, .ptr _ | .enum _, .mutPtr _ | .enum _, .mutSlice _ =>
        .isFalse (by intro h; cases h)
  termination_by left _ => sizeOf left

  def MutTy.listDecEq : (left right : List MutTy) → Decidable (left = right)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro h; cases h)
    | _ :: _, [] => .isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match MutTy.decEq x y, MutTy.listDecEq xs ys with
        | .isTrue h, .isTrue hs => .isTrue (by cases h; cases hs; rfl)
        | .isFalse h, _ => .isFalse (fun eq => h (List.cons.inj eq).1)
        | _, .isFalse h => .isFalse (fun eq => h (List.cons.inj eq).2)
  termination_by left _ => sizeOf left
end

instance : DecidableEq MutTy := MutTy.decEq

structure MutConstructorDecl where
  name : String
  fields : List MutTy
  deriving Repr, BEq, DecidableEq

structure MutEnumDecl where
  name : String
  constructors : List MutConstructorDecl
  deriving Repr, BEq, DecidableEq

abbrev MutDeclarations := List MutEnumDecl

def MutDeclarations.findEnum? (decls : MutDeclarations) (name : String) : Option MutEnumDecl :=
  decls.find? (·.name == name)

def MutDeclarations.findConstructor? (decls : MutDeclarations) (name constructor : String) :
    Option MutConstructorDecl := do
  let decl ← decls.findEnum? name
  decl.constructors.find? (·.name == constructor)

/-- Finite inline layout; `ptr` and `mutPtr` occupy 1 field column, and `mutSlice` occupies
2 field columns (`[base, len]`). -/
inductive MutLayout where
  | field
  | ptr (target : MutTy)
  | mutPtr (target : MutTy)
  | mutSlice (target : MutTy)
  | tuple (items : List MutLayout)
  | enum (name : String) (constructors : List (String × MutLayout))
  deriving Repr

mutual
  def MutLayout.beq : MutLayout → MutLayout → Bool
    | .field, .field => true
    | .ptr t, .ptr u => t == u
    | .mutPtr t, .mutPtr u => t == u
    | .mutSlice t, .mutSlice u => t == u
    | .tuple xs, .tuple ys => MutLayout.listBeq xs ys
    | .enum n cs, .enum n' cs' => n == n' && MutLayout.ctorListBeq cs cs'
    | _, _ => false
  termination_by left _ => sizeOf left

  def MutLayout.listBeq : List MutLayout → List MutLayout → Bool
    | [], [] => true
    | x :: xs, y :: ys => MutLayout.beq x y && MutLayout.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left

  def MutLayout.ctorListBeq : List (String × MutLayout) → List (String × MutLayout) → Bool
    | [], [] => true
    | (n, l) :: xs, (n', l') :: ys => n == n' && MutLayout.beq l l' && MutLayout.ctorListBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left
end

instance : BEq MutLayout := ⟨MutLayout.beq⟩

def MutLayout.type : MutLayout → MutTy
  | .field => .field
  | .ptr target => .ptr target
  | .mutPtr target => .mutPtr target
  | .mutSlice target => .mutSlice target
  | .tuple items => .tuple (items.map MutLayout.type)
  | .enum name _ => .enum name
termination_by layout => sizeOf layout

def MutLayout.tagWidth (count : Nat) : Nat := if count = 1 then 0 else 1

def MutLayout.enumWords (count : Nat) (tag : α) (payload : List α) : List α :=
  if count = 1 then payload else tag :: payload

def MutLayout.enumParts (count : Nat) (zero : α) (words : List α) : Option (α × List α) :=
  if count = 1 then some (zero, words) else
    match words with | [] => none | tag :: payload => some (tag, payload)

@[simp] theorem MutLayout.enumWords_length (count : Nat) (tag : α) (payload : List α) :
    (enumWords count tag payload).length = tagWidth count + payload.length := by
  simp [enumWords, tagWidth]; split <;> simp [Nat.add_comm]

theorem MutLayout.enumParts_words {count : Nat} {zero tag : α} {words payload : List α}
    (parts : enumParts count zero words = some (tag, payload)) :
    enumWords count tag payload = words := by
  unfold enumParts at parts
  split at parts
  · cases parts; simp [enumWords, *]
  · cases words <;> simp_all [enumWords]

theorem MutLayout.enumParts_enumWords {count : Nat} {zero tag : α} (payload : List α)
    (implicit : count = 1 → tag = zero) :
    enumParts count zero (enumWords count tag payload) = some (tag, payload) := by
  unfold enumParts enumWords
  split <;> simp_all

def MutLayout.width : MutLayout → Nat
  | .field | .ptr _ | .mutPtr _ => 1
  | .mutSlice _ => 2
  | .tuple items => (items.map MutLayout.width).sum
  | .enum _ constructors => MutLayout.tagWidth constructors.length +
      ((constructors.map fun c => c.2.width).foldr max 0)
termination_by layout => sizeOf layout
decreasing_by
  all_goals simp_wf
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    first | omega | cases ‹String × MutLayout›; simp_all only [Prod.mk.sizeOf_spec]; omega

def MutLayout.payloadWidth (constructors : List (String × MutLayout)) : Nat :=
  (constructors.map (fun c => c.2.width)).foldr max 0

@[simp] theorem MutLayout.payloadWidth_nil : MutLayout.payloadWidth [] = 0 := rfl

@[simp] theorem MutLayout.payloadWidth_cons (name : String) (layout : MutLayout)
    (rest : List (String × MutLayout)) :
    MutLayout.payloadWidth ((name, layout) :: rest) = max layout.width (MutLayout.payloadWidth rest) := rfl

/-- True iff no immutable pointer, mutable pointer, or mutable slice appears anywhere in the layout. -/
def MutLayout.pointerFree : MutLayout → Bool
  | .field => true
  | .ptr _ | .mutPtr _ | .mutSlice _ => false
  | .tuple items => (items.map MutLayout.pointerFree).all id
  | .enum _ constructors => (constructors.map (fun ctor => ctor.2.pointerFree)).all id
termination_by layout => sizeOf layout
decreasing_by
  all_goals simp_wf
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    first | omega | cases ‹String × MutLayout›; simp_all only [Prod.mk.sizeOf_spec]; omega

def MutTy.checkNames (decls : MutDeclarations) : MutTy → Except Aiur.DeclError Unit
  | .field => .ok ()
  | .ptr target => target.checkNames decls
  | .mutPtr target => target.checkNames decls
  | .mutSlice target => target.checkNames decls
  | .tuple items => do
      for item in items do item.checkNames decls
  | .enum name =>
      if (decls.findEnum? name).isSome then .ok () else .error (.unknownType name)
termination_by type => sizeOf type

def MutTy.layoutWith (resolve : String → Except Aiur.DeclError MutLayout) :
    MutTy → Except Aiur.DeclError MutLayout
  | .field => .ok .field
  | .ptr target => .ok (.ptr target)
  | .mutPtr target => .ok (.mutPtr target)
  | .mutSlice target => .ok (.mutSlice target)
  | .tuple items => return .tuple (← items.mapM (MutTy.layoutWith resolve))
  | .enum name => resolve name
termination_by type => sizeOf type

def MutDeclarations.expand (decls : MutDeclarations) :
    Nat → MutTy → Except Aiur.DeclError MutLayout
  | 0, type => type.layoutWith (fun name => .error (.inlineRecursion name))
  | depth + 1, type => type.layoutWith fun name => do
      let some decl := decls.findEnum? name | throw (.unknownType name)
      let constructors ← decl.constructors.mapM fun ctor => do
        return (ctor.name, MutLayout.tuple (← ctor.fields.mapM (decls.expand depth)))
      return .enum name constructors

def MutDeclarations.layout (decls : MutDeclarations) (type : MutTy) :
    Except Aiur.DeclError MutLayout := do
  type.checkNames decls
  decls.expand (decls.length + 1) type

/-- Public inputs, hints, assertions, tables, and maps forbid both `ptr` and `mutPtr`. -/
def MutTy.pointerFree (decls : MutDeclarations) (type : MutTy) : Bool :=
  match decls.layout type with
  | .ok layout => layout.pointerFree
  | .error _ => false

theorem MutTy.pointerFree_ptr (decls : MutDeclarations) (target : MutTy) :
    (MutTy.ptr target).pointerFree decls = false := by
  unfold MutTy.pointerFree MutDeclarations.layout
  cases h : target.checkNames decls with
  | error _ => simp [MutTy.checkNames, h, bind, Except.bind]
  | ok u => cases u; simp [MutTy.checkNames, h, MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, bind, Except.bind]

theorem MutTy.pointerFree_mutPtr (decls : MutDeclarations) (target : MutTy) :
    (MutTy.mutPtr target).pointerFree decls = false := by
  unfold MutTy.pointerFree MutDeclarations.layout
  cases h : target.checkNames decls with
  | error _ => simp [MutTy.checkNames, h, bind, Except.bind]
  | ok u => cases u; simp [MutTy.checkNames, h, MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, bind, Except.bind]

theorem MutTy.pointerFree_mutSlice (decls : MutDeclarations) (target : MutTy) :
    (MutTy.mutSlice target).pointerFree decls = false := by
  unfold MutTy.pointerFree MutDeclarations.layout
  cases h : target.checkNames decls with
  | error _ => simp [MutTy.checkNames, h, bind, Except.bind]
  | ok u => cases u; simp [MutTy.checkNames, h, MutDeclarations.expand, MutTy.layoutWith, MutLayout.pointerFree, bind, Except.bind]

def checkMutEnum (decls : MutDeclarations) (decl : MutEnumDecl) : Except Aiur.DeclError Unit := do
  if decl.name = "Field" then throw (.reservedType decl.name)
  if decl.constructors.isEmpty then throw (.emptyEnum decl.name)
  if let some name := Aiur.duplicateName (decl.constructors.map MutConstructorDecl.name) [] then
    throw (.duplicateConstructor decl.name name)
  for ctor in decl.constructors do
    for type in ctor.fields do type.checkNames decls

def checkMutDeclarations (decls : MutDeclarations) : Except Aiur.DeclError Unit := do
  if let some name := Aiur.duplicateName (decls.map MutEnumDecl.name) [] then
    throw (.duplicateEnum name)
  for decl in decls do checkMutEnum decls decl
  for decl in decls do
    let _ ← decls.layout (.enum decl.name)

/-! ### Values and Constants -/

/-- A structured value with immutable ROM pointers (`ptr`), mutable RAM pointers (`mutPtr`),
and mutable RAM slices (`mutSlice`). -/
inductive MutValue (α : Type) (Address : Type := α) where
  | field (value : α)
  | tuple (items : List (MutValue α Address))
  | ptr (target : MutTy) (address : Address)
  | mutPtr (target : MutTy) (address : Address)
  | mutSlice (target : MutTy) (base : Address) (len : Address)
  | construct (enumName constructor : String) (args : List (MutValue α Address))
  deriving Repr

mutual
  def MutValue.beq [BEq α] [BEq Address] : MutValue α Address → MutValue α Address → Bool
    | .field x, .field y => x == y
    | .tuple xs, .tuple ys => MutValue.listBeq xs ys
    | .ptr t x, .ptr u y => t == u && x == y
    | .mutPtr t x, .mutPtr u y => t == u && x == y
    | .mutSlice t b l, .mutSlice u b' l' => t == u && b == b' && l == l'
    | .construct e c xs, .construct e' c' ys => e == e' && c == c' && MutValue.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left

  def MutValue.listBeq [BEq α] [BEq Address] :
      List (MutValue α Address) → List (MutValue α Address) → Bool
    | [], [] => true
    | x :: xs, y :: ys => MutValue.beq x y && MutValue.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left
end

instance [BEq α] [BEq Address] : BEq (MutValue α Address) := ⟨MutValue.beq⟩

mutual
  def MutValue.decEq [DecidableEq α] [DecidableEq Address] :
      (left right : MutValue α Address) → Decidable (left = right)
    | .field x, .field y =>
        if h : x = y then .isTrue (by cases h; rfl)
        else .isFalse (fun eq => h (MutValue.field.inj eq))
    | .tuple xs, .tuple ys =>
        match MutValue.listDecEq xs ys with
        | .isTrue h => .isTrue (congrArg MutValue.tuple h)
        | .isFalse h => .isFalse (fun eq => h (MutValue.tuple.inj eq))
    | .ptr t x, .ptr u y =>
        if h : t = u ∧ x = y then .isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
        else .isFalse (fun eq => h (MutValue.ptr.inj eq))
    | .mutPtr t x, .mutPtr u y =>
        if h : t = u ∧ x = y then .isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
        else .isFalse (fun eq => h (MutValue.mutPtr.inj eq))
    | .mutSlice t b l, .mutSlice u b' l' =>
        if h : t = u ∧ b = b' ∧ l = l' then
          .isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
        else .isFalse (fun eq => h (MutValue.mutSlice.inj eq))
    | .construct e c xs, .construct e' c' ys =>
        if h : e = e' ∧ c = c' then
          match MutValue.listDecEq xs ys with
          | .isTrue hs => .isTrue (by rcases h with ⟨rfl, rfl⟩; cases hs; rfl)
          | .isFalse hs => .isFalse (fun eq => hs (MutValue.construct.inj eq).2.2)
        else .isFalse (fun eq => h ⟨(MutValue.construct.inj eq).1, (MutValue.construct.inj eq).2.1⟩)
    | .field _, .tuple _ | .field _, .ptr _ _ | .field _, .mutPtr _ _ | .field _, .mutSlice _ _ _ | .field _, .construct _ _ _ |
      .tuple _, .field _ | .tuple _, .ptr _ _ | .tuple _, .mutPtr _ _ | .tuple _, .mutSlice _ _ _ | .tuple _, .construct _ _ _ |
      .ptr _ _, .field _ | .ptr _ _, .tuple _ | .ptr _ _, .mutPtr _ _ | .ptr _ _, .mutSlice _ _ _ | .ptr _ _, .construct _ _ _ |
      .mutPtr _ _, .field _ | .mutPtr _ _, .tuple _ | .mutPtr _ _, .ptr _ _ | .mutPtr _ _, .mutSlice _ _ _ | .mutPtr _ _, .construct _ _ _ |
      .mutSlice _ _ _, .field _ | .mutSlice _ _ _, .tuple _ | .mutSlice _ _ _, .ptr _ _ | .mutSlice _ _ _, .mutPtr _ _ | .mutSlice _ _ _, .construct _ _ _ |
      .construct _ _ _, .field _ | .construct _ _ _, .tuple _ | .construct _ _ _, .ptr _ _ | .construct _ _ _, .mutPtr _ _ | .construct _ _ _, .mutSlice _ _ _ =>
        .isFalse (by intro h; cases h)
  termination_by left _ => sizeOf left

  def MutValue.listDecEq [DecidableEq α] [DecidableEq Address] :
      (left right : List (MutValue α Address)) → Decidable (left = right)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro h; cases h)
    | _ :: _, [] => .isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match MutValue.decEq x y, MutValue.listDecEq xs ys with
        | .isTrue h, .isTrue hs => .isTrue (by cases h; cases hs; rfl)
        | .isFalse h, _ => .isFalse (fun eq => h (List.cons.inj eq).1)
        | _, .isFalse h => .isFalse (fun eq => h (List.cons.inj eq).2)
  termination_by left _ => sizeOf left
end

instance [DecidableEq α] [DecidableEq Address] : DecidableEq (MutValue α Address) := MutValue.decEq

def MutValue.type : MutValue α Address → MutTy
  | .field _ => .field
  | .tuple items => .tuple (items.map MutValue.type)
  | .ptr target _ => .ptr target
  | .mutPtr target _ => .mutPtr target
  | .mutSlice target _ _ => .mutSlice target
  | .construct name _ _ => .enum name
termination_by value => sizeOf value

def MutValue.map (f : α → β) : MutValue α → MutValue β
  | .field x => .field (f x)
  | .tuple items => .tuple (items.map (MutValue.map f))
  | .ptr target address => .ptr target (f address)
  | .mutPtr target address => .mutPtr target (f address)
  | .mutSlice target base len => .mutSlice target (f base) (f len)
  | .construct name ctor args => .construct name ctor (args.map (MutValue.map f))
termination_by value => sizeOf value

def MutValue.mapAddress (f : A → B) : MutValue F A → MutValue F B
  | .field x => .field x
  | .tuple items => .tuple (items.map (MutValue.mapAddress f))
  | .ptr target address => .ptr target (f address)
  | .mutPtr target address => .mutPtr target (f address)
  | .mutSlice target base len => .mutSlice target (f base) (f len)
  | .construct name ctor args => .construct name ctor (args.map (MutValue.mapAddress f))
termination_by value => sizeOf value

def MutValue.flatten : MutValue α → List α
  | .field x => [x]
  | .tuple items => items.flatMap MutValue.flatten
  | .ptr _ address => [address]
  | .mutPtr _ address => [address]
  | .mutSlice _ base len => [base, len]
  | .construct _ _ args => args.flatMap MutValue.flatten
termination_by value => sizeOf value

def MutValue.addresses : MutValue α Address → List Address
  | .field _ => []
  | .tuple items => items.flatMap MutValue.addresses
  | .ptr _ address => [address]
  | .mutPtr _ address => [address]
  | .mutSlice _ base _ => [base]
  | .construct _ _ args => args.flatMap MutValue.addresses
termination_by value => sizeOf value

def MutValue.pointerFree : MutValue α Address → Bool
  | .field _ => true
  | .tuple items => (items.map MutValue.pointerFree).all id
  | .ptr _ _ => false
  | .mutPtr _ _ => false
  | .mutSlice _ _ _ => false
  | .construct _ _ args => (args.map MutValue.pointerFree).all id
termination_by value => sizeOf value

def MutValue.wellFormed (decls : MutDeclarations) : MutValue F Address → Bool
  | .field _ => true
  | .ptr _ _ => true
  | .mutPtr _ _ => true
  | .mutSlice _ _ _ => true
  | .tuple values => (values.map (MutValue.wellFormed decls)).all id
  | .construct name ctor values =>
      match decls.findConstructor? name ctor with
      | none => false
      | some definition =>
          decide (values.map MutValue.type = definition.fields) &&
            (values.map (MutValue.wellFormed decls)).all id
termination_by value => sizeOf value

def MutValue.hasType (decls : MutDeclarations) (value : MutValue F Address) (type : MutTy) : Bool :=
  decide (value.type = type) && value.wellFormed decls

def MutValue.WellTyped (decls : MutDeclarations) (value : MutValue F Address) (type : MutTy) : Prop :=
  value.hasType decls type = true

instance [OfNat α n] : OfNat (MutValue α Address) n := ⟨.field (OfNat.ofNat n)⟩

abbrev MutSourceValue (F : Type) := MutValue F Nat

abbrev MutConstant (α : Type) := MutValue α Empty

def MutConstant.toValue (value : MutConstant α) : MutValue α Address :=
  value.mapAddress Empty.elim

def MutConstant.map (f : α → β) : MutConstant α → MutConstant β
  | .field value => .field (f value)
  | .tuple items => .tuple (items.map (MutConstant.map f))
  | .construct name ctor args => .construct name ctor (args.map (MutConstant.map f))
  | .ptr _ address => nomatch address
  | .mutPtr _ address => nomatch address
  | .mutSlice _ base _ => nomatch base
termination_by value => sizeOf value

def MutValue.toConstant? : MutValue α Address → Option (MutConstant α)
  | .field value => some (.field value)
  | .tuple items => (.tuple ·) <$> items.mapM MutValue.toConstant?
  | .construct name ctor args => (.construct name ctor ·) <$> args.mapM MutValue.toConstant?
  | .ptr _ _ => none
  | .mutPtr _ _ => none
  | .mutSlice _ _ _ => none
termination_by value => sizeOf value

@[simp] theorem MutValue.wellFormed_field (decls : MutDeclarations) (x : F) :
    (@MutValue.field F A x).wellFormed decls = true := by simp [wellFormed]

@[simp] theorem MutValue.wellFormed_ptr (decls : MutDeclarations) (target : MutTy) (x : A) :
    (@MutValue.ptr F A target x).wellFormed decls = true := by simp [wellFormed]

@[simp] theorem MutValue.wellFormed_mutPtr (decls : MutDeclarations) (target : MutTy) (x : A) :
    (@MutValue.mutPtr F A target x).wellFormed decls = true := by simp [wellFormed]

@[simp] theorem MutValue.wellFormed_mutSlice (decls : MutDeclarations) (target : MutTy) (base len : A) :
    (@MutValue.mutSlice F A target base len).wellFormed decls = true := by simp [wellFormed]

@[simp] theorem MutValue.wellFormed_tuple (decls : MutDeclarations) (values : List (MutValue F A)) :
    (.tuple values : MutValue F A).wellFormed decls = true ↔
      ∀ value ∈ values, value.wellFormed decls = true := by
  simp [wellFormed]

theorem MutValue.wellFormed_construct (decls : MutDeclarations) (name ctor : String)
    (values : List (MutValue F A)) :
    (.construct name ctor values : MutValue F A).wellFormed decls = true ↔
      ∃ definition, decls.findConstructor? name ctor = some definition ∧
        values.map MutValue.type = definition.fields ∧
        ∀ value ∈ values, value.wellFormed decls = true := by
  cases found : decls.findConstructor? name ctor <;> simp [wellFormed, found]

@[simp] theorem MutValue.type_mapAddress (encode : A → B) (value : MutValue F A) :
    (value.mapAddress encode).type = value.type := by
  cases value with
  | field | ptr | mutPtr | mutSlice | construct => simp [MutValue.mapAddress, MutValue.type]
  | tuple values =>
      simp only [MutValue.mapAddress, MutValue.type, List.map_map, MutTy.tuple.injEq]
      apply List.map_congr_left
      intro value member
      exact MutValue.type_mapAddress encode value
termination_by sizeOf value
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  omega

@[simp] theorem MutValue.wellFormed_mapAddress (decls : MutDeclarations) (encode : A → B)
    (value : MutValue F A) :
    (value.mapAddress encode).wellFormed decls = value.wellFormed decls := by
  cases value with
  | field | ptr | mutPtr | mutSlice => simp [MutValue.mapAddress]
  | tuple values =>
      simp only [MutValue.mapAddress, MutValue.wellFormed, List.map_map]
      congr 1
      apply List.map_congr_left
      intro value _
      exact MutValue.wellFormed_mapAddress decls encode value
  | construct name ctor values =>
      simp only [MutValue.mapAddress, MutValue.wellFormed]
      cases decls.findConstructor? name ctor with
      | none => rfl
      | some definition =>
          simp only [List.map_map, Function.comp_def, MutValue.type_mapAddress]
          congr 2
          apply List.map_congr_left
          intro value _
          exact MutValue.wellFormed_mapAddress decls encode value
termination_by sizeOf value

@[simp] theorem MutValue.pointerFree_mapAddress (encode : A → B) (value : MutValue F A) :
    (value.mapAddress encode).pointerFree = value.pointerFree := by
  cases value with
  | field | ptr | mutPtr | mutSlice => simp only [MutValue.mapAddress, MutValue.pointerFree]
  | tuple values | construct _ _ values =>
      simp only [MutValue.mapAddress, MutValue.pointerFree, List.map_map, Function.comp_def]
      apply congrArg (fun values : List Bool => values.all id)
      exact List.map_congr_left (fun v _ => MutValue.pointerFree_mapAddress encode v)
termination_by sizeOf value

@[simp] theorem MutConstant.toValue_type (value : MutConstant F) :
    (value.toValue : MutValue F A).type = value.type :=
  MutValue.type_mapAddress Empty.elim value

@[simp] theorem MutConstant.toValue_wellFormed (decls : MutDeclarations) (value : MutConstant F) :
    (value.toValue : MutValue F A).wellFormed decls = value.wellFormed decls :=
  MutValue.wellFormed_mapAddress decls Empty.elim value

@[simp] theorem MutConstant.toValue_pointerFree (value : MutConstant F) :
    (value.toValue : MutValue F A).pointerFree = true := by
  cases value with
  | field => simp [MutConstant.toValue, MutValue.mapAddress, MutValue.pointerFree]
  | ptr _ address => exact Empty.elim address
  | mutPtr _ address => exact Empty.elim address
  | mutSlice _ base _ => exact Empty.elim base
  | tuple items | construct _ _ items =>
      simp only [MutConstant.toValue, MutValue.mapAddress, MutValue.pointerFree, List.map_map,
        List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro value _
      exact MutConstant.toValue_pointerFree value
termination_by sizeOf value

/-! ### Patterns -/

inductive MutPattern (α : Type) where
  | literal (value : α)
  | wildcard
  | bind (name : String)
  | tuple (items : List (MutPattern α))
  | construct (enumName constructor : String) (args : List (MutPattern α))
  deriving Repr

mutual
  def MutPattern.beq [BEq α] : MutPattern α → MutPattern α → Bool
    | .literal x, .literal y => x == y
    | .wildcard, .wildcard => true
    | .bind x, .bind y => x == y
    | .tuple xs, .tuple ys => MutPattern.listBeq xs ys
    | .construct e c xs, .construct e' c' ys => e == e' && c == c' && MutPattern.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left

  def MutPattern.listBeq [BEq α] : List (MutPattern α) → List (MutPattern α) → Bool
    | [], [] => true
    | x :: xs, y :: ys => MutPattern.beq x y && MutPattern.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left
end

instance [BEq α] : BEq (MutPattern α) := ⟨MutPattern.beq⟩

mutual
  def MutPattern.decEq [DecidableEq α] : (left right : MutPattern α) → Decidable (left = right)
    | .literal x, .literal y =>
        if h : x = y then .isTrue (by cases h; rfl)
        else .isFalse (fun eq => h (MutPattern.literal.inj eq))
    | .wildcard, .wildcard => .isTrue rfl
    | .bind x, .bind y =>
        if h : x = y then .isTrue (by cases h; rfl)
        else .isFalse (fun eq => h (MutPattern.bind.inj eq))
    | .tuple xs, .tuple ys =>
        match MutPattern.listDecEq xs ys with
        | .isTrue h => .isTrue (congrArg MutPattern.tuple h)
        | .isFalse h => .isFalse (fun eq => h (MutPattern.tuple.inj eq))
    | .construct e c xs, .construct e' c' ys =>
        if h : e = e' ∧ c = c' then
          match MutPattern.listDecEq xs ys with
          | .isTrue hs => .isTrue (by rcases h with ⟨rfl, rfl⟩; cases hs; rfl)
          | .isFalse hs => .isFalse (fun eq => hs (MutPattern.construct.inj eq).2.2)
        else .isFalse (fun eq => h ⟨(MutPattern.construct.inj eq).1, (MutPattern.construct.inj eq).2.1⟩)
    | .literal _, .wildcard | .literal _, .bind _ | .literal _, .tuple _ | .literal _, .construct _ _ _ |
      .wildcard, .literal _ | .wildcard, .bind _ | .wildcard, .tuple _ | .wildcard, .construct _ _ _ |
      .bind _, .literal _ | .bind _, .wildcard | .bind _, .tuple _ | .bind _, .construct _ _ _ |
      .tuple _, .literal _ | .tuple _, .wildcard | .tuple _, .bind _ | .tuple _, .construct _ _ _ |
      .construct _ _ _, .literal _ | .construct _ _ _, .wildcard | .construct _ _ _, .bind _ | .construct _ _ _, .tuple _ =>
        .isFalse (by intro h; cases h)
  termination_by left _ => sizeOf left

  def MutPattern.listDecEq [DecidableEq α] :
      (left right : List (MutPattern α)) → Decidable (left = right)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro h; cases h)
    | _ :: _, [] => .isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match MutPattern.decEq x y, MutPattern.listDecEq xs ys with
        | .isTrue h, .isTrue hs => .isTrue (by cases h; cases hs; rfl)
        | .isFalse h, _ => .isFalse (fun eq => h (List.cons.inj eq).1)
        | _, .isFalse h => .isFalse (fun eq => h (List.cons.inj eq).2)
  termination_by left _ => sizeOf left
end

instance [DecidableEq α] : DecidableEq (MutPattern α) := MutPattern.decEq

def MutPattern.map (f : α → β) : MutPattern α → MutPattern β
  | .literal x => .literal (f x)
  | .wildcard => .wildcard
  | .bind name => .bind name
  | .tuple items => .tuple (items.map (MutPattern.map f))
  | .construct name ctor args => .construct name ctor (args.map (MutPattern.map f))
termination_by pattern => sizeOf pattern

def MutPattern.irrefutable (decls : MutDeclarations) : MutPattern α → Bool
  | .literal _ => false
  | .wildcard | .bind _ => true
  | .tuple items => (items.map (MutPattern.irrefutable decls)).all id
  | .construct name ctor args =>
      match decls.findEnum? name with
      | some ⟨_, [only]⟩ => only.name == ctor && (args.map (MutPattern.irrefutable decls)).all id
      | _ => false
termination_by pattern => sizeOf pattern

def MutPattern.condition : MutPattern α → MutPattern α
  | .bind _ => .wildcard
  | .tuple items => .tuple (items.map MutPattern.condition)
  | .construct name ctor args => .construct name ctor (args.map MutPattern.condition)
  | pattern => pattern
termination_by pattern => sizeOf pattern

mutual
  /-- Match a value against a pattern and collect bindings in left-to-right order. -/
  def MutPattern.bindings [DecidableEq F] :
      MutPattern F → MutValue F Address → Option (List (String × MutValue F Address))
    | .literal x, .field y => if x = y then some [] else none
    | .wildcard, _ => some []
    | .bind name, value => some [(name, value)]
    | .tuple patterns, .tuple values => MutPattern.bindingsList patterns values
    | .construct name ctor patterns, .construct other ctor' values =>
        if name = other ∧ ctor = ctor' then MutPattern.bindingsList patterns values else none
    | _, _ => none
  termination_by pattern _ => sizeOf pattern

  def MutPattern.bindingsList [DecidableEq F] :
      List (MutPattern F) → List (MutValue F Address) → Option (List (String × MutValue F Address))
    | [], [] => some []
    | pattern :: patterns, value :: values => do
        return (← pattern.bindings value) ++ (← MutPattern.bindingsList patterns values)
    | _, _ => none
  termination_by patterns _ => sizeOf patterns
end

/-! ### Expressions, Functions, and Programs -/

inductive MutExpr (α : Type) where
  | literal (value : α)
  | var (name : String)
  | tuple (items : List (MutExpr α))
  | construct (enumName constructor : String) (args : List (MutExpr α))
  | project (value : MutExpr α) (index : Nat)
  | letValue (pattern : MutPattern α) (value body : MutExpr α)
  | store (value : MutExpr α)
  | load (pointer : MutExpr α)
  | alloc (value : MutExpr α)
  | read (pointer : MutExpr α)
  | write (pointer value : MutExpr α)
  | allocSlice (init : MutExpr α) (len : MutExpr α)
  | sliceLen (slice : MutExpr α)
  | sliceRead (slice : MutExpr α) (index : MutExpr α)
  | sliceWrite (slice : MutExpr α) (index : MutExpr α) (value : MutExpr α)
  | sliceSub (slice : MutExpr α) (start : MutExpr α) (len : MutExpr α)
  | hint (type : MutTy) (key : MutExpr α) (channel : String := "")
  | neg (value : MutExpr α)
  | binary (op : Aiur.BinOp) (left right : MutExpr α)
  | assertEq (assertion : Aiur.Assertion) (left right : MutExpr α)
  | ptrEq (left right : MutExpr α)
  | mutPtrEq (left right : MutExpr α)
  | call (function : String) (args : List (MutExpr α))
  | matchValue (scrutinee : MutExpr α) (arms : List (MutPattern α × MutExpr α))
  deriving Repr

mutual
  def MutExpr.beq [BEq α] : MutExpr α → MutExpr α → Bool
    | .literal x, .literal y => x == y
    | .var x, .var y => x == y
    | .tuple xs, .tuple ys => MutExpr.listBeq xs ys
    | .construct e c xs, .construct e' c' ys => e == e' && c == c' && MutExpr.listBeq xs ys
    | .project v i, .project v' i' => MutExpr.beq v v' && i == i'
    | .letValue p v b, .letValue p' v' b' => p == p' && MutExpr.beq v v' && MutExpr.beq b b'
    | .store v, .store v' => MutExpr.beq v v'
    | .load p, .load p' => MutExpr.beq p p'
    | .alloc v, .alloc v' => MutExpr.beq v v'
    | .read p, .read p' => MutExpr.beq p p'
    | .write p v, .write p' v' => MutExpr.beq p p' && MutExpr.beq v v'
    | .allocSlice i l, .allocSlice i' l' => MutExpr.beq i i' && MutExpr.beq l l'
    | .sliceLen s, .sliceLen s' => MutExpr.beq s s'
    | .sliceRead s i, .sliceRead s' i' => MutExpr.beq s s' && MutExpr.beq i i'
    | .sliceWrite s i v, .sliceWrite s' i' v' => MutExpr.beq s s' && MutExpr.beq i i' && MutExpr.beq v v'
    | .sliceSub s a l, .sliceSub s' a' l' => MutExpr.beq s s' && MutExpr.beq a a' && MutExpr.beq l l'
    | .hint t k c, .hint t' k' c' => t == t' && MutExpr.beq k k' && c == c'
    | .neg v, .neg v' => MutExpr.beq v v'
    | .binary op l r, .binary op' l' r' => op == op' && MutExpr.beq l l' && MutExpr.beq r r'
    | .assertEq a l r, .assertEq a' l' r' => a == a' && MutExpr.beq l l' && MutExpr.beq r r'
    | .ptrEq l r, .ptrEq l' r' => MutExpr.beq l l' && MutExpr.beq r r'
    | .mutPtrEq l r, .mutPtrEq l' r' => MutExpr.beq l l' && MutExpr.beq r r'
    | .call f xs, .call f' ys => f == f' && MutExpr.listBeq xs ys
    | .matchValue s arms, .matchValue s' arms' => MutExpr.beq s s' && MutExpr.armsBeq arms arms'
    | _, _ => false
  termination_by left _ => sizeOf left

  def MutExpr.listBeq [BEq α] : List (MutExpr α) → List (MutExpr α) → Bool
    | [], [] => true
    | x :: xs, y :: ys => MutExpr.beq x y && MutExpr.listBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left

  def MutExpr.armsBeq [BEq α] :
      List (MutPattern α × MutExpr α) → List (MutPattern α × MutExpr α) → Bool
    | [], [] => true
    | (p, e) :: xs, (p', e') :: ys => p == p' && MutExpr.beq e e' && MutExpr.armsBeq xs ys
    | _, _ => false
  termination_by left _ => sizeOf left
end

instance [BEq α] : BEq (MutExpr α) := ⟨MutExpr.beq⟩

def MutConstant.toExpr : MutConstant α → MutExpr α
  | .field value => .literal value
  | .tuple items => .tuple (items.map MutConstant.toExpr)
  | .construct name ctor args => .construct name ctor (args.map MutConstant.toExpr)
  | .ptr _ address => nomatch address
  | .mutPtr _ address => nomatch address
  | .mutSlice _ base _ => nomatch base
termination_by value => sizeOf value

def MutExpr.map (f : α → β) : MutExpr α → MutExpr β
  | .literal value => .literal (f value)
  | .var name => .var name
  | .tuple items => .tuple (items.map (MutExpr.map f))
  | .construct name ctor args => .construct name ctor (args.map (MutExpr.map f))
  | .project value index => .project (value.map f) index
  | .letValue pattern value body => .letValue (pattern.map f) (value.map f) (body.map f)
  | .store value => .store (value.map f)
  | .load pointer => .load (pointer.map f)
  | .alloc value => .alloc (value.map f)
  | .read pointer => .read (pointer.map f)
  | .write pointer value => .write (pointer.map f) (value.map f)
  | .allocSlice init len => .allocSlice (init.map f) (len.map f)
  | .sliceLen slice => .sliceLen (slice.map f)
  | .sliceRead slice index => .sliceRead (slice.map f) (index.map f)
  | .sliceWrite slice index value => .sliceWrite (slice.map f) (index.map f) (value.map f)
  | .sliceSub slice start len => .sliceSub (slice.map f) (start.map f) (len.map f)
  | .hint type key channel => .hint type (key.map f) channel
  | .neg value => .neg (value.map f)
  | .binary op left right => .binary op (left.map f) (right.map f)
  | .assertEq assertion left right => .assertEq assertion (left.map f) (right.map f)
  | .ptrEq left right => .ptrEq (left.map f) (right.map f)
  | .mutPtrEq left right => .mutPtrEq (left.map f) (right.map f)
  | .call name args => .call name (args.map (MutExpr.map f))
  | .matchValue scrutinee arms =>
      .matchValue (scrutinee.map f) (arms.map fun arm => (arm.1.map f, arm.2.map f))
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- Syntactic predicate for expressions containing no `hint` nodes. -/
def MutExpr.noHints : MutExpr α → Bool
  | .hint _ _ _ => false
  | .literal _ | .var _ => true
  | .tuple items | .construct _ _ items | .call _ items =>
      (items.map MutExpr.noHints).all id
  | .project value _ | .store value | .load value | .alloc value | .read value
  | .sliceLen value | .neg value =>
      value.noHints
  | .letValue _ value body | .write value body | .allocSlice value body
  | .sliceRead value body | .binary _ value body
  | .assertEq _ value body | .ptrEq value body | .mutPtrEq value body =>
      value.noHints && body.noHints
  | .sliceWrite a b c | .sliceSub a b c =>
      a.noHints && b.noHints && c.noHints
  | .matchValue value arms => value.noHints && (arms.map fun arm => arm.2.noHints).all id
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- Syntactic predicate excluding direct RAM operations
(`alloc`, `read`, `write`, `allocSlice`, `sliceRead`, `sliceWrite`). -/
def MutExpr.noMutOps : MutExpr α → Bool
  | .alloc _ | .read _ | .write _ _
  | .allocSlice _ _ | .sliceRead _ _ | .sliceWrite _ _ _ => false
  | .literal _ | .var _ => true
  | .tuple items | .construct _ _ items | .call _ items =>
      (items.map MutExpr.noMutOps).all id
  | .project value _ | .store value | .load value | .sliceLen value | .neg value | .hint _ value _ =>
      value.noMutOps
  | .letValue _ value body | .binary _ value body | .assertEq _ value body
  | .ptrEq value body | .mutPtrEq value body =>
      value.noMutOps && body.noMutOps
  | .sliceSub a b c =>
      a.noMutOps && b.noMutOps && c.noMutOps
  | .matchValue value arms => value.noMutOps && (arms.map fun arm => arm.2.noMutOps).all id
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

structure MutTable (α : Type) where
  name : String
  rowType : MutTy
  rows : List (MutConstant α)
  deriving Repr, BEq

structure MutMapDecl where
  name : String
  params : List (String × MutTy)
  result : MutTy
  input : String
  output : String
  deriving Repr, BEq, DecidableEq

structure MutSignature where
  params : List (String × MutTy)
  result : MutTy
  isMutable : Bool := false
  deriving Repr, BEq, DecidableEq

structure MutFunction (α : Type) where
  name : String
  params : List (String × MutTy)
  result : MutTy
  body : MutExpr α
  isMutable : Bool := false
  deriving Repr, BEq

structure MutProgram (α : Type) where
  functions : List (MutFunction α)
  enums : MutDeclarations := []
  tables : List (MutTable α) := []
  maps : List MutMapDecl := []
  noMemoize : Bool := false
  deriving Repr, BEq

def MutProgram.findFunction? (program : MutProgram α) (name : String) : Option (MutFunction α) :=
  program.functions.find? (·.name == name)

def MutProgram.findTable? (program : MutProgram α) (name : String) : Option (MutTable α) :=
  program.tables.find? (·.name == name)

def MutProgram.findMap? (program : MutProgram α) (name : String) : Option MutMapDecl :=
  program.maps.find? (·.name == name)

def MutProgram.findSignature? (program : MutProgram α) (name : String) : Option MutSignature :=
  match program.findFunction? name with
  | some fn => some ⟨fn.params, fn.result, fn.isMutable⟩
  | none => (program.findMap? name).map fun map => ⟨map.params, map.result, false⟩

def MutProgram.mapRows (program : MutProgram α) (map : MutMapDecl) :
    List (MutConstant α × MutConstant α) :=
  match program.findTable? map.input, program.findTable? map.output with
  | some inputs, some outputs => inputs.rows.zip outputs.rows
  | _, _ => []

structure MutMapEntry (α : Type) where
  args : List (MutConstant α)
  result : MutConstant α
  deriving Repr, BEq, DecidableEq

def MutProgram.mapEntries (program : MutProgram α) (map : MutMapDecl) : List (MutMapEntry α) :=
  (program.mapRows map).filterMap fun
    | (.tuple args, result) => some ⟨args, result⟩
    | _ => none

def MutFunction.map (f : α → β) (function : MutFunction α) : MutFunction β :=
  { function with body := function.body.map f }

def MutProgram.map (f : α → β) (program : MutProgram α) : MutProgram β :=
  { program with
    functions := program.functions.map (MutFunction.map f)
    tables := program.tables.map fun table => { table with rows := table.rows.map (MutConstant.map f) } }

def MutProgram.toField (F : Type) [NatCast F] (program : MutProgram Nat) : MutProgram F :=
  program.map (fun n => (Nat.cast n : F))

def MutProgram.noHints (program : MutProgram α) : Bool :=
  (program.functions.map fun function => function.body.noHints).all id

/-! ### Embedding from Pure `Aiur` -/

def _root_.Aiur.Ty.toMut : Aiur.Ty → MutTy
  | .field => .field
  | .tuple items => .tuple (items.map Aiur.Ty.toMut)
  | .ptr target => .ptr target.toMut
  | .enum name => .enum name
termination_by ty => sizeOf ty

def _root_.Aiur.ConstructorDecl.toMut (decl : Aiur.ConstructorDecl) : MutConstructorDecl :=
  ⟨decl.name, decl.fields.map Aiur.Ty.toMut⟩

def _root_.Aiur.EnumDecl.toMut (decl : Aiur.EnumDecl) : MutEnumDecl :=
  ⟨decl.name, decl.constructors.map Aiur.ConstructorDecl.toMut⟩

def _root_.Aiur.Declarations.toMut (decls : Aiur.Declarations) : MutDeclarations :=
  decls.map Aiur.EnumDecl.toMut

def _root_.Aiur.Value.toMut : Aiur.Value α Address → MutValue α Address
  | .field x => .field x
  | .tuple items => .tuple (items.map Aiur.Value.toMut)
  | .ptr target addr => .ptr target.toMut addr
  | .construct e c args => .construct e c (args.map Aiur.Value.toMut)
termination_by value => sizeOf value

def _root_.Aiur.Pattern.toMut : Aiur.Pattern α → MutPattern α
  | .literal x => .literal x
  | .wildcard => .wildcard
  | .bind name => .bind name
  | .tuple items => .tuple (items.map Aiur.Pattern.toMut)
  | .construct e c args => .construct e c (args.map Aiur.Pattern.toMut)
termination_by pat => sizeOf pat

def _root_.Aiur.Expr.toMut : Aiur.Expr α → MutExpr α
  | .literal x => .literal x
  | .var name => .var name
  | .tuple items => .tuple (items.map Aiur.Expr.toMut)
  | .construct e c args => .construct e c (args.map Aiur.Expr.toMut)
  | .project v i => .project v.toMut i
  | .letValue p v b => .letValue p.toMut v.toMut b.toMut
  | .store v => .store v.toMut
  | .load p => .load p.toMut
  | .hint ty k ch => .hint ty.toMut k.toMut ch
  | .neg v => .neg v.toMut
  | .binary op l r => .binary op l.toMut r.toMut
  | .assertEq a l r => .assertEq a l.toMut r.toMut
  | .ptrEq l r => .ptrEq l.toMut r.toMut
  | .call f args => .call f (args.map Aiur.Expr.toMut)
  | .matchValue s arms =>
      .matchValue s.toMut (arms.map fun arm => (arm.1.toMut, arm.2.toMut))
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

def _root_.Aiur.Table.toMut (table : Aiur.Table α) : MutTable α :=
  ⟨table.name, table.rowType.toMut, table.rows.map Aiur.Value.toMut⟩

def _root_.Aiur.MapDecl.toMut (decl : Aiur.MapDecl) : MutMapDecl :=
  ⟨decl.name, decl.params.map (fun p => (p.1, p.2.toMut)), decl.result.toMut, decl.input, decl.output⟩

def _root_.Aiur.Function.toMut (fn : Aiur.Function α) : MutFunction α :=
  ⟨fn.name, fn.params.map (fun p => (p.1, p.2.toMut)), fn.result.toMut, fn.body.toMut, false⟩

def _root_.Aiur.Program.toMutable (program : Aiur.Program α) : MutProgram α :=
  ⟨program.functions.map Aiur.Function.toMut,
   program.enums.toMut,
   program.tables.map Aiur.Table.toMut,
   program.maps.map Aiur.MapDecl.toMut,
   false⟩

/-! ### Wire Representation, Encoding, Decoding, and Certified Roundtrips -/

structure MutWireValue (α : Type) where
  type : MutTy
  words : List α
  deriving Repr, BEq, DecidableEq

def MutWireValue.field (value : α) : MutWireValue α := ⟨.field, [value]⟩
def MutWireValue.ptr (target : MutTy) (address : α) : MutWireValue α := ⟨.ptr target, [address]⟩
def MutWireValue.mutPtr (target : MutTy) (address : α) : MutWireValue α := ⟨.mutPtr target, [address]⟩
def MutWireValue.mutSlice (target : MutTy) (base len : α) : MutWireValue α :=
  ⟨.mutSlice target, [base, len]⟩
def MutWireValue.tuple (values : List (MutWireValue α)) : MutWireValue α :=
  ⟨.tuple (values.map MutWireValue.type), values.flatMap MutWireValue.words⟩

instance [OfNat α n] : OfNat (MutWireValue α) n := ⟨.field (OfNat.ofNat n)⟩

def MutWireValue.map (f : α → β) (value : MutWireValue α) : MutWireValue β :=
  ⟨value.type, value.words.map f⟩

def MutWireValue.Sized (decls : MutDeclarations) (value : MutWireValue α) : Prop :=
  ∃ layout, decls.layout value.type = .ok layout ∧ value.words.length = layout.width

namespace MutLayout

mutual
  /-- Encode a typed mutable value into canonical field columns. -/
  def encode [NatCast F] [Zero F] : MutLayout → MutValue F → Option (List F)
    | .field, .field value => some [value]
    | .ptr target, .ptr actual address => if target = actual then some [address] else none
    | .mutPtr target, .mutPtr actual address => if target = actual then some [address] else none
    | .mutSlice target, .mutSlice actual base len =>
        if target = actual then some [base, len] else none
    | .tuple layouts, .tuple values => encodeList layouts values
    | .enum name constructors, .construct actual ctor args => do
        if name ≠ actual then none else do
          let (index, payload) ← encodeConstructor constructors ctor args 0
          return enumWords constructors.length (index : F)
            (payload ++ List.replicate (payloadWidth constructors - payload.length) 0)
    | _, _ => none
  termination_by layout _ => sizeOf layout

  def encodeList [NatCast F] [Zero F] : List MutLayout → List (MutValue F) → Option (List F)
    | [], [] => some []
    | layout :: layouts, value :: values => do
        return (← encode layout value) ++ (← encodeList layouts values)
    | _, _ => none
  termination_by layouts _ => sizeOf layouts

  def encodeConstructor [NatCast F] [Zero F] : List (String × MutLayout) → String →
      List (MutValue F) → Nat → Option (Nat × List F)
    | [], _, _, _ => none
    | (name, layout) :: rest, ctor, args, index =>
        if name = ctor then do return (index, ← encode layout (.tuple args))
        else encodeConstructor rest ctor args (index + 1)
  termination_by layouts _ _ _ => sizeOf layouts
end

mutual
  /-- Decode canonical field columns into a typed mutable value without dereferencing pointers. -/
  def decode [NatCast F] [Zero F] [DecidableEq F] : MutLayout → List F → Option (MutValue F)
    | .field, [value] => some (.field value)
    | .ptr target, [address] => some (.ptr target address)
    | .mutPtr target, [address] => some (.mutPtr target address)
    | .mutSlice target, [base, len] => some (.mutSlice target base len)
    | .tuple layouts, words => return .tuple (← decodeList layouts words)
    | .enum name constructors, words => do
        let (tag, payload) ← enumParts constructors.length ((0 : Nat) : F) words
        if payload.length = payloadWidth constructors then do
          let (ctor, args) ← decodeConstructor constructors tag payload 0
          return .construct name ctor args
        else none
    | _, _ => none
  termination_by layout _ => sizeOf layout

  def decodeList [NatCast F] [Zero F] [DecidableEq F] :
      List MutLayout → List F → Option (List (MutValue F))
    | [], [] => some []
    | layout :: layouts, words => do
        return (← decode layout (words.take layout.width)) ::
          (← decodeList layouts (words.drop layout.width))
    | [], _ :: _ => none
  termination_by layouts _ => sizeOf layouts

  def decodeConstructor [NatCast F] [Zero F] [DecidableEq F] : List (String × MutLayout) →
      F → List F → Nat → Option (String × List (MutValue F))
    | [], _, _, _ => none
    | (name, layout) :: rest, tag, payload, index =>
        if tag = (index : F) then do
          let .tuple args ← decode layout (payload.take layout.width) | none
          if (payload.drop layout.width).all (fun x => decide (x = 0)) then
            return (name, args)
          else none
        else decodeConstructor rest tag payload (index + 1)
  termination_by layouts _ _ _ => sizeOf layouts
end

end MutLayout

def MutWireValue.decode [NatCast F] [Zero F] [DecidableEq F] (decls : MutDeclarations)
    (value : MutWireValue F) : Option (MutValue F) := do
  let layout ← (decls.layout value.type).toOption
  let decoded ← layout.decode value.words
  if decoded.hasType decls value.type then some decoded else none

def MutValue.encode [NatCast F] [Zero F] (decls : MutDeclarations) (value : MutValue F) :
    Option (MutWireValue F) := do
  if !value.wellFormed decls then none else do
    let layout ← (decls.layout value.type).toOption
    return ⟨value.type, ← layout.encode value⟩

def MutDeclarations.tagsValid (F : Type) [NatCast F] [DecidableEq F] (decls : MutDeclarations) : Bool :=
  decls.all fun decl =>
    decide ((List.range decl.constructors.length).map (fun i : Nat => (i : F))).Nodup

theorem MutDeclarations.tagsValid_spec [NatCast F] [DecidableEq F] (decls : MutDeclarations) :
    decls.tagsValid F = true ↔
      ∀ decl ∈ decls,
        ((List.range decl.constructors.length).map (fun i : Nat => (i : F))).Nodup := by
  simp [tagsValid, List.all_eq_true]

structure MutWireROM (F : Type) where
  entries : List (F × MutWireValue F) := []
  deriving Repr, BEq

def MutWireROM.Valid (rom : MutWireROM F) : Prop :=
  ∀ a ∈ rom.entries, ∀ b ∈ rom.entries,
    a.1 = b.1 → a.2.type = b.2.type → a.2 = b.2

instance MutWireROM.instDecidableValid [DecidableEq F] (rom : MutWireROM F) : Decidable rom.Valid :=
  inferInstanceAs (Decidable (∀ a ∈ rom.entries, ∀ b ∈ rom.entries,
    a.1 = b.1 → a.2.type = b.2.type → a.2 = b.2))

/-! ### Layout Description and Wire Roundtrip Proofs -/

mutual
  inductive MutLayout.Describes (decls : MutDeclarations) : MutLayout → MutTy → Prop where
    | field : MutLayout.Describes decls .field .field
    | ptr : MutLayout.Describes decls (.ptr target) (.ptr target)
    | mutPtr : MutLayout.Describes decls (.mutPtr target) (.mutPtr target)
    | mutSlice : MutLayout.Describes decls (.mutSlice target) (.mutSlice target)
    | tuple : MutLayoutsDescribe decls layouts types →
        MutLayout.Describes decls (.tuple layouts) (.tuple types)
    | enum : decls.findEnum? name = some definition →
        MutConstructorsDescribe decls constructors definition.constructors →
        MutLayout.Describes decls (.enum name constructors) (.enum name)

  inductive MutLayoutsDescribe (decls : MutDeclarations) : List MutLayout → List MutTy → Prop where
    | nil : MutLayoutsDescribe decls [] []
    | cons : MutLayout.Describes decls layout type → MutLayoutsDescribe decls layouts types →
        MutLayoutsDescribe decls (layout :: layouts) (type :: types)

  inductive MutConstructorsDescribe (decls : MutDeclarations) :
      List (String × MutLayout) → List MutConstructorDecl → Prop where
    | nil : MutConstructorsDescribe decls [] []
    | cons : name = ctor.name → MutLayout.Describes decls layout (.tuple ctor.fields) →
        MutConstructorsDescribe decls layouts ctors →
        MutConstructorsDescribe decls ((name, layout) :: layouts) (ctor :: ctors)
end

private theorem mapM_describes {f : α → Except ε β} {xs : List α} {ys : List β}
    (run : xs.mapM f = .ok ys) : List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      simp [List.mapM_nil, pure, Except.pure] at run
      subst ys
      exact .nil
  | cons x xs ih =>
      cases first : f x with
      | error _ => simp [List.mapM_cons, first, bind, Except.bind] at run
      | ok y =>
          cases rest : xs.mapM f with
          | error _ => simp [List.mapM_cons, first, rest, bind, Except.bind] at run
          | ok zs =>
              simp [List.mapM_cons, first, rest, bind, Except.bind, pure, Except.pure] at run
              subst ys
              exact .cons first (ih rest)

private theorem mutLayoutWith_describes {decls : MutDeclarations}
    {resolve : String → Except Aiur.DeclError MutLayout}
    (resolved : ∀ name layout, resolve name = .ok layout →
      MutLayout.Describes decls layout (.enum name))
    (type : MutTy) {layout : MutLayout} (run : type.layoutWith resolve = .ok layout) :
    MutLayout.Describes decls layout type := by
  cases type with
  | field => simp only [MutTy.layoutWith, Except.ok.injEq] at run; subst layout; exact .field
  | ptr => simp only [MutTy.layoutWith, Except.ok.injEq] at run; subst layout; exact .ptr
  | mutPtr => simp only [MutTy.layoutWith, Except.ok.injEq] at run; subst layout; exact .mutPtr
  | mutSlice => simp only [MutTy.layoutWith, Except.ok.injEq] at run; subst layout; exact .mutSlice
  | enum name => exact resolved name layout (by simpa [MutTy.layoutWith] using run)
  | tuple types =>
      cases mapped : types.mapM (MutTy.layoutWith resolve) with
      | error _ => simp [MutTy.layoutWith, mapped, bind, Except.bind] at run
      | ok layouts =>
          simp [MutTy.layoutWith, mapped, bind, Except.bind, pure, Except.pure] at run
          subst layout
          apply MutLayout.Describes.tuple
          have paired := mapM_describes mapped
          have recur : ∀ type ∈ types, ∀ layout, type.layoutWith resolve = .ok layout →
              MutLayout.Describes decls layout type := fun type _ layout run =>
            mutLayoutWith_describes resolved type run
          clear resolved mapped
          induction paired with
          | nil => exact .nil
          | cons head tail ih =>
              exact .cons (recur _ (by simp) _ head) (ih (fun t h => recur t (by simp [h])))
termination_by sizeOf type

theorem MutDeclarations.expand_describes (decls : MutDeclarations) (depth : Nat) (type : MutTy)
    {layout : MutLayout} (run : decls.expand depth type = .ok layout) :
    MutLayout.Describes decls layout type := by
  induction depth generalizing type layout with
  | zero =>
      exact mutLayoutWith_describes (decls := decls) (by intro _ _ run; cases run) type run
  | succ depth ih =>
      simp only [MutDeclarations.expand] at run
      apply mutLayoutWith_describes (decls := decls) (type := type) (run := run)
      intro name layout resolved
      cases found : decls.findEnum? name with
      | none => simp [found] at resolved
      | some definition =>
          simp only [found] at resolved
          obtain ⟨constructors, mapped, finished⟩ := Aiur.except_bind_ok.mp resolved
          have same := Aiur.except_pure_ok.mp finished
          subst layout
          apply MutLayout.Describes.enum found
          have paired := mapM_describes mapped
          clear mapped run resolved found finished
          generalize definition.constructors = definitions at paired ⊢
          induction paired with
          | nil => exact .nil
          | @cons ctor pair ctors pairs head tail recur =>
              obtain ⟨layouts, fields, finished⟩ := Aiur.except_bind_ok.mp head
              have same := Aiur.except_pure_ok.mp finished
              subst pair
              refine .cons rfl (.tuple ?_) recur
              have pairedFields := mapM_describes fields
              clear fields head finished
              generalize ctor.fields = types at pairedFields ⊢
              induction pairedFields with
              | nil => exact .nil
              | cons h _ recur => exact .cons (ih _ h) recur

theorem MutDeclarations.layout_describes {decls : MutDeclarations} {type : MutTy}
    {layout : MutLayout} (run : decls.layout type = .ok layout) :
    MutLayout.Describes decls layout type := by
  unfold MutDeclarations.layout at run
  cases names : type.checkNames decls with
  | error _ => simp [names, bind, Except.bind] at run
  | ok done => exact decls.expand_describes _ type (by simpa [names, bind, Except.bind] using run)

def MutTagsDistinct (F : Type) [NatCast F] (start count : Nat) : Prop :=
  ∀ i j, start ≤ i → i < start + count → start ≤ j → j < start + count →
    (i : F) = (j : F) → i = j

theorem MutTagsDistinct.tail [NatCast F] {start count : Nat}
    (safe : MutTagsDistinct F start (count + 1)) : MutTagsDistinct F (start + 1) count := by
  intro i j il ih jl jh same
  exact safe i j (by omega) (by omega) (by omega) (by omega) same

def MutLayout.TagSafe (F : Type) [NatCast F] : MutLayout → Prop
  | .field | .ptr _ | .mutPtr _ | .mutSlice _ => True
  | .tuple layouts => ∀ layout ∈ layouts, layout.TagSafe F
  | .enum _ constructors => MutTagsDistinct F 0 constructors.length ∧
      ∀ pair ∈ constructors, pair.2.TagSafe F
termination_by layout => sizeOf layout
decreasing_by
  all_goals simp_wf
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    first | omega | cases ‹String × MutLayout›; simp_all only [Prod.mk.sizeOf_spec]; omega

def MutLayout.NamesUnique : MutLayout → Prop
  | .field | .ptr _ | .mutPtr _ | .mutSlice _ => True
  | .tuple layouts => ∀ layout ∈ layouts, layout.NamesUnique
  | .enum _ constructors => (constructors.map Prod.fst).Nodup ∧
      ∀ pair ∈ constructors, pair.2.NamesUnique
termination_by layout => sizeOf layout
decreasing_by
  all_goals simp_wf
  all_goals
    have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    first | omega | cases ‹String × MutLayout›; simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem duplicateName_none {names seen : List String}
    (checked : Aiur.duplicateName names seen = none) :
    names.Nodup ∧ ∀ name ∈ names, name ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons name names ih =>
      simp only [Aiur.duplicateName] at checked
      split at checked
      · cases checked
      · rename_i fresh
        obtain ⟨unique, absent⟩ := ih checked
        refine ⟨List.nodup_cons.mpr ⟨fun member => absent name member (by simp), unique⟩, ?_⟩
        intro value member
        rcases List.mem_cons.mp member with rfl | member
        · exact fresh
        · intro seenMember
          exact absent value member (by simp [seenMember])

theorem checkMutDeclarations_names {decls : MutDeclarations}
    (checked : checkMutDeclarations decls = .ok ()) :
    (decls.map MutEnumDecl.name).Nodup ∧
      ∀ decl ∈ decls, (decl.constructors.map MutConstructorDecl.name).Nodup := by
  unfold checkMutDeclarations at checked
  cases duplicate : Aiur.duplicateName (decls.map MutEnumDecl.name) [] with
  | some _ => simp [duplicate, bind, Except.bind] at checked
  | none =>
      simp only [duplicate] at checked
      obtain ⟨_, _, checked⟩ := Aiur.except_bind_ok.mp checked
      obtain ⟨done, entries, _⟩ := Aiur.except_bind_ok.mp checked
      cases done
      have each := Aiur.forIn_ok (action := checkMutEnum decls) (by
        have combined := congrArg (fun r : Except Aiur.DeclError PUnit => r >>= fun _ =>
          (pure () : Except Aiur.DeclError Unit)) entries
        simpa only [bind, Except.bind, pure, Except.pure] using combined)
      refine ⟨(duplicateName_none duplicate).1, ?_⟩
      intro decl member
      have valid := each decl member
      cases repeated : Aiur.duplicateName (decl.constructors.map MutConstructorDecl.name) [] with
      | none => exact (duplicateName_none repeated).1
      | some _ =>
          by_cases reserved : decl.name = "Field"
          · simp [checkMutEnum, reserved, bind, Except.bind, pure, Except.pure] at valid
          · cases empty : decl.constructors.isEmpty <;>
              simp [checkMutEnum, reserved, empty, repeated, bind, Except.bind, pure, Except.pure] at valid

theorem mutTagsDistinct_zero [NatCast F] {count : Nat}
    (tags : ((List.range count).map (fun i : Nat => (i : F))).Nodup) : MutTagsDistinct F 0 count := by
  intro i j _ hi _ hj same
  exact List.inj_on_of_nodup_map tags (by simpa using hi) (by simpa using hj) same

theorem MutLayout.Describes.tagSafe [NatCast F]
    {decls : MutDeclarations} (tags : ∀ decl ∈ decls, MutTagsDistinct F 0 decl.constructors.length)
    {layout : MutLayout} {ty : MutTy} (described : layout.Describes decls ty) : layout.TagSafe F := by
  refine MutLayout.Describes.rec
    (motive_1 := fun layout _ _ => layout.TagSafe F)
    (motive_2 := fun layouts _ _ => ∀ layout ∈ layouts, layout.TagSafe F)
    (motive_3 := fun layouts ctors _ => layouts.length = ctors.length ∧
      ∀ pair ∈ layouts, pair.2.TagSafe F)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ described
  · simp [MutLayout.TagSafe]
  · intro _; simp [MutLayout.TagSafe]
  · intro _; simp [MutLayout.TagSafe]
  · intro _; simp [MutLayout.TagSafe]
  · intro _ _ _ ih; simpa only [MutLayout.TagSafe] using ih
  · intro _ _ _ found _ ih
    simp only [MutLayout.TagSafe]
    exact ⟨by rw [ih.1]; exact tags _ (List.mem_of_find?_eq_some found), ih.2⟩
  · simp
  · intro _ _ _ _ _ _ h t; simpa using And.intro h t
  · simp
  · intro _ _ _ _ _ _ _ _ h t; exact ⟨by simp [t.1], by simpa using And.intro h t.2⟩

theorem MutLayout.Describes.namesUnique {decls : MutDeclarations}
    (names : ∀ decl ∈ decls, (decl.constructors.map MutConstructorDecl.name).Nodup)
    {layout : MutLayout} {ty : MutTy} (described : layout.Describes decls ty) :
    layout.NamesUnique := by
  refine MutLayout.Describes.rec
    (motive_1 := fun layout _ _ => layout.NamesUnique)
    (motive_2 := fun layouts _ _ => ∀ layout ∈ layouts, layout.NamesUnique)
    (motive_3 := fun layouts ctors _ => layouts.map Prod.fst = ctors.map MutConstructorDecl.name ∧
      ∀ pair ∈ layouts, pair.2.NamesUnique)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ described
  · simp [MutLayout.NamesUnique]
  · intro _; simp [MutLayout.NamesUnique]
  · intro _; simp [MutLayout.NamesUnique]
  · intro _; simp [MutLayout.NamesUnique]
  · intro _ _ _ ih; simpa only [MutLayout.NamesUnique] using ih
  · intro _ _ _ found _ ih
    simp only [MutLayout.NamesUnique]
    exact ⟨by rw [ih.1]; exact names _ (List.mem_of_find?_eq_some found), ih.2⟩
  · simp
  · intro _ _ _ _ _ _ h t; simpa using And.intro h t
  · simp
  · intro _ _ _ _ _ same _ _ h t; exact ⟨by simp [same, t.1], by simpa using And.intro h t.2⟩

namespace MutLayout

mutual
  theorem encode_length [NatCast F] [Zero F] {layout : MutLayout} {value : MutValue F}
      {words : List F} (encoded : layout.encode value = some words) :
      words.length = layout.width := by
    cases layout with
    | field =>
        cases value <;> simp [encode] at encoded
        case field _ => subst words; simp [MutLayout.width]
    | ptr target =>
        cases value <;> simp [encode] at encoded
        case ptr _ _ =>
          obtain ⟨rfl, rfl⟩ := encoded
          simp [MutLayout.width]
    | mutPtr target =>
        cases value <;> simp [encode] at encoded
        case mutPtr _ _ =>
          obtain ⟨rfl, rfl⟩ := encoded
          simp [MutLayout.width]
    | mutSlice target =>
        cases value <;> simp [encode] at encoded
        case mutSlice _ _ _ =>
          obtain ⟨rfl, rfl⟩ := encoded
          simp [MutLayout.width]
    | tuple layouts =>
        cases value <;> simp [encode] at encoded
        case tuple _ => simpa only [MutLayout.width] using encodeList_length encoded
    | enum name constructors =>
        cases value <;> simp only [encode] at encoded
        case field | tuple | ptr | mutPtr | mutSlice => cases encoded
        case construct _ _ _ =>
          split at encoded
          · cases encoded
          · obtain ⟨⟨index, payload⟩, chosen, finished⟩ := Option.bind_eq_some_iff.mp encoded
            have bound := encodeConstructor_length chosen
            simp only [Option.pure_def, Option.some.injEq] at finished
            subst words
            simp only [enumWords_length, List.length_append, List.length_replicate, MutLayout.width]
            change tagWidth constructors.length +
              (payload.length + (payloadWidth constructors - payload.length)) =
              tagWidth constructors.length + payloadWidth constructors
            omega
  termination_by sizeOf layout

  theorem encodeList_length [NatCast F] [Zero F] {layouts : List MutLayout}
      {values : List (MutValue F)} {words : List F}
      (encoded : encodeList layouts values = some words) :
      words.length = (layouts.map MutLayout.width).sum := by
    cases layouts with
    | nil => cases values <;> simp_all [encodeList]
    | cons layout layouts =>
        cases values with
        | nil => simp [encodeList] at encoded
        | cons value values =>
            simp only [encodeList] at encoded
            obtain ⟨head, headRun, rest⟩ := Option.bind_eq_some_iff.mp encoded
            obtain ⟨tail, tailRun, finished⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at finished
            subst words
            simp [encode_length headRun, encodeList_length tailRun]
  termination_by sizeOf layouts

  theorem encodeConstructor_length [NatCast F] [Zero F] {constructors : List (String × MutLayout)}
      {ctor : String} {args : List (MutValue F)} {start index : Nat} {words : List F}
      (encoded : encodeConstructor constructors ctor args start = some (index, words)) :
      words.length ≤ payloadWidth constructors := by
    cases constructors with
    | nil => simp [encodeConstructor] at encoded
    | cons entry constructors =>
        rcases hentry : entry with ⟨name, layout⟩
        rw [hentry] at encoded
        simp only [encodeConstructor] at encoded
        split at encoded
        · obtain ⟨payload, run, finished⟩ := Option.bind_eq_some_iff.mp encoded
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at finished
          rcases finished with ⟨rfl, rfl⟩
          rw [encode_length run, payloadWidth_cons]
          exact Nat.le_max_left _ _
        · exact (encodeConstructor_length encoded).trans (Nat.le_max_right _ _)
  termination_by sizeOf constructors
  decreasing_by
    all_goals simp_all only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
    all_goals omega
end

theorem encodeConstructor_index [NatCast F] [Zero F] {constructors : List (String × MutLayout)}
    {ctor : String} {args : List (MutValue F)} {start index : Nat} {words : List F}
    (encoded : encodeConstructor constructors ctor args start = some (index, words)) :
    start ≤ index ∧ index < start + constructors.length := by
  induction constructors generalizing start with
  | nil => simp [encodeConstructor] at encoded
  | cons pair rest ih =>
      rcases pair with ⟨name, layout⟩
      simp only [encodeConstructor] at encoded
      split at encoded
      · obtain ⟨payload, _, finished⟩ := Option.bind_eq_some_iff.mp encoded
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at finished
        rcases finished with ⟨rfl, rfl⟩
        simp
      · have bounds := ih encoded
        simp only [List.length_cons]
        omega

set_option maxHeartbeats 1000000 in
mutual
  theorem decode_encode [NatCast F] [Zero F] [DecidableEq F] {layout : MutLayout}
      (safe : layout.TagSafe F) {value : MutValue F} {words : List F}
      (encoded : layout.encode value = some words) : layout.decode words = some value := by
    cases layout with
    | field =>
        cases value <;> simp [encode] at encoded
        case field _ => subst words; simp [decode]
    | ptr target =>
        cases value <;> simp [encode] at encoded
        case ptr _ _ =>
          obtain ⟨rfl, rfl⟩ := encoded
          simp [decode]
    | mutPtr target =>
        cases value <;> simp [encode] at encoded
        case mutPtr _ _ =>
          obtain ⟨rfl, rfl⟩ := encoded
          simp [decode]
    | mutSlice target =>
        cases value <;> simp [encode] at encoded
        case mutSlice _ _ _ =>
          obtain ⟨rfl, rfl⟩ := encoded
          simp [decode]
    | tuple layouts =>
        cases value <;> simp [encode] at encoded
        case tuple _ =>
          simp [decode, decodeList_encode (by simpa only [TagSafe] using safe) encoded]
    | enum name constructors =>
        cases value <;> simp only [encode] at encoded
        case field | ptr | mutPtr | mutSlice | tuple => cases encoded
        case construct actual ctor args =>
          split at encoded
          · cases encoded
          · rename_i same
            have same : name = actual := by simpa using same
            subst actual
            obtain ⟨⟨index, payload⟩, chosen, finished⟩ := Option.bind_eq_some_iff.mp encoded
            simp only [Option.pure_def, Option.some.injEq] at finished
            subst words
            have width := encodeConstructor_length chosen
            have length : (payload ++ List.replicate (payloadWidth constructors - payload.length) (0 : F)).length =
                payloadWidth constructors := by
              simp only [List.length_append, List.length_replicate]; omega
            have implicit : constructors.length = 1 → (index : F) = ((0 : Nat) : F) := by
              intro singleton
              have bound := encodeConstructor_index chosen
              have same : index = 0 := by omega
              rw [same]
            simp only [TagSafe] at safe
            simp only [decode, enumParts_enumWords _ implicit, bind, Option.bind, length, ↓reduceIte]
            rw [decodeConstructor_encode safe.1 safe.2 chosen]
            rfl
  termination_by sizeOf layout

  theorem decodeList_encode [NatCast F] [Zero F] [DecidableEq F] {layouts : List MutLayout}
      (safe : ∀ layout ∈ layouts, layout.TagSafe F) {values : List (MutValue F)} {words : List F}
      (encoded : encodeList layouts values = some words) : decodeList layouts words = some values := by
    cases layouts with
    | nil => cases values <;> simp_all [encodeList, decodeList]
    | cons layout layouts =>
        cases values with
        | nil => simp [encodeList] at encoded
        | cons value values =>
            simp only [encodeList] at encoded
            obtain ⟨head, headRun, rest⟩ := Option.bind_eq_some_iff.mp encoded
            obtain ⟨tail, tailRun, finished⟩ := Option.bind_eq_some_iff.mp rest
            simp only [Option.pure_def, Option.some.injEq] at finished
            subst words
            have width := encode_length headRun
            simp only [decodeList, ← width, List.take_left, List.drop_left]
            rw [decode_encode (safe _ (by simp)) headRun,
              decodeList_encode (fun l h => safe l (by simp [h])) tailRun]
            rfl
  termination_by sizeOf layouts

  theorem decodeConstructor_encode [NatCast F] [Zero F] [DecidableEq F]
      {constructors : List (String × MutLayout)} {ctor : String} {args : List (MutValue F)}
      {start index : Nat} {payload : List F}
      (tags : MutTagsDistinct F start constructors.length)
      (safe : ∀ pair ∈ constructors, pair.2.TagSafe F)
      (encoded : encodeConstructor constructors ctor args start = some (index, payload))
      (padding : Nat) :
      decodeConstructor constructors (index : F) (payload ++ List.replicate padding 0) start =
        some (ctor, args) := by
    cases constructors with
    | nil => simp [encodeConstructor] at encoded
    | cons pair rest =>
        rcases hpair : pair with ⟨name, layout⟩
        rw [hpair] at encoded safe tags
        simp only [encodeConstructor] at encoded
        split at encoded
        · rename_i same
          subst name
          obtain ⟨words, headRun, finished⟩ := Option.bind_eq_some_iff.mp encoded
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at finished
          rcases finished with ⟨rfl, rfl⟩
          have width := encode_length headRun
          simp only [decodeConstructor, ↓reduceIte, ← width, List.take_left, List.drop_left]
          rw [decode_encode (safe (ctor, layout) (by simp)) headRun]
          simp
        · have bounds := encodeConstructor_index encoded
          have different : (index : F) ≠ (start : F) := by
            intro same
            have equal := tags index start (by omega) (by simp only [List.length_cons]; omega)
              (by omega) (by simp) same
            omega
          simp only [decodeConstructor, different, ↓reduceIte]
          exact decodeConstructor_encode tags.tail (fun p h => safe p (by simp [h])) encoded padding
  termination_by sizeOf constructors
  decreasing_by
    all_goals simp_all only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
    all_goals omega
end

private theorem all_zero [Zero F] [DecidableEq F] {words : List F}
    (zero : words.all (fun x => decide (x = 0)) = true) :
    words = List.replicate words.length 0 := by
  induction words with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at zero
      rw [zero.1, List.length_cons, List.replicate_succ]
      exact congrArg (fun xs => 0 :: xs) (ih zero.2)

mutual
  theorem encode_decode [NatCast F] [Zero F] [DecidableEq F] {layout : MutLayout}
      (unique : layout.NamesUnique) {value : MutValue F} {words : List F}
      (decoded : layout.decode words = some value) : layout.encode value = some words := by
    cases layout with
    | field =>
        cases words with
        | nil => simp [decode] at decoded
        | cons x xs =>
            cases xs with
            | cons => simp [decode] at decoded
            | nil => simp only [decode, Option.some.injEq] at decoded; subst value; simp [encode]
    | ptr target =>
        cases words with
        | nil => simp [decode] at decoded
        | cons x xs =>
            cases xs with
            | cons => simp [decode] at decoded
            | nil => simp only [decode, Option.some.injEq] at decoded; subst value; simp [encode]
    | mutPtr target =>
        cases words with
        | nil => simp [decode] at decoded
        | cons x xs =>
            cases xs with
            | cons => simp [decode] at decoded
            | nil => simp only [decode, Option.some.injEq] at decoded; subst value; simp [encode]
    | mutSlice target =>
        cases words with
        | nil => simp [decode] at decoded
        | cons b rest =>
            cases rest with
            | nil => simp [decode] at decoded
            | cons l rest' =>
                cases rest' with
                | cons => simp [decode] at decoded
                | nil => simp only [decode, Option.some.injEq] at decoded; subst value; simp [encode]
    | tuple layouts =>
        simp only [decode] at decoded
        obtain ⟨values, run, finished⟩ := Option.bind_eq_some_iff.mp decoded
        simp only [Option.pure_def, Option.some.injEq] at finished
        subst value
        simpa only [encode] using encodeList_decode (by simpa only [NamesUnique] using unique) run
    | enum name constructors =>
        simp only [decode] at decoded
        obtain ⟨⟨tag, payload⟩, parts, decoded⟩ := Option.bind_eq_some_iff.mp decoded
        split at decoded
        · rename_i length
          obtain ⟨⟨ctor, args⟩, run, finished⟩ := Option.bind_eq_some_iff.mp decoded
          simp only [Option.pure_def, Option.some.injEq] at finished
          subst value
          simp only [NamesUnique] at unique
          obtain ⟨_, index, encodedWords, encoded, tagEq, paddingEq⟩ :=
            encodeConstructor_decode unique.1 unique.2 run
          simp only [encode, ne_eq, not_true_eq_false, ↓reduceIte, encoded]
          dsimp only [bind, Option.bind]
          rw [← length, ← paddingEq, ← tagEq, enumParts_words parts]
          rfl
        · cases decoded
  termination_by sizeOf layout

  theorem encodeList_decode [NatCast F] [Zero F] [DecidableEq F] {layouts : List MutLayout}
      (unique : ∀ layout ∈ layouts, layout.NamesUnique)
      {values : List (MutValue F)} {words : List F}
      (decoded : decodeList layouts words = some values) : encodeList layouts values = some words := by
    cases layouts with
    | nil => cases words <;> simp_all [decodeList, encodeList]
    | cons layout layouts =>
        simp only [decodeList] at decoded
        obtain ⟨value, headRun, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨values, tailRun, finished⟩ := Option.bind_eq_some_iff.mp rest
        simp only [Option.pure_def, Option.some.injEq] at finished
        subst_vars
        simp only [encodeList, encode_decode (unique _ (by simp)) headRun,
          encodeList_decode (fun l h => unique l (by simp [h])) tailRun]
        simp
  termination_by sizeOf layouts

  theorem encodeConstructor_decode [NatCast F] [Zero F] [DecidableEq F]
      {constructors : List (String × MutLayout)} {ctor : String} {args : List (MutValue F)}
      {start : Nat} {tag : F} {payload : List F}
      (names : (constructors.map Prod.fst).Nodup)
      (unique : ∀ pair ∈ constructors, pair.2.NamesUnique)
      (decoded : decodeConstructor constructors tag payload start = some (ctor, args)) :
      ctor ∈ constructors.map Prod.fst ∧ ∃ index words,
        encodeConstructor constructors ctor args start = some (index, words) ∧
        tag = (index : F) ∧
        payload = words ++ List.replicate (payload.length - words.length) 0 := by
    cases constructors with
    | nil => simp [decodeConstructor] at decoded
    | cons pair rest =>
        rcases hpair : pair with ⟨name, layout⟩
        rw [hpair] at decoded names unique
        simp only [List.map_cons, List.nodup_cons] at names
        simp only [decodeConstructor] at decoded
        split at decoded
        · rename_i selected
          obtain ⟨value, run, finished⟩ := Option.bind_eq_some_iff.mp decoded
          cases value with
          | field | ptr | mutPtr | mutSlice | construct => simp only [] at finished; cases finished
          | tuple values =>
              dsimp only at finished
              split at finished
              · rename_i zero
                simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at finished
                rcases finished with ⟨rfl, rfl⟩
                have encoded := encode_decode (unique (name, layout) (by simp)) run
                have width := encode_length encoded
                refine ⟨by simp, start, payload.take layout.width, ?_, selected, ?_⟩
                · simp [encodeConstructor, encoded]
                · have padding := all_zero zero
                  rw [List.length_drop] at padding
                  rw [width, ← padding]
                  exact (List.take_append_drop _ _).symm
              · cases finished
        · obtain ⟨member, index, words, encoded, tagEq, paddingEq⟩ :=
            encodeConstructor_decode names.2 (fun p h => unique p (by simp [h])) decoded
          have different : name ≠ ctor := by intro same; subst name; exact names.1 member
          refine ⟨by simp [member], index, words, ?_, tagEq, paddingEq⟩
          simpa only [encodeConstructor, different, ↓reduceIte] using encoded
  termination_by sizeOf constructors
  decreasing_by
    all_goals simp_all only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
    all_goals omega
end

end MutLayout

theorem MutValue.encode_spec [NatCast F] [Zero F] {decls : MutDeclarations}
    {value : MutValue F} {wire : MutWireValue F}
    (encoded : value.encode decls = some wire) :
    value.wellFormed decls = true ∧ wire.type = value.type ∧ ∃ layout,
      decls.layout value.type = .ok layout ∧ layout.encode value = some wire.words := by
  unfold MutValue.encode at encoded
  split at encoded
  · cases encoded
  · rename_i formed
    have formed : value.wellFormed decls = true := by simpa using formed
    cases expanded : decls.layout value.type with
    | error _ => simp [expanded, Except.toOption] at encoded
    | ok layout =>
        simp only [expanded, Except.toOption, bind, Option.bind] at encoded
        obtain ⟨words, run, finished⟩ := Option.bind_eq_some_iff.mp encoded
        cases finished
        exact ⟨formed, rfl, layout, rfl, run⟩

theorem MutWireValue.decode_spec [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {wire : MutWireValue F} {value : MutValue F}
    (decoded : wire.decode decls = some value) :
    value.type = wire.type ∧ value.wellFormed decls = true ∧ ∃ layout,
      decls.layout wire.type = .ok layout ∧ layout.decode wire.words = some value := by
  unfold MutWireValue.decode at decoded
  cases expanded : decls.layout wire.type with
  | error _ => simp [expanded, Except.toOption] at decoded
  | ok layout =>
      simp only [expanded, Except.toOption, bind, Option.bind] at decoded
      obtain ⟨result, run, finished⟩ := Option.bind_eq_some_iff.mp decoded
      split at finished
      · rename_i formed
        cases finished
        simp only [MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at formed
        exact ⟨formed.1, formed.2, layout, rfl, run⟩
      · cases finished

/-- Certified wire roundtrip: encoding then decoding recovers the original value
whenever constructor tags are distinct in the field `F`. -/
theorem encode_decode_roundtrip [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {value : MutValue F} {w : MutWireValue F}
    (tags : decls.tagsValid F = true)
    (encoded : value.encode decls = some w) :
    w.decode decls = some value := by
  obtain ⟨formed, type, layout, expanded, run⟩ := MutValue.encode_spec encoded
  have htags : ∀ decl ∈ decls, MutTagsDistinct F 0 decl.constructors.length :=
    fun decl hmem => mutTagsDistinct_zero ((MutDeclarations.tagsValid_spec decls).mp tags decl hmem)
  have safe : layout.TagSafe F := (MutDeclarations.layout_describes expanded).tagSafe htags
  have decoded := MutLayout.decode_encode safe run
  simp [MutWireValue.decode, type, expanded, Except.toOption, decoded, MutValue.hasType, formed]

/-- Certified canonical wire roundtrip: decoding then re-encoding recovers the exact wire words
whenever declarations pass `checkMutDeclarations`. -/
theorem decode_encode_roundtrip [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {w : MutWireValue F} {value : MutValue F}
    (checked : checkMutDeclarations decls = .ok ())
    (decoded : w.decode decls = some value) :
    value.encode decls = some w := by
  obtain ⟨type, formed, layout, expanded, run⟩ := MutWireValue.decode_spec decoded
  have hnames := (checkMutDeclarations_names checked).2
  have unique : layout.NamesUnique := (MutDeclarations.layout_describes expanded).namesUnique hnames
  have encoded := MutLayout.encode_decode unique run
  cases w
  simp [MutValue.encode, formed, type, expanded, Except.toOption, encoded]

end Aiur.Mutable
