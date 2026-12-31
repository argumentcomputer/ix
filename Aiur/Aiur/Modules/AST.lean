import Aiur.Generic.AST

/-! Static modules. Files, imports and entrypoint declarations are deliberately
absent. Module bodies reuse the native generic expression language. -/
namespace Aiur.Modules
open Generic

inductive Ref where
  | mk (name : String) (args : List Ref)
  deriving Repr, Inhabited, Lean.ToExpr

mutual
  /-- Transparent structural equality on module references.
  Hand-written because `deriving BEq` on the nested inductive `Ref` synthesizes
  an opaque auxiliary function (`instBEqRef.beq`), blocking kernel proofs. -/
  def Ref.beq : Ref → Ref → Bool
    | .mk name args, .mk name' args' => name == name' && Ref.beqList args args'

  /-- Structural list equality helper for `Ref.beq`. -/
  def Ref.beqList : List Ref → List Ref → Bool
    | [], [] => true
    | x :: xs, y :: ys => Ref.beq x y && Ref.beqList xs ys
    | _, _ => false
end

instance : BEq Ref := ⟨Ref.beq⟩

mutual
  theorem Ref.beq_refl : (r : Ref) → (r == r) = true
    | .mk name args => by
      change (name == name && Ref.beqList args args) = true
      simp [Ref.beqList_refl args]

  theorem Ref.beqList_refl : (rs : List Ref) → Ref.beqList rs rs = true
    | [] => rfl
    | r :: rs => by
      change (r == r && Ref.beqList rs rs) = true
      simp [Ref.beq_refl r, Ref.beqList_refl rs]
end

mutual
  theorem Ref.eq_of_beq : {a b : Ref} → (h : (a == b) = true) → a = b
    | .mk name args, .mk name' args', h => by
      change (name == name' && Ref.beqList args args') = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Ref.eq_of_beqList h.2]

  theorem Ref.eq_of_beqList : {xs ys : List Ref} → (h : Ref.beqList xs ys = true) → xs = ys
    | [], [], _ => rfl
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
    | x :: xs, y :: ys, h => by
      change (x == y && Ref.beqList xs ys) = true at h
      simp only [Bool.and_eq_true] at h
      rw [Ref.eq_of_beq h.1, Ref.eq_of_beqList h.2]
end

theorem Ref.beq_iff_eq (a b : Ref) : (a == b) = true ↔ a = b :=
  ⟨Ref.eq_of_beq, fun h => h ▸ Ref.beq_refl a⟩

instance : LawfulBEq Ref where
  rfl := Ref.beq_refl _
  eq_of_beq := Ref.eq_of_beq

/-- info: 'Aiur.Modules.Ref.beq_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ref.beq_refl

/-- info: 'Aiur.Modules.Ref.eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ref.eq_of_beq

/-- info: 'Aiur.Modules.Ref.beq_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ref.beq_iff_eq

def Ref.name : Ref → String | .mk name _ => name
def Ref.args : Ref → List Ref | .mk _ args => args
def Ref.symbol : Ref → String
  | .mk name [] => name
  | .mk name args => name ++ "::<" ++ String.intercalate "," (args.map Ref.symbol) ++ ">"
termination_by r => sizeOf r

structure TypeMember where
  name : String
  typeParams : List String := []
  definition : Option Generic.Ty := none
  /-- Withhold input/hint permission; the implementation may still be transparent. -/
  isOpaque : Bool := false
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Callable where
  name : String
  typeParams : List String := []
  params : List (String × Generic.Ty)
  result : Generic.Ty
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Signature where
  name : String
  types : List TypeMember := []
  consts : List (String × Generic.Ty) := []
  /-- Functions and maps have the same callable interface. -/
  functions : List Callable := []
  tables : List (String × Generic.Ty) := []
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Definitions (α : Type) where
  program : Generic.Program α
  constTypes : List (String × Generic.Ty) := []
  /-- Destructuring parameter patterns, before checking their irrefutability. -/
  parameterPatterns : List (String × List (Generic.Pattern α)) := []
  /-- Declaration-level opacity, retained independently of alias normalization. -/
  opaqueTypes : List String := []
  deriving Repr, BEq, Inhabited, Lean.ToExpr

inductive Body (α : Type) where
  | definitions (value : Definitions α)
  | alias (target : Ref)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Module (α : Type) where
  name : String
  parameters : List (String × String) := []
  signature : Option String := none
  body : Body α
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Program (α : Type) where
  signatures : List Signature := []
  modules : List (Module α) := []
  deriving Repr, BEq, Inhabited, Lean.ToExpr

def Program.findModule? (p : Program α) (name : String) := p.modules.find? (·.name == name)
def Program.findSignature? (p : Program α) (name : String) := p.signatures.find? (·.name == name)

/-- Compose declaration fragments before checking. Duplicate definitions are
errors; this operation never reopens or merges the contents of a module. -/
def Program.append (p q : Program α) : Program α :=
  ⟨p.signatures ++ q.signatures, p.modules ++ q.modules⟩

def Definitions.map (f : α → β) (d : Definitions α) : Definitions β := {
  program := d.program.map f
  constTypes := d.constTypes
  parameterPatterns := d.parameterPatterns.map fun (n, ps) => (n, ps.map (Generic.Pattern.map f))
  opaqueTypes := d.opaqueTypes }

def Program.map (f : α → β) (p : Program α) : Program β := {
  signatures := p.signatures
  modules := p.modules.map fun m => {
    name := m.name, parameters := m.parameters, signature := m.signature
    body := match m.body with
      | .definitions d => .definitions (d.map f)
      | .alias target => .alias target } }

def Program.toField (p : Program Nat) (F : Type) [NatCast F] := p.map (Nat.cast : Nat → F)

end Aiur.Modules
