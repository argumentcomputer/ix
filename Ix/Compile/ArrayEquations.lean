/-
  Equations for the pinned `Array` operations (`ix compile --equations`).

  A consumer that evaluates `Array.push`, `Array.size`, … as primitives (IxCC's table entries
  `.array op thm`, `IxCC/IxCC/Src/Table/Array.lean`) gives each a meaning in its grounding by a
  stored theorem stating the operation over `Array.toList` and `List`'s operations
  (`arrayEqnType`; `Array.getInternal`'s over `List.getD` with a universally quantified default,
  so that no `Fin` or `List.get` is needed). The grounding also reads `List`'s operations through
  their defining equations at universe 0 and canonicalizes a `List` value through `list_id_eq`
  (`IxCC/IxCCGrounding/ArrayFire.lean`, `ListCanonStored`, `ListOpsStored`); those are the
  `List` helpers below. Being theorems the kernel checks, they hold in every model of the
  environment; the consumer compares each statement with the one it expects, syntactically, so the
  statements are fixed in this form (`@`-applied, no notation, `nat_lit 0`, `Nat.succ`).

  `close` (`Ix.Compile.Equations`) adds, with the word equations, the theorem of every pinned
  `Array` operation the closure reaches outside theorems, and the `List` helpers once when it
  reaches any, by elaborating them in the environment being compiled (Lean's `Init` is all they
  need), so that they join the closure as seeds; `theorems` names each operation's with kind
  `array`. A closure that reaches no `Array` operation gets nothing, and its output is what it was
  without this module. `Array.mk` (the constructor) and the operations without a statement form
  (`extract`, `swap`) get none.
-/
module
public import Ix.Compile.WordEquations

public section

namespace Ix.Compile.ArrayEquations

open Lean

open Ix.Compile.WordEquations (Equation)

/-- The namespace of the theorems (`IxArrayEquations.Array_push`, …). -/
def theoremNamespace : String := "IxArrayEquations"

private def thm (s : String) : Lean.Name := (theoremNamespace ++ "." ++ s).toName

/-- One equation per pinned `Array` operation that has a statement form (IxCC's `arrayEqnType`):
the operation's constant, the theorem's name and its text. -/
def equations : List Equation :=
  [ { operation := `Array.emptyWithCapacity, theoremName := thm "Array_emptyWithCapacity"
      text := s!"theorem {thm "Array_emptyWithCapacity"}.\{u} (α : Type u) (c : Nat) :
    @Eq (List α) (@Array.toList α (@Array.emptyWithCapacity α c)) (@List.nil α) :=
  rfl
" },
    { operation := `Array.size, theoremName := thm "Array_size"
      text := s!"theorem {thm "Array_size"}.\{u} (α : Type u) (a : Array α) :
    @Eq Nat (@Array.size α a) (@List.length α (@Array.toList α a)) :=
  rfl
" },
    { operation := `Array.push, theoremName := thm "Array_push"
      text := s!"theorem {thm "Array_push"}.\{u} (α : Type u) (a : Array α) (v : α) :
    @Eq (List α) (@Array.toList α (@Array.push α a v)) (@List.concat α (@Array.toList α a) v) := by
  cases a; simp
" },
    { operation := `Array.pop, theoremName := thm "Array_pop"
      text := s!"theorem {thm "Array_pop"}.\{u} (α : Type u) (a : Array α) :
    @Eq (List α) (@Array.toList α (@Array.pop α a)) (@List.dropLast α (@Array.toList α a)) := by
  cases a; simp
" },
    { operation := `Array.setIfInBounds, theoremName := thm "Array_setIfInBounds"
      text := s!"theorem {thm "Array_setIfInBounds"}.\{u} (α : Type u) (a : Array α) (i : Nat) (v : α) :
    @Eq (List α) (@Array.toList α (@Array.setIfInBounds α a i v))
      (@List.set α (@Array.toList α a) i v) := by
  cases a with
  | mk l =>
    simp only [Array.setIfInBounds, Array.size]
    split
    · rfl
    · exact (List.set_eq_of_length_le (by dsimp only at *; omega)).symm
" },
    { operation := `Array.getD, theoremName := thm "Array_getD"
      text := s!"theorem {thm "Array_getD"}.\{u} (α : Type u) (a : Array α) (i : Nat) (d : α) :
    @Eq α (@Array.getD α a i d) (@List.getD α (@Array.toList α a) i d) := by
  cases a with
  | mk l =>
    simp only [Array.getD, List.getD, Array.size]
    split
    · rename_i h; simp [List.getElem?_eq_getElem h]
    · rename_i h; simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]
" },
    { operation := `Array.set, theoremName := thm "Array_set"
      text := s!"theorem {thm "Array_set"}.\{u} (α : Type u) (a : Array α) (i : Nat) (v : α)
    (h : autoParam (LT.lt i (@Array.size α a)) Array.set._auto_1) :
    @Eq (List α) (@Array.toList α (@Array.set α a i v h)) (@List.set α (@Array.toList α a) i v) := by
  cases a; rfl
" },
    { operation := `Array.getInternal, theoremName := thm "Array_getInternal"
      text := s!"theorem {thm "Array_getInternal"}.\{u} (α : Type u) (a : Array α) (i : Nat)
    (h : LT.lt i (@Array.size α a)) (d : α) :
    @Eq α (@Array.getInternal α a i h) (@List.getD α (@Array.toList α a) i d) := by
  cases a with
  | mk l =>
    show l.get ⟨i, h⟩ = l.getD i d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
" } ]

/-- The `List` helpers the grounding reads with any `Array` entry: `list_id_eq` (the
canonicalizer) and the thirteen defining equations of `List.length`, `List.concat`,
`List.dropLast`, `List.set` and `List.getD` at universe 0 (as `IxCC.BigNat.Bootstrap` states
them). The operation field names the `List` function (unused by `theorems`). -/
def listHelpers : List Equation :=
  let mk := fun (op : Lean.Name) (n : String) (text : String) =>
    ({ operation := op, theoremName := thm n, text := s!"theorem {thm n} {text}\n" } : Equation)
  [ mk `List.rec "list_id_eq" "(α : Type) (xs : List α) :
    @Eq (List α) (@List.rec.{1, 0} α (fun _ => List α) (@List.nil α)
      (fun h _ ih => @List.cons α h ih) xs) xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => exact congrArg (List.cons h) ih",
    mk `List.length "list_length_nil" "(α : Type) :
    @Eq Nat (@List.length α (@List.nil α)) (nat_lit 0) := rfl",
    mk `List.length "list_length_cons" "(α : Type) (x : α) (xs : List α) :
    @Eq Nat (@List.length α (@List.cons α x xs)) (Nat.succ (@List.length α xs)) := rfl",
    mk `List.concat "list_concat_nil" "(α : Type) (v : α) :
    @Eq (List α) (@List.concat α (@List.nil α) v) (@List.cons α v (@List.nil α)) := rfl",
    mk `List.concat "list_concat_cons" "(α : Type) (x : α) (xs : List α) (v : α) :
    @Eq (List α) (@List.concat α (@List.cons α x xs) v)
      (@List.cons α x (@List.concat α xs v)) := rfl",
    mk `List.dropLast "list_dropLast_nil" "(α : Type) :
    @Eq (List α) (@List.dropLast α (@List.nil α)) (@List.nil α) := rfl",
    mk `List.dropLast "list_dropLast_single" "(α : Type) (x : α) :
    @Eq (List α) (@List.dropLast α (@List.cons α x (@List.nil α))) (@List.nil α) := rfl",
    mk `List.dropLast "list_dropLast_cons2" "(α : Type) (x y : α) (xs : List α) :
    @Eq (List α) (@List.dropLast α (@List.cons α x (@List.cons α y xs)))
      (@List.cons α x (@List.dropLast α (@List.cons α y xs))) := rfl",
    mk `List.set "list_set_nil" "(α : Type) (i : Nat) (v : α) :
    @Eq (List α) (@List.set α (@List.nil α) i v) (@List.nil α) := rfl",
    mk `List.set "list_set_zero" "(α : Type) (x : α) (xs : List α) (v : α) :
    @Eq (List α) (@List.set α (@List.cons α x xs) (nat_lit 0) v) (@List.cons α v xs) := rfl",
    mk `List.set "list_set_succ" "(α : Type) (x : α) (xs : List α) (i : Nat) (v : α) :
    @Eq (List α) (@List.set α (@List.cons α x xs) (Nat.succ i) v)
      (@List.cons α x (@List.set α xs i v)) := rfl",
    mk `List.getD "list_getD_nil" "(α : Type) (i : Nat) (d : α) :
    @Eq α (@List.getD α (@List.nil α) i d) d := by
  simp [List.getD]",
    mk `List.getD "list_getD_zero" "(α : Type) (x : α) (xs : List α) (d : α) :
    @Eq α (@List.getD α (@List.cons α x xs) (nat_lit 0) d) x := by
  simp [List.getD]",
    mk `List.getD "list_getD_succ" "(α : Type) (x : α) (xs : List α) (i : Nat) (d : α) :
    @Eq α (@List.getD α (@List.cons α x xs) (Nat.succ i) d) (@List.getD α xs i d) := by
  simp [List.getD]" ]

/-- The operations that have an equation. -/
def operations : Lean.NameSet := equations.foldl (fun s e => s.insert e.operation) {}

/-- **The consumer's other pinned primitives built on arrays**: the `ByteArray` and `String`
operations IxCC pins (`ArrayPins.fixed.byteArrayOps`, `stringOps` and the variants). The consumer
evaluates them as primitives, so their bodies, which use `Array` operations, never run; the walk
does not enter them. (A `panic!`'s message reaches `Nat.repr`, `String.ofList` and
`List.toByteArray`, which ends in `ByteArray.push`.) -/
def otherPrimitives : Lean.NameSet :=
  [`ByteArray.emptyWithCapacity, `ByteArray.empty, `ByteArray.size, `ByteArray.get,
   `ByteArray.set, `ByteArray.push, `ByteArray.extract, `ByteArray.copySlice, `ByteArray.uget,
   `ByteArray.uset, `ByteArray.get!, `ByteArray.set!, `String.ofByteArray, `String.toByteArray,
   `String.utf8ByteSize, `String.getUTF8Byte, `String.push, `String.append].foldl
    (·.insert ·) {}

/-- The constants of a term outside its binders' types: not in a binder's type (of a `λ` or a
`let`), and not in a `∀` at all (a type in value position). A type never runs. -/
partial def runConsts (e : Lean.Expr) (acc : Array Lean.Name := #[]) : Array Lean.Name :=
  match e with
  | .const n _ => acc.push n
  | .app f a => runConsts a (runConsts f acc)
  | .lam _ _ b _ => runConsts b acc
  | .letE _ _ v b _ => runConsts b (runConsts v acc)
  | .mdata _ b => runConsts b acc
  | .proj _ _ b => runConsts b acc
  | _ => acc

/-- **The `Array` operations reached outside theorems and types**: a dependency walk from `roots`
over the values of definitions and opaques and the rules of recursors (as
`WordEquations.reachedOutsideTheorems`), entering no theorem, no declaration's type and, inside a
value, no binder's type (`runConsts`), recording and not entering the operations of `operations`,
and not entering the consumer's other primitives built on arrays (`otherPrimitives`).
It does not enter a definition of type `Lean.Syntax`: an `autoParam` names its tactic's syntax as
such a constant (`_auto_1`, whose value builds the syntax with `Array.push`), and a `for` loop over
a range carries one (`Std.Legacy.Range.forIn'.loop`), as a type argument; that syntax is data for
the elaborator, never run by the program. An operation reached only through a proof, a type or a
tactic's syntax adds none (a program that does run `Syntax` gets no array equation from it, so its
arrays stay theorem-free pins, which a grounding refuses: fail-closed). -/
partial def reachedOutsideTheorems (env : Lean.Environment) (roots : List Lean.Name) :
    Lean.NameSet :=
  go roots {} {}
where
  go : List Lean.Name → Lean.NameSet → Lean.NameSet → Lean.NameSet
    | [], _, found => found
    | n :: rest, seen, found =>
      if seen.contains n then go rest seen found
      else if operations.contains n then go rest (seen.insert n) (found.insert n)
      else if otherPrimitives.contains n then go rest (seen.insert n) found
      else
        let refs : Array Lean.Name := match env.find? n with
          | some (.defnInfo v) =>
            if v.type.isConstOf ``Lean.Syntax then #[] else runConsts v.value
          | some (.opaqueInfo v) => runConsts v.value
          | some (.recInfo v) => v.rules.foldl (fun acc r => runConsts r.rhs acc) #[]
          | _ => #[]
        go (refs.toList ++ rest) (seen.insert n) found

/-- The equations to add for the `Array` operations `ops` (`reachedOutsideTheorems`): each
operation's, and, when there is any, the `List` helpers; those not already in the environment,
in the order of `equations` then `listHelpers`. Empty when `ops` is. -/
def neededFor (env : Lean.Environment) (ops : Lean.NameSet) : List Equation :=
  let eqs := equations.filter fun e => ops.contains e.operation
  if eqs.isEmpty then []
  else (eqs ++ listHelpers).filter fun e => !env.contains e.theoremName

end Ix.Compile.ArrayEquations

end
