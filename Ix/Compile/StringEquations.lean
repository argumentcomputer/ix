/-
  Equations for `String.length`, `String.decEq`, and `ByteArray.validateUTF8`
  (`ix compile --equations`).

  `String.length` is the length of the list `String.toList` decodes, and that decoding is a
  well-founded recursion over the bytes (`ByteArray.utf8Decode?.go`) whose evaluation through the
  kernel terms allocates the decoded characters; `String.decEq` matches on the byte lists; and
  `ByteArray.validateUTF8` (called by `String.fromUTF8?`) is a well-founded recursion
  (`ByteArray.validateUTF8.go`). A consumer that compiles from the kernel-checked terms takes each
  through an equation of the kind `close` realizes for recursive definitions (`f xs = rhs`, the
  sidecar's `equations` rows): the right-hand sides here (`IxStringEquations.length`,
  `IxStringEquations.decEq`, `IxStringEquations.validateUTF8`) are a fold over the bytes counting
  the first bytes of code points, a comparison of the two byte arrays, and a structurally recursive
  fuel-bounded UTF-8 byte validator over `ByteArray`. Being theorems the kernel checks, they hold
  in every model of the environment.

  The proof of `String_length` uses `String.length_ofList` (pure list-based
  `String.Internal.utf8DecodeList_utf8Encode` in Lean 4.37+), avoiding `Array.extract_append`
  and `Array.extract_extract`, whose proofs exceed IxCC's limits on record size
  (`Ixon.V3.Constant.withinBudget`) or axiom-walk body nodes (`Src.Table.maxBodyNodes`).

  `close` (`Ix.Compile.Equations`) adds the text of every operation reached outside theorems and
  types (`reachedOutsideTheorems`), by elaborating it in the environment being compiled (Lean's
  `Init` is all it needs), so that it joins the closure as a seed, and names each operation with
  its theorem among the output's `equations` (`associations`). A closure that reaches neither
  operation gets nothing, and its output is what it was without this module.
-/
module
public import Ix.Compile.ArrayEquations

public section

namespace Ix.Compile.StringEquations

open Lean

open Ix.Compile.WordEquations (Equation)

/-- The namespace of the definitions and theorems (`IxStringEquations.String_length`, …). -/
def theoremNamespace : String := "IxStringEquations"

/-- `String.decEq s t = IxStringEquations.decEq s t`, where `decEq` decides `s = t` by comparing
the two strings' byte arrays (`ByteArray.beq`). -/
def decEqText : String := "
namespace IxStringEquations

theorem toByteArray_beq_iff (s t : String) : (s.toByteArray == t.toByteArray) = true ↔ s = t := by
  rw [← String.toByteArray_inj]
  show ByteArray.beq _ _ = true ↔ _
  unfold ByteArray.beq
  rw [beq_iff_eq, ByteArray.ext_iff]

def decEq (s t : String) : Decidable (s = t) :=
  decidable_of_iff _ (toByteArray_beq_iff s t)

theorem String_decEq (s t : String) : String.decEq s t = decEq s t := Subsingleton.elim _ _

end IxStringEquations
"

/-- `String.length s = IxStringEquations.length s`, where `length` folds over the bytes of `s`
counting those that start a code point (`UInt8.IsUTF8FirstByte`). -/
def lengthText : String := "
namespace IxStringEquations

def firstStep (n : Nat) (x : UInt8) : Nat := if x.IsUTF8FirstByte then n + 1 else n

def length (s : String) : Nat := s.toByteArray.data.foldl firstStep 0

theorem foldl_firstStep (l : List UInt8) (n : Nat) :
    l.foldl firstStep n = n + l.countP (fun x => decide x.IsUTF8FirstByte) := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.countP_cons, ih, firstStep]
    split <;> simp_all <;> omega

theorem countP_utf8EncodeChar (c : Char) :
    (String.utf8EncodeChar c).countP (fun x => decide x.IsUTF8FirstByte) = 1 := by
  have hpos : 0 < (String.utf8EncodeChar c).length := by
    rw [String.length_utf8EncodeChar]; exact Char.utf8Size_pos c
  have key : ∀ (l : List UInt8), (∀ i (hi : i < l.length), l[i].IsUTF8FirstByte ↔ i = 0) →
      0 < l.length → l.countP (fun x => decide x.IsUTF8FirstByte) = 1 := by
    intro l h hl
    match l, hl with
    | x :: xs, _ =>
      have hx : x.IsUTF8FirstByte := (h 0 (by simp)).2 rfl
      have hxs : xs.countP (fun x => decide x.IsUTF8FirstByte) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have := h (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        simp [this]
      simp [hx, hxs]
  exact key _ (fun i hi => UInt8.isUTF8FirstByte_getElem_utf8EncodeChar (hi := hi)) hpos

theorem String_length (s : String) : String.length s = length s := by
  obtain ⟨m, rfl⟩ := String.exists_eq_ofList s
  rw [String.length_ofList, length, String.toByteArray_ofList, ← Array.foldl_toList,
    List.utf8Encode, foldl_firstStep]
  dsimp only
  induction m with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.countP_append, countP_utf8EncodeChar, List.length_cons]
    omega

end IxStringEquations
"

/-- `ByteArray.validateUTF8 b = IxStringEquations.validateUTF8 b`, where `validateUTF8` runs a
structurally recursive fuel-bounded single-pass validator over the bytes of `b` (avoiding
`WellFounded.fix` so `String.fromUTF8?` compiles and grounds directly on `--stdin`). -/
def validateUTF8Text : String := "
namespace IxStringEquations

def validateGo (b : ByteArray) : Nat → Nat → Bool
  | 0, i => !(i < b.size)
  | fuel + 1, i =>
    if h : i < b.size then
      if ByteArray.validateUTF8At b i then
        let c := b[i]
        let step :=
          if c &&& 0x80 = 0 then 1
          else if c &&& 0xe0 = 0xc0 then 2
          else if c &&& 0xf0 = 0xe0 then 3
          else 4
        validateGo b fuel (i + step)
      else false
    else true

def validateUTF8 (b : ByteArray) : Bool := validateGo b b.size 0

theorem validateGo_eq (b : ByteArray) (fuel i : Nat) (hi : i ≤ b.size) (hf : b.size - i ≤ fuel) :
    ByteArray.validateUTF8.go b i hi = validateGo b fuel i := by
  induction fuel generalizing i with
  | zero =>
    unfold ByteArray.validateUTF8.go validateGo
    have hge : ¬ (i < b.size) := by omega
    simp [hge]
  | succ fuel ih =>
    unfold ByteArray.validateUTF8.go validateGo
    split
    · rename_i hlt
      split
      · rename_i hfalse
        simp [hfalse]
      · rename_i htrue
        simp only [htrue, ↓reduceIte]
        have hfb := ByteArray.isUTF8FirstByte_of_validateUTF8At htrue
        have hpos : 0 < (b[i]'hlt).utf8ByteSize hfb := UInt8.utf8ByteSize_pos _ hfb
        exact ih _ _ (by omega)
    · simp

theorem ByteArray_validateUTF8 (b : ByteArray) : ByteArray.validateUTF8 b = validateUTF8 b :=
  validateGo_eq b b.size 0 (Nat.zero_le _) (Nat.le_refl _)

end IxStringEquations
"

/-- One equation per operation: the operation's constant, the theorem's name and its text. -/
def equations : List Equation :=
  [ { operation := `String.decEq, theoremName := (theoremNamespace ++ ".String_decEq").toName
      text := decEqText },
    { operation := `String.length, theoremName := (theoremNamespace ++ ".String_length").toName
      text := lengthText },
    { operation := `ByteArray.validateUTF8
      theoremName := (theoremNamespace ++ ".ByteArray_validateUTF8").toName
      text := validateUTF8Text } ]

/-- The operations that have an equation. -/
def operations : Lean.NameSet := equations.foldl (fun s e => s.insert e.operation) {}

/-- The definitions the equations' right-hand sides run that `env` holds: once an equation is
added, the walks for the word and `Array` operations (`Ix.Compile.Equations.close`) start from
these too, since nothing among the roots reaches them. -/
def rightHandSides (env : Lean.Environment) : List Lean.Name :=
  [(theoremNamespace ++ ".decEq").toName,
   (theoremNamespace ++ ".length").toName,
   (theoremNamespace ++ ".validateUTF8").toName].filter env.contains

/-- **The `String` operations reached outside theorems and types**: a dependency walk from
`roots` over the values of definitions and opaques and the rules of recursors, entering no
theorem, no declaration's type and, inside a value, no binder's type
(`ArrayEquations.runConsts`), recording and not entering the operations of `operations`, and not
entering a definition of type `Lean.Syntax` (tactic syntax is data for the elaborator, never run;
`ArrayEquations.reachedOutsideTheorems`). An operation reached only through a proof or a type
adds none. -/
partial def reachedOutsideTheorems (env : Lean.Environment) (roots : List Lean.Name) :
    Lean.NameSet := Id.run do
  let mut seen : Std.HashSet Lean.Name := Std.HashSet.emptyWithCapacity 1024
  let mut found : Lean.NameSet := {}
  let mut stack : Array Lean.Name := roots.toArray.reverse
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if operations.contains n then
      found := found.insert n
      continue
    let refs : Array Lean.Name := match env.find? n with
      | some (.defnInfo v) =>
        if v.type.isConstOf ``Lean.Syntax then #[]
        else Ix.Compile.ArrayEquations.runConsts v.value
      | some (.opaqueInfo v) => Ix.Compile.ArrayEquations.runConsts v.value
      | some (.recInfo v) =>
        v.rules.foldl (fun acc r => Ix.Compile.ArrayEquations.runConsts r.rhs acc) #[]
      | _ => #[]
    for r in refs do
      if !seen.contains r then
        stack := stack.push r
  return found

/-- The equations to add for the operations `ops` (`reachedOutsideTheorems`): each operation's
not already in the environment, in the order of `equations`. Empty when `ops` is. -/
def neededFor (env : Lean.Environment) (ops : Lean.NameSet) : List Equation :=
  equations.filter fun e => ops.contains e.operation && !env.contains e.theoremName

/-- The (operation, theorem) pairs of the equations a closed constant list holds, in the order of
`equations`: the sidecar's `equations` rows for them (`Ix.Compile.Equations.close`). -/
def associations (closed : List Lean.Name) : List (Lean.Name × Lean.Name) :=
  let present : Lean.NameSet := closed.foldl (·.insert ·) {}
  (equations.filter (present.contains ·.theoremName)).map fun e => (e.operation, e.theoremName)

end Ix.Compile.StringEquations

end
