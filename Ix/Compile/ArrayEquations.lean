/-
  Equations for the bound array constants (`ix compile --array-equations`).

  A consumer that evaluates `Array` and `ByteArray` operations as primitives (IxCC, lane
  `src-prims`, `IxCC/IxCC/Src/Table/Arr.lean`) gives each bound constant its meaning by one stored
  theorem: the conjunction of the constant's canonical equation over its family's tower
  (`Array.mk xs`, `ByteArray.mk (Array.mk xs)`), stated as the tower of a `List` function of `xs`,
  and the constructor equations of each `List` function it names, so that the kernel's model fixes
  each such function with no further pin. Every conjunct holds by `rfl` on Lean 4.34.1's reference
  bodies. The consumer compares each statement with the one it expects, syntactically, so the
  statements below are fixed in that form: explicit applications with explicit universes, raw
  literals (`nat_lit`), `Nat.succ` for a successor, and a bound proof as
  `Nat.le (Nat.succ i) n`.

  `ArrayEquations.neededFor` adds the theorem of every bound constant the closure reaches outside
  theorems (`reachedOutsideTheorems`, from the compile's roots), elaborating the statements in the
  environment being compiled (Lean's `Init` is all they need), so that they join the closure as
  seeds; `Equations.theorems` names each in the sidecar (kind `arr`).
-/
module
public import Lean.Elab.Frontend

public section

namespace Ix.Compile.ArrayEquations

open Lean Elab

/-- The namespace of the theorems (`IxArrayEquations.Array_push`, …). -/
def theoremNamespace : String := "IxArrayEquations"

/-- One equation: the bound constant (`Array.push`), the theorem's name and its text. -/
structure Equation where
  operation : Lean.Name
  theoremName : Lean.Name
  text : String
  deriving Inhabited

/-- The `List` constructor equations at a list universe `lv` and element type `el`, closed under
`pre` (`(α : Type u) ` for an `Array`, nothing for a `ByteArray` at `UInt8`). -/
def canon (pre lv el : String) : String → String
  | "lengthNil" => all pre s!"@List.length.\{{lv}} {el} (@List.nil.\{{lv}} {el}) = nat_lit 0"
  | "lengthCons" => all s!"{pre}(x : {el}) (xs : List.\{{lv}} {el}) "
      s!"@List.length.\{{lv}} {el} (@List.cons.\{{lv}} {el} x xs) = Nat.succ (@List.length.\{{lv}} {el} xs)"
  | "concatNil" => all s!"{pre}(v : {el}) "
      s!"@List.concat.\{{lv}} {el} (@List.nil.\{{lv}} {el}) v = @List.cons.\{{lv}} {el} v (@List.nil.\{{lv}} {el})"
  | "concatCons" => all s!"{pre}(x : {el}) (xs : List.\{{lv}} {el}) (v : {el}) "
      s!"@List.concat.\{{lv}} {el} (@List.cons.\{{lv}} {el} x xs) v = @List.cons.\{{lv}} {el} x (@List.concat.\{{lv}} {el} xs v)"
  | "setNil" => all s!"{pre}(i : Nat) (v : {el}) "
      s!"@List.set.\{{lv}} {el} (@List.nil.\{{lv}} {el}) i v = @List.nil.\{{lv}} {el}"
  | "setConsZero" => all s!"{pre}(x : {el}) (xs : List.\{{lv}} {el}) (v : {el}) "
      s!"@List.set.\{{lv}} {el} (@List.cons.\{{lv}} {el} x xs) (nat_lit 0) v = @List.cons.\{{lv}} {el} v xs"
  | "setConsSucc" => all s!"{pre}(x : {el}) (xs : List.\{{lv}} {el}) (i : Nat) (v : {el}) "
      s!"@List.set.\{{lv}} {el} (@List.cons.\{{lv}} {el} x xs) (Nat.succ i) v = @List.cons.\{{lv}} {el} x (@List.set.\{{lv}} {el} xs i v)"
  | "dropLastNil" => all pre
      s!"@List.dropLast.\{{lv}} {el} (@List.nil.\{{lv}} {el}) = @List.nil.\{{lv}} {el}"
  | "dropLastSingle" => all s!"{pre}(x : {el}) "
      s!"@List.dropLast.\{{lv}} {el} (@List.cons.\{{lv}} {el} x (@List.nil.\{{lv}} {el})) = @List.nil.\{{lv}} {el}"
  | "dropLastConsCons" => all s!"{pre}(x : {el}) (y : {el}) (ys : List.\{{lv}} {el}) "
      s!"@List.dropLast.\{{lv}} {el} (@List.cons.\{{lv}} {el} x (@List.cons.\{{lv}} {el} y ys)) = @List.cons.\{{lv}} {el} x (@List.dropLast.\{{lv}} {el} (@List.cons.\{{lv}} {el} y ys))"
  | "replicateZero" => all s!"{pre}(v : {el}) "
      s!"@List.replicate.\{{lv}} {el} (nat_lit 0) v = @List.nil.\{{lv}} {el}"
  | "replicateSucc" => all s!"{pre}(n : Nat) (v : {el}) "
      s!"@List.replicate.\{{lv}} {el} (Nat.succ n) v = @List.cons.\{{lv}} {el} v (@List.replicate.\{{lv}} {el} n v)"
  | "appendNil" => all s!"{pre}(ys : List.\{{lv}} {el}) "
      s!"@List.append.\{{lv}} {el} (@List.nil.\{{lv}} {el}) ys = ys"
  | "appendCons" => all s!"{pre}(x : {el}) (xs : List.\{{lv}} {el}) (ys : List.\{{lv}} {el}) "
      s!"@List.append.\{{lv}} {el} (@List.cons.\{{lv}} {el} x xs) ys = @List.cons.\{{lv}} {el} x (@List.append.\{{lv}} {el} xs ys)"
  | _ => "False"
where
  /-- `(∀ binders, body)`, or `(body)` with no binder. -/
  all (binders body : String) : String :=
    if binders.isEmpty then s!"({body})" else s!"(∀ {binders}, {body})"

/-- The `Array` family: element type `α : Type u`. -/
def arrayCanon : String → String := canon "(α : Type u) " "u" "α"

/-- The `ByteArray` family: element type `UInt8`, lists at universe 0. -/
def byteCanon : String → String := canon "" "0" "UInt8"

/-- The `Array` tower `Array.mk xs` at `α`. -/
def mkA (xs : String) : String := s!"(@Array.mk.\{u} α {xs})"

/-- The `ByteArray` tower `ByteArray.mk (Array.mk xs)` at `UInt8`. -/
def mkB (xs : String) : String := s!"(ByteArray.mk (@Array.mk.\{0} UInt8 {xs}))"

/-- One theorem: the conjunction of `parts`, each closed and proved by `rfl`. -/
def theoremText (name : Lean.Name) (univ : Bool) (parts : List String) : String :=
  let lv := if univ then ".{u}" else ""
  s!"theorem {name}{lv} :\n    {" ∧\n    ".intercalate parts} := by\n  \
    and_intros <;> intros <;> rfl\n"

/-- **The representation primitives of arbitrary-precision `Nat`** (IxCC's `IxCC.NatRep.toLimbs`
and `ofLimbs`; consumer family `limbs`, `IxCC.Src.Table.limbsEqnBody`, bignat lane `nat-src`):
reached only where the closure holds IxCC's `IxCC.Nat.Rep`, whose theorems `toLimbs_canon` and
`ofLimbs_canon` state exactly these and prove them (they hold by induction, not by `rfl`). `B` is
`2^64`. -/
def natRep : List Equation :=
  let thm := fun (s : String) => (theoremNamespace ++ "." ++ s).toName
  let B := "(nat_lit 18446744073709551616)"
  let arrU64 := "(Array.{0} UInt64)"
  let mkU := fun (xs : String) => s!"(@Array.mk.\{0} UInt64 {xs})"
  let nilU := "(@List.nil.{0} UInt64)"
  let consU := fun (x xs : String) => s!"(@List.cons.\{0} UInt64 {x} {xs})"
  let text := fun (name : Lean.Name) (stmt proof : String) =>
    s!"theorem {name} :\n    {stmt} :=\n  {proof}\n"
  [ { operation := `IxCC.NatRep.toLimbs, theoremName := thm "NatRep_toLimbs",
      text := text (thm "NatRep_toLimbs")
        (s!"@Eq.\{1} {arrU64} (IxCC.NatRep.toLimbs (nat_lit 0)) {mkU nilU} ∧\n    " ++
          s!"∀ (m : Nat) (xs : List.\{0} UInt64), " ++
          s!"@Eq.\{1} {arrU64} (IxCC.NatRep.toLimbs (Nat.div (Nat.succ m) {B})) {mkU "xs"} → " ++
          s!"@Eq.\{1} {arrU64} (IxCC.NatRep.toLimbs (Nat.succ m)) " ++
          mkU (consU s!"(UInt64.ofNat (Nat.mod (Nat.succ m) {B}))" "xs"))
        "IxCC.NatRep.toLimbs_canon" },
    { operation := `IxCC.NatRep.ofLimbs, theoremName := thm "NatRep_ofLimbs",
      text := text (thm "NatRep_ofLimbs")
        (s!"@Eq.\{1} Nat (IxCC.NatRep.ofLimbs {mkU nilU}) (nat_lit 0) ∧\n    " ++
          s!"∀ (x : Nat) (ls : List.\{0} UInt64), " ++
          s!"@Eq.\{1} Nat (IxCC.NatRep.ofLimbs {mkU (consU "(UInt64.ofNat x)" "ls")}) " ++
          s!"(Nat.add (Nat.mod x {B}) (Nat.mul {B} (IxCC.NatRep.ofLimbs {mkU "ls"})))")
        "IxCC.NatRep.ofLimbs_canon" } ]

/-- **The equations, one per bound constant** (the order of `IxCC.Src.ArrConst.all`, then
`natRep`). -/
def all : List Equation :=
  let thm := fun (s : String) => (theoremNamespace ++ "." ++ s).toName
  let a := fun (op thmName : String) (parts : List String) =>
    ({ operation := op.toName, theoremName := thm thmName,
       text := theoremText (thm thmName) true parts } : Equation)
  let b := fun (op thmName : String) (parts : List String) =>
    ({ operation := op.toName, theoremName := thm thmName,
       text := theoremText (thm thmName) false parts } : Equation)
  let lenA := s!"@List.length.\{u} α"
  let lenB := "@List.length.{0} UInt8"
  let consA := fun (x xs : String) => s!"(@List.cons.\{u} α {x} {xs})"
  let consB := fun (x xs : String) => s!"(@List.cons.\{0} UInt8 {x} {xs})"
  [ a "Array.emptyWithCapacity" "Array_emptyWithCapacity"
      [s!"(∀ (α : Type u) (c : Nat), @Array.emptyWithCapacity.\{u} α c = {mkA "(@List.nil.{u} α)"})"],
    a "Array.replicate" "Array_replicate"
      [s!"(∀ (α : Type u) (n : Nat) (v : α), @Array.replicate.\{u} α n v = {mkA "(@List.replicate.{u} α n v)"})",
       arrayCanon "replicateZero", arrayCanon "replicateSucc"],
    a "Array.size" "Array_size"
      [s!"(∀ (α : Type u) (xs : List.\{u} α), @Array.size.\{u} α {mkA "xs"} = {lenA} xs)",
       arrayCanon "lengthNil", arrayCanon "lengthCons"],
    a "Array.getInternal" "Array_getInternal"
      [s!"(∀ (α : Type u) (x : α) (xs : List.\{u} α) (h : Nat.le (Nat.succ (nat_lit 0)) ({lenA} {consA "x" "xs"})), @Array.getInternal.\{u} α {mkA (consA "x" "xs")} (nat_lit 0) h = x)",
       s!"(∀ (α : Type u) (x : α) (xs : List.\{u} α) (i : Nat) (h : Nat.le (Nat.succ (Nat.succ i)) ({lenA} {consA "x" "xs"})) (h' : Nat.le (Nat.succ i) ({lenA} xs)), @Array.getInternal.\{u} α {mkA (consA "x" "xs")} (Nat.succ i) h = @Array.getInternal.\{u} α {mkA "xs"} i h')"],
    a "Array.set" "Array_set"
      [s!"(∀ (α : Type u) (xs : List.\{u} α) (i : Nat) (v : α) (h : Nat.le (Nat.succ i) ({lenA} xs)), @Array.set.\{u} α {mkA "xs"} i v h = {mkA "(@List.set.{u} α xs i v)"})",
       arrayCanon "setNil", arrayCanon "setConsZero", arrayCanon "setConsSucc"],
    a "Array.push" "Array_push"
      [s!"(∀ (α : Type u) (xs : List.\{u} α) (v : α), @Array.push.\{u} α {mkA "xs"} v = {mkA "(@List.concat.{u} α xs v)"})",
       arrayCanon "concatNil", arrayCanon "concatCons"],
    a "Array.pop" "Array_pop"
      [s!"(∀ (α : Type u) (xs : List.\{u} α), @Array.pop.\{u} α {mkA "xs"} = {mkA "(@List.dropLast.{u} α xs)"})",
       arrayCanon "dropLastNil", arrayCanon "dropLastSingle", arrayCanon "dropLastConsCons"],
    b "ByteArray.emptyWithCapacity" "ByteArray_emptyWithCapacity"
      [s!"(∀ (c : Nat), ByteArray.emptyWithCapacity c = {mkB "(@List.nil.{0} UInt8)"})"],
    b "ByteArray.size" "ByteArray_size"
      [s!"(∀ (xs : List.\{0} UInt8), ByteArray.size {mkB "xs"} = {lenB} xs)",
       byteCanon "lengthNil", byteCanon "lengthCons"],
    b "ByteArray.get" "ByteArray_get"
      [s!"(∀ (x : UInt8) (xs : List.\{0} UInt8) (h : Nat.le (Nat.succ (nat_lit 0)) ({lenB} {consB "x" "xs"})), ByteArray.get {mkB (consB "x" "xs")} (nat_lit 0) h = x)",
       s!"(∀ (x : UInt8) (xs : List.\{0} UInt8) (i : Nat) (h : Nat.le (Nat.succ (Nat.succ i)) ({lenB} {consB "x" "xs"})) (h' : Nat.le (Nat.succ i) ({lenB} xs)), ByteArray.get {mkB (consB "x" "xs")} (Nat.succ i) h = ByteArray.get {mkB "xs"} i h')"],
    b "ByteArray.set" "ByteArray_set"
      [s!"(∀ (xs : List.\{0} UInt8) (i : Nat) (v : UInt8) (h : Nat.le (Nat.succ i) ({lenB} xs)), ByteArray.set {mkB "xs"} i v h = {mkB "(@List.set.{0} UInt8 xs i v)"})",
       byteCanon "setNil", byteCanon "setConsZero", byteCanon "setConsSucc"],
    b "ByteArray.push" "ByteArray_push"
      [s!"(∀ (xs : List.\{0} UInt8) (v : UInt8), ByteArray.push {mkB "xs"} v = {mkB "(@List.concat.{0} UInt8 xs v)"})",
       byteCanon "concatNil", byteCanon "concatCons"],
    b "ByteArray.append" "ByteArray_append"
      [s!"(∀ (xs ys : List.\{0} UInt8), ByteArray.append {mkB "xs"} {mkB "ys"} = {mkB "(@List.append.{0} UInt8 xs ys)"})",
       byteCanon "appendNil", byteCanon "appendCons"] ] ++ natRep

/-- The bound constants that have an equation. -/
def operations : Lean.NameSet := all.foldl (fun s e => s.insert e.operation) {}

/-- **The bound array constants reached outside theorems**: the walk of
`Ix.Compile.WordEquations.reachedOutsideTheorems` (the values of definitions and opaques and the
rules of recursors; no theorem, no declaration type), stopping at a bound constant (a consumer that
takes it as a primitive does not run its body). -/
partial def reachedOutsideTheorems (env : Lean.Environment) (roots : List Lean.Name) :
    Lean.NameSet :=
  go roots {} {}
where
  go : List Lean.Name → Lean.NameSet → Lean.NameSet → Lean.NameSet
    | [], _, found => found
    | n :: rest, seen, found =>
      if seen.contains n then go rest seen found
      else if operations.contains n then go rest (seen.insert n) (found.insert n)
      else
        let refs : Array Lean.Name := match env.find? n with
          | some (.defnInfo v) => v.value.getUsedConstants
          | some (.opaqueInfo v) => v.value.getUsedConstants
          | some (.recInfo v) => v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
          | _ => #[]
        go (refs.toList ++ rest) (seen.insert n) found

/-- The equations of the bound constants `ops` not already in `env`, in the order of `all`. -/
def neededFor (env : Lean.Environment) (ops : Lean.NameSet) : List Equation :=
  all.filter fun e => ops.contains e.operation && !env.contains e.theoremName

/-- Elaborate `eqs` in `env` (every statement checked by Lean's kernel as any theorem is). -/
def add (env : Lean.Environment) (eqs : List Equation) : IO Lean.Environment := do
  if eqs.isEmpty then return env
  let text := String.join (eqs.map (·.text))
  let inputCtx := Parser.mkInputContext text "<ix-array-equations>"
  let s ← IO.processCommands inputCtx {} (Command.mkState env {} {})
  let msgs := s.commandState.messages
  if msgs.hasErrors then
    throw <| IO.userError <| "array equations:\n" ++ "\n".intercalate
      (← msgs.toList.mapM (·.toString))
  return s.commandState.env

end Ix.Compile.ArrayEquations

end
