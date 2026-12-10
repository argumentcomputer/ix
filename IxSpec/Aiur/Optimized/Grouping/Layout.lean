import Aiur.Optimized.Grouping
import Aiur.Optimized.PolynomialIdentity

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

structure Lookup (F : Type) where
  enable : Polynomial F
  args : List (Polynomial F)

structure Member (F : Type) where
  name : String
  columns : Array Nat
  selector : Nat
  /-- Private message arguments of degree two, populated after the source row. -/
  writes : List (Nat × Polynomial F) := []
  origin : Chip F
  privateCols : List Nat
  /-- Per-member slot assignment mapping each logical lookup index
  `0 .. origin.sends.length + origin.memory.length - 1` to its physical slot
  index in `Layout.sends`. Empty defaults to the identity map `i ↦ i`. -/
  slotMap : Array Nat := #[]

def slotOf (slotMap : Array Nat) (i : Nat) : Nat := slotMap[i]?.getD i
def bucketOf (slotMap : Array Nat) (n s : Nat) : List Nat :=
  (List.range n).filter fun i => slotOf slotMap i == s

def Member.source (m : Member F) : Chip F := Activation.compile m.origin
def Member.sourceSelector (m : Member F) : Nat := m.origin.numVars
def Member.slotIndex (m : Member F) (i : Nat) : Nat := slotOf m.slotMap i
def Member.numLookups (m : Member F) : Nat := m.origin.sends.length + m.origin.memory.length
def Member.bucket (m : Member F) (s : Nat) : List Nat :=
  bucketOf m.slotMap m.numLookups s

structure Layout (F : Type) where
  name : String
  width : Nat
  members : List (Member F)
  receive : List (Polynomial F)
  sends : List (Lookup F)

def rename (columns : Array Nat) (p : Polynomial F) : Polynomial F :=
  p.subst (fun v => .var (columns[v]?.getD 0))

def plus (a b : Polynomial F) : Polynomial F := Polynomial.simplify (.add a b)
def sum (ps : List (Polynomial F)) : Polynomial F := ps.foldl plus (.const 0)

def Member.constraints (m : Member F) : List (Polynomial F) :=
  (member m.source m.sourceSelector m.privateCols).constraints.map (rename m.columns) ++
    m.writes.flatMap fun (column, value) =>
      [.mul (.var m.selector) (.sub (.var column) value), privateZero m.selector column]

def exclusions : List (Polynomial F) → List (Polynomial F)
  | [] => []
  | s :: ss => .mul s (sum ss) :: exclusions ss

def Layout.activation (g : Layout F) : Polynomial F :=
  sum (g.members.map fun m => .var m.selector)

def Layout.rawConstraints (g : Layout F) : List (Polynomial F) :=
  g.members.flatMap Member.constraints ++ exclusions (g.members.map fun m => .var m.selector)

def Layout.constraints (g : Layout F) : List (Polynomial F) :=
  (g.rawConstraints.map Polynomial.simplify).filter (· != .const 0)

def plusArgs (xs ys : List (Polynomial F)) : List (Polynomial F) :=
  (List.range (max xs.length ys.length)).map fun i =>
    plus (xs[i]?.getD (.const 0)) (ys[i]?.getD (.const 0))

def encodeSend (id : String → Except String Nat) (s : Send F) : Except String (Lookup F) := do
  let callee ← id s.channel
  return Lookup.mk s.enable ([.const 1, .const callee] ++
    s.args.flatMap WireValue.words ++ s.result.words.map .var)

def messages (id : String → Except String Nat) (source : Chip F) :
    Except String (List (Polynomial F) × List (Lookup F)) := do
  let call ← id source.name
  let receive := [.const 1, .const call] ++
    (source.inputs.flatMap WireValue.words).map .var ++ source.output.words
  let sends ← source.sends.mapM (encodeSend id)
  let memory := source.memory.map fun m =>
    Lookup.mk m.enable ([.const 2, .const m.value.words.length, m.address] ++ m.value.words)
  return (receive, sends ++ memory)

end Aiur.Optimized.Grouping
