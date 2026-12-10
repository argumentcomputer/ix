import Aiur.Optimized.Grouping.Payload
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

deriving instance DecidableEq for Lookup
deriving instance DecidableEq for Member

def Member.project (m : Member F) (v : Nat) : Polynomial F := .var (m.columns[v]?.getD 0)

def Implied (constraints : List (Polynomial F)) (p : Polynomial F) : Prop :=
  p.Identical (.const 0) ∨ ∃ q ∈ constraints, p.Identical q

instance (constraints : List (Polynomial F)) (p : Polynomial F) : Decidable (Implied constraints p) := sorry

/-- A cheap structural filter; coefficients are deliberately ignored so this
does not require a hashing interface on the field. Collisions still undergo
the full polynomial comparison and have no bearing on correctness. -/
def equationKey : Polynomial F → UInt64
  | .const _ => 1
  | .var v => v.toUInt64 * 1099511628211 + 3
  | .add a b => ((equationKey a * 1099511628211) ^^^ equationKey b) + 5
  | .sub a b => ((equationKey a * 1099511628211) ^^^ equationKey b) + 7
  | .mul a b => ((equationKey a * 1099511628211) ^^^ equationKey b) + 11

/-- O(1)-lookup HashMap mirror of `replacement bindings`, inserting right-to-left
so the first matching entry in `bindings` wins identically to `List.find?`. -/
def replacementMap (bindings : List (Nat × Polynomial F)) : Std.HashMap Nat (Polynomial F) :=
  bindings.foldr (fun (k, val) acc => acc.insert k val) {}

/-- Fused `Polynomial.subst` + `Polynomial.simplify` taking a pre-simplified
replacement `f` (`∀ v, f v = (g v).simplify`) and short-circuiting `0 * b = 0`
without traversing `b`. -/
def substSimpPre (f : Nat → Polynomial F) : Polynomial F → Polynomial F
  | .const value => .const value
  | .var id => f id
  | .add a b =>
      match substSimpPre f a, substSimpPre f b with
      | .const a, .const b => .const (a + b)
      | .const a, b => if a = 0 then b else .add (.const a) b
      | a, .const b => if b = 0 then a else .add a (.const b)
      | a, b => .add a b
  | .sub a b =>
      let a := substSimpPre f a
      let b := substSimpPre f b
      if a == b then .const 0 else
      match a, b with
      | .const a, .const b => .const (a - b)
      | a, .const b => if b = 0 then a else .sub a (.const b)
      | a, b => .sub a b
  | .mul a b =>
      let a' := substSimpPre f a
      match a' with
      | .const c =>
          if c = 0 then .const 0
          else
            match substSimpPre f b with
            | .const b => .const (c * b)
            | b => if c = 1 then b else .mul (.const c) b
      | _ =>
          match substSimpPre f b with
          | .const b => if b = 0 then .const 0 else if b = 1 then a' else .mul a' (.const b)
          | b => .mul a' b

/-- Eagerly precomputed O(1)-lookup HashMap mirror of `g.back mode`, computed once
per member (returns a data structure so Lean never eta-expands table construction
inside the per-variable lookup closure). -/
def Layout.backSimpMap (g : Layout F) (mode : Option Nat) : Std.HashMap Nat (Polynomial F) :=
  let baseB := g.baseBindings mode
  let baseMap : Std.HashMap Nat (Polynomial F) := replacementMap baseB
  let baseFn : Nat → Polynomial F := fun v => baseMap.getD v (.var v)
  let backB := g.members.flatMap fun m => m.writes.map fun (column, value) =>
    (column, if mode = some m.selector then substSimpPre baseFn value else .const 0)
  replacementMap (backB ++ baseB)

/-- Precomputed O(1)-lookup tables for `m.embedding`, stored as a plain structure
so Lean computes all three hash tables once per member rather than per variable. -/
structure EmbeddingTable (F : Type) where
  colSet : Std.HashSet Nat
  origMap : Std.HashMap Nat (Polynomial F)
  writesMap : Std.HashMap Nat (Polynomial F)

def EmbeddingTable.eval (t : EmbeddingTable F) (v : Nat) : Polynomial F :=
  match t.writesMap[v]? with
  | some p => p
  | none => if t.colSet.contains v then t.origMap.getD v (.var v) else .const 0

/-- Eagerly precomputed O(1)-lookup table for `m.embedding`, computed once per member. -/
def Member.embeddingSimpTable (m : Member F) : EmbeddingTable F :=
  let colSet : Std.HashSet Nat := m.columns.toList.foldl (fun acc x => acc.insert x) {}
  let origMap : Std.HashMap Nat (Polynomial F) :=
    replacementMap (((List.range m.origin.numVars).map fun v => (m.columns[v]?.getD 0, .var v)) ++
      [(m.selector, .const 1)])
  let baseFn : Nat → Polynomial F :=
    fun col => if colSet.contains col then origMap.getD col (.var col) else .const 0
  let writesMap : Std.HashMap Nat (Polynomial F) :=
    replacementMap (m.writes.map fun (col, val) => (col, substSimpPre baseFn val))
  { colSet, origMap, writesMap }

/-- O(1) HashMap-backed, zero-short-circuiting `allImpliedDecidable`. -/
def allImpliedDecidableFast (cs ps : List (Polynomial F))
    (repl fastRepl : Nat → Polynomial F)
    (hfast : ∀ v, fastRepl v = (repl v).simplify) :
    Decidable (∀ p ∈ ps, Implied cs (p.subst repl)) := sorry

/-- Normalize and fingerprint source equations once per member. The key only
filters comparisons; the proposition remains full polynomial equality. -/
def allImpliedDecidable (cs ps : List (Polynomial F)) (replacement : Nat → Polynomial F) :
    Decidable (∀ p ∈ ps, Implied cs (p.subst replacement)) :=
  allImpliedDecidableFast cs ps replacement (fun v => (replacement v).simplify) (fun _ => rfl)

/-- Whether any physical slot for member `m` compacts more than one logical lookup. -/
def Member.hasCompacted (m : Member F) : Bool :=
  (List.range m.numLookups).any fun i => (m.bucket (m.slotIndex i)).length > 1

/-- Check one intra-chip compacted slot (`(m.bucket s).length > 1`) for logical
lookup `idx` on payload positions `2 .. minLen - 1`. -/
def Member.CompactedSlotCheck (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) (idx : Nat) (minLen : Nat) : Prop :=
  let s := m.slotIndex idx
  let B := m.bucket s
  let slot := g.slot s
  ((rename m.columns (m.rawPayloadAt idx).1).subst left).Identical ((m.rawPayloadAt idx).1.subst right) ∧
  (∀ k ∈ B, ctx.isBool (m.rawPayloadAt k).1 = true) ∧
  ctx.allPairwiseExcl (B.map fun k => (m.rawPayloadAt k).1) = true ∧
  minLen ≤ slot.args.length ∧
  ∀ w ∈ List.range minLen, 2 ≤ w →
    ((word slot.args w).subst left).Identical
      ((sum (B.map fun k => ctx.gatedWord (m.rawPayloadAt k).1 (word (m.rawPayloadAt k).2 w))).subst right)

instance (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) (idx : Nat) (minLen : Nat) :
    Decidable (m.CompactedSlotCheck ctx g left right idx minLen) := sorry

/-- Decidable payload check supporting both uncompacted (exact `Identical`) and
`C2`-compacted (mutually-exclusive `gatedWord` superposition) slots. -/
def Member.PayloadCheckWith (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) : Prop :=
  let source := ofChip m.origin
  mapMessage Polynomial.simplify (mapMessage (Polynomial.subst left) (decodeMessage source.root g.receive)) =
    mapMessage Polynomial.simplify (mapMessage (Polynomial.subst right) source.root) ∧
  (∀ entry ∈ source.calls.zipIdx,
    let ((origEnable, call), i) := entry
    let s := m.slotIndex i
    let slot := g.slot s
    if (m.bucket s).length ≤ 1 then
      (slot.enable.subst left).Identical (origEnable.subst right) ∧
      mapMessage Polynomial.simplify (mapMessage (Polynomial.subst left) (decodeMessage call slot.args)) =
        mapMessage Polynomial.simplify (mapMessage (Polynomial.subst right) call)
    else
      m.CompactedSlotCheck ctx g left right i
        (2 + (call.args.flatMap WireValue.words).length + call.result.words.length)) ∧
  (∀ entry ∈ source.cells.zipIdx,
    let ((origEnable, addr, value), i) := entry
    let idx := source.calls.length + i
    let s := m.slotIndex idx
    let slot := g.slot s
    if (m.bucket s).length ≤ 1 then
      (slot.enable.subst left).Identical (origEnable.subst right) ∧
      ((word slot.args 2).subst left).Identical (addr.subst right) ∧
      (WireValue.mk value.type ((slot.args.drop 3).take value.words.length)).map
          (Polynomial.simplify ∘ Polynomial.subst left) =
        value.map (Polynomial.simplify ∘ Polynomial.subst right)
    else
      m.CompactedSlotCheck ctx g left right idx (3 + value.words.length))

instance (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) :
    Decidable (m.PayloadCheckWith ctx g left right) := sorry

def Member.PayloadCheck (g : Layout F) (m : Member F) (left right : Nat → Polynomial F) : Prop :=
  if m.hasCompacted then
    m.PayloadCheckWith (ExclCtx.ofConstraints m.origin.constraints) g left right
  else
    ((g.view m).subst left).Identical ((ofChip m.origin).subst right)

instance (g : Layout F) (m : Member F) (left right : Nat → Polynomial F) :
    Decidable (m.PayloadCheck g left right) := sorry

/-- Finite checks over actual output expressions and actual constraints.
All conditions are decidable polynomial/structural comparisons. -/
structure Certificate (sources : List (Chip F)) (g : Layout F) : Prop where
  sources_eq : g.members.map Member.origin = sources
  shapes : ∀ m ∈ g.members, m.Shape
  names : ∀ m ∈ g.members, m.name = m.origin.name
  formed : ∀ m ∈ g.members, m.origin.wellFormed = true
  unique : ∀ m ∈ g.members, ∀ n ∈ g.members, m.selector = n.selector → m = n
  project_payload : ∀ m ∈ g.members,
    m.PayloadCheck g (g.back (some m.selector)) m.project
  extend_payload : ∀ m ∈ g.members,
    m.PayloadCheck g m.embedding (fun v => .var v)
  extend_constraints : ∀ m ∈ g.members, ∀ p ∈ g.constraints,
    Implied m.origin.constraints (p.subst m.embedding)
  extend_selectors : ∀ m ∈ g.members, ∀ n ∈ g.members,
    (m.embedding n.selector).Identical (.const (selected (some m.selector) n))
  extend_activation : ∀ m ∈ g.members,
    (g.activation.subst m.embedding).Identical (.const 1)
  zero_constraints : Satisfies g.constraints (fun _ => 0)

end Aiur.Optimized.Grouping
