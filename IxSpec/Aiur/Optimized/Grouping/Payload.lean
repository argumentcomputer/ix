import Aiur.Optimized.Grouping.Substitution
import Aiur.Optimized.Grouping.Exclusions
import Aiur.Circuit.Erasure

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- Logical schemas accompany the actual scalar message expressions. The
numeric channel/width tags are checked separately, including unused slots. -/
structure Payload (α : Type) where
  root : Message α
  calls : List (α × Message α)
  cells : List (α × α × WireValue α)
  deriving DecidableEq

def mapMessage (f : α → β) (m : Message α) : Message β :=
  ⟨m.channel, m.args.map (WireValue.map f), m.result.map f⟩

def Payload.map (f : α → β) (p : Payload α) : Payload β :=
  ⟨mapMessage f p.root, p.calls.map (fun (e, m) => (f e, mapMessage f m)),
    p.cells.map (fun (e, address, value) => (f e, f address, value.map f))⟩

def Payload.denote (p : Payload (Polynomial F)) (a : Nat → F) : Payload F :=
  p.map (fun p => p.denote a)

def Payload.subst (p : Payload (Polynomial F)) (r : Nat → Polynomial F) : Payload (Polynomial F) :=
  p.map (Polynomial.subst r)

def Payload.Identical (p q : Payload (Polynomial F)) : Prop :=
  p.map Polynomial.simplify = q.map Polynomial.simplify

instance (p q : Payload (Polynomial F)) : Decidable (p.Identical q) := by
  unfold Payload.Identical
  infer_instance

def Payload.MemoryValid (p : Payload F) (rom : WireROM F) : Prop :=
  ∀ cell ∈ p.cells, cell.1 = 1 → (cell.2.1, cell.2.2) ∈ rom.entries

def Payload.requirements (p : Payload F) : List (Message F) :=
  p.calls.filterMap fun (e, m) => if e = 1 then some m else none

/-- Active equivalence of two concrete payloads: equal root, equal enables on
every call and memory entry, and equal payloads whenever enabled (`e = 1`).
Used when intra-chip `C2` compaction shares a physical slot across mutually
exclusive lookups so inactive entries hold another branch's words. -/
def Payload.ActiveEquiv (p q : Payload F) : Prop :=
  p.root = q.root ∧
  List.Forall₂ (fun (c₁ c₂ : F × Message F) => c₁.1 = c₂.1 ∧ (c₁.1 = 1 → c₁.2 = c₂.2))
    p.calls q.calls ∧
  List.Forall₂ (fun (c₁ c₂ : F × F × WireValue F) =>
    c₁.1 = c₂.1 ∧ (c₁.1 = 1 → c₁.2.1 = c₂.2.1 ∧ c₁.2.2 = c₂.2.2)) p.cells q.cells

def ofChip (c : Chip F) : Payload (Polynomial F) :=
  ⟨⟨c.name, c.inputs.map (WireValue.map .var), c.output⟩,
    c.sends.map (fun s => (s.enable, ⟨s.channel, s.args, s.result.map .var⟩)),
    c.memory.map (fun m => (m.enable, m.address, m.value))⟩

def word (ps : List (Polynomial F)) (i : Nat) : Polynomial F := ps[i]?.getD (.const 0)

/-- Decode with the static source signature, but read every word from the
emitted shared lookup. Extra padding and numeric tags are covered by Packets. -/
def decodeMessage (shape : Message α) (words : List β) : Message β :=
  ⟨shape.channel, Erasure.readWords (shape.args.map Erasure.shape) (words.drop 2),
    ⟨shape.result.type, (words.drop (2 + (shape.args.flatMap WireValue.words).length)).take shape.result.words.length⟩⟩

/-- Un-tagged enable and payload words (at positions `≥ 2`, matching `messages`)
for logical lookup `k` of member `m` (calls first, then memory cells). Used by
`Certificate` without depending on callable IDs. -/
def Member.rawPayloadAt (m : Member F) (k : Nat) : Polynomial F × List (Polynomial F) :=
  if hk : k < m.origin.sends.length then
    let s := m.origin.sends[k]'hk
    (s.enable, [.const 0, .const 0] ++ s.args.flatMap WireValue.words ++ s.result.words.map .var)
  else if hm : k - m.origin.sends.length < m.origin.memory.length then
    let mem := m.origin.memory[k - m.origin.sends.length]'hm
    (mem.enable, [.const 0, .const 0, mem.address] ++ mem.value.words)
  else
    (.const 0, [])

def Layout.slot (g : Layout F) (i : Nat) : Lookup F :=
  g.sends[i]?.getD ⟨.const 0, []⟩

def Layout.view (g : Layout F) (m : Member F) : Payload (Polynomial F) :=
  let source := ofChip m.origin
  ⟨decodeMessage source.root g.receive,
    source.calls.zipIdx.map fun ((origEnable, call), i) =>
      let s := m.slotIndex i
      let slot := g.slot s
      let enable := if (m.bucket s).length ≤ 1 then slot.enable else rename m.columns origEnable
      (enable, decodeMessage call slot.args),
    source.cells.zipIdx.map fun ((origEnable, _, value), i) =>
      let s := m.slotIndex (source.calls.length + i)
      let slot := g.slot s
      let enable := if (m.bucket s).length ≤ 1 then slot.enable else rename m.columns origEnable
      (enable, slot.args[2]?.getD (.const 0),
        ⟨value.type, (slot.args.drop 3).take value.words.length⟩)⟩

/-- This predicate checks memory using the words in the emitted shared
messages. Source-memory membership is a consequence of the certificate. -/
def Layout.ValidRow (g : Layout F) (rom : WireROM F) (a : Nat → F) : Prop :=
  Satisfies g.constraints a ∧ g.activation.denote a = 1 ∧
    ∀ m ∈ g.members, a m.selector = 1 → ((g.view m).denote a).MemoryValid rom

def Layout.LocalRule (g : Layout F) (rom : WireROM F) (root : Message F)
    (premises : List (Message F)) : Prop :=
  ∃ a m, m ∈ g.members ∧ g.ValidRow rom a ∧ a m.selector = 1 ∧
    ((g.view m).denote a).root = root ∧ ((g.view m).denote a).requirements = premises

end Aiur.Optimized.Grouping
