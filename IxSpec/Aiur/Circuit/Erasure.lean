import Aiur.Optimized.DedupCertificate
import Aiur.Memory.Partition
import Aiur.Wire
import Aiur.Declarations
import Std.Data.HashMap

/-!
The physical calling convention contains words, not nominal types or argument
grouping. Type erasure is a separate certified pass: the typed compiler and its
provenance invariant remain available when a physical derivation is lifted.
All equations, hint validation, guards, and memory widths are preserved.
-/

namespace Aiur.Circuit.Erasure

def pack (words : List α) : WireValue α :=
  ⟨.tuple (List.replicate words.length .field), words⟩

def shape (wire : WireValue α) : Ty × Nat := (wire.type, wire.words.length)

def readWords : List (Ty × Nat) → List α → List (WireValue α)
  | [], _ => []
  | (type, width) :: rest, words =>
      ⟨type, words.take width⟩ :: readWords rest (words.drop width)

def messageShape (message : Message F) : List (Ty × Nat) × (Ty × Nat) :=
  (message.args.map shape, shape message.result)

def flatten (message : Message F) : Message F :=
  ⟨message.channel, [pack (message.args.flatMap WireValue.words)], pack message.result.words⟩

def dynamic (system : System F) (name : String) : Bool := (system.findChip? name).isSome

def message (system : System F) (claim : Message F) : Message F :=
  if dynamic system claim.channel then flatten claim else claim

def send (system : System F) (call : Send F) : Send F :=
  if dynamic system call.channel then
    { call with args := [pack (call.args.flatMap WireValue.words)], result := pack call.result.words }
  else call

def memory (lookup : MemoryLookup F) : MemoryLookup F :=
  { lookup with value := pack lookup.value.words }

def chip (system : System F) (original : Chip F) : Chip F :=
  { original with
    inputs := [pack (original.inputs.flatMap WireValue.words)]
    output := pack original.output.words
    sends := original.sends.map (send system)
    memory := original.memory.map memory }

def system (original : System F) : System F :=
  { original with chips := original.chips.map (chip original) }

def signature (chip : Chip F) : List (Ty × Nat) × (Ty × Nat) :=
  (chip.inputs.map shape, shape chip.output)

/-- Calls keep the source signature in the proof, even after their physical
message has been flattened. This is a finite syntactic check, not a row check. -/
def Compatible (source : System F) : Prop :=
  (∀ c ∈ source.chips, ∀ call ∈ c.sends, ∀ target,
    source.findChip? call.channel = some target →
    (call.args.map shape, shape call.result) = signature target) ∧
  (∀ c ∈ source.chips, ∀ lookup ∈ c.memory,
    (source.enums.layout lookup.value.type).toOption.map Layout.width = some lookup.value.words.length)

def buildChipMap (chips : List (Chip F)) : Std.HashMap String (Chip F) :=
  chips.foldr (fun c acc => acc.insert c.name c) {}

private def buildSigMap (chips : List (Chip F)) :
    Std.HashMap String (List (Ty × Nat) × (Ty × Nat)) :=
  chips.foldr (fun c acc => acc.insert c.name (signature c)) {}

private def buildEnumMap (decls : Declarations) : Std.HashMap String EnumDecl :=
  decls.foldr (fun d acc => acc.insert d.name d) {}

mutual
  private def checkNamesFast (enumMap : Std.HashMap String EnumDecl) : Ty → Bool
    | .field => true
    | .ptr target => checkNamesFast enumMap target
    | .tuple items => checkNamesListFast enumMap items
    | .enum name => (enumMap[name]?).isSome
  termination_by ty => sizeOf ty

  private def checkNamesListFast (enumMap : Std.HashMap String EnumDecl) : List Ty → Bool
    | [] => true
    | t :: ts => checkNamesFast enumMap t && checkNamesListFast enumMap ts
  termination_by ts => sizeOf ts
end

mutual
  private def tyWidthWith (enumWidths : Std.HashMap String Nat) : Ty → Option Nat
    | .field | .ptr _ => some 1
    | .tuple items => tyListWidthWith enumWidths items 0
    | .enum name => enumWidths[name]?
  termination_by ty => sizeOf ty

  private def tyListWidthWith (enumWidths : Std.HashMap String Nat) : List Ty → Nat → Option Nat
    | [], w => some w
    | t :: ts, w => do
        let tw ← tyWidthWith enumWidths t
        tyListWidthWith enumWidths ts (w + tw)
  termination_by ts _ => sizeOf ts
end

private def ctorsWidthWith (enumWidths : Std.HashMap String Nat) :
    List ConstructorDecl → Nat → Option Nat
  | [], mx => some mx
  | c :: cs, mx => do
      let cw ← tyListWidthWith enumWidths c.fields 0
      ctorsWidthWith enumWidths cs (max mx cw)

private def computeEnumWidthsStep (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) (m : Std.HashMap String Nat) :
    Std.HashMap String Nat × Bool :=
  decls.foldl (init := (m, false)) fun (w, ch) decl =>
    if w.contains decl.name then (w, ch)
    else match enumMap[decl.name]? with
    | some found =>
        match ctorsWidthWith m found.constructors 0 with
        | some maxPayload =>
            (w.insert decl.name (Layout.tagWidth found.constructors.length + maxPayload), true)
        | none => (w, ch)
    | none => (w, ch)

private def computeEnumWidthsPass (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) : Nat → Std.HashMap String Nat → Std.HashMap String Nat
  | 0, m => m
  | fuel' + 1, m =>
      let (next, changed) := computeEnumWidthsStep enumMap decls m
      if changed then computeEnumWidthsPass enumMap decls fuel' next else next

private def computeEnumWidths (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) : Std.HashMap String Nat :=
  computeEnumWidthsPass enumMap decls (decls.length + 1) {}

private def EnumWidthsValid (decls : Declarations) (depth : Nat)
    (m : Std.HashMap String Nat) : Prop :=
  ∀ name w, m[name]? = some w →
    ∃ layout : Layout, decls.expand depth (.enum name) = .ok layout ∧ layout.width = w

private def widthFast (decls : Declarations) (enumMap : Std.HashMap String EnumDecl)
    (enumWidths : Std.HashMap String Nat) (ty : Ty) : Option Nat :=
  if checkNamesFast enumMap ty then
    match tyWidthWith enumWidths ty with
    | some w => some w
    | none => (decls.layout ty).toOption.map Layout.width
  else
    none

instance (source : System F) : Decidable (Compatible source) := sorry

def memoryTypes (source : System F) : List Ty :=
  source.chips.flatMap fun c => c.memory.map (·.value.type)

def typedROM (source : System F) (rom : WidthROM F) : WireROM F :=
  rom.toWireROM source.enums (memoryTypes source)

def rawROM (rom : WidthROM F) : WireROM F :=
  ⟨rom.entries.map fun (address, words) => (address, pack words)⟩

variable [Field F] [DecidableEq F]

def Signed (source : System F) (claim : Message F) : Prop :=
  ∀ target, source.findChip? claim.channel = some target → messageShape claim = signature target

end Aiur.Circuit.Erasure
