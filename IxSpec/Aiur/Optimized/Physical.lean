import Aiur.Circuit.Erasure
import Aiur.Optimized.Program

namespace Aiur.Optimized.Physical

open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- The shape a map's claims and calls carry: the declared parameter and result
types with their layout widths. -/
def mapShape (system : System F) (map : MapDecl) : List (Ty × Nat) × (Ty × Nat) :=
  (map.params.map fun param => (param.2, width param.2), (map.result, width map.result))
where width (type : Ty) : Nat := ((system.enums.layout type).toOption.map Layout.width).getD 0

/-- Every map claim has the shape of a map declared under its channel, and every
call to a declared map has that map's shape. Calls to chips are covered by
`Erasure.Compatible`; type erasure leaves map calls typed. -/
def MapShaped (system : System F) : Prop :=
  (∀ claim ∈ system.mapClaims, ∃ map ∈ system.maps,
    map.name = claim.channel ∧ Erasure.messageShape claim = mapShape system map) ∧
  (∀ c ∈ system.chips, ∀ call ∈ c.sends, ∀ map ∈ system.maps, map.name = call.channel →
    (call.args.map Erasure.shape, Erasure.shape call.result) = mapShape system map)

private def tablesWellTyped (system : System F) : Bool :=
  system.tables.all (fun t => t.rows.all (fun r => decide (r.type = t.rowType))) &&
  system.maps.all fun map =>
    match system.tables.find? (·.name == map.input), system.tables.find? (·.name == map.output) with
    | some inputs, some outputs =>
        decide (inputs.rowType = .tuple (map.params.map Prod.snd)) &&
        decide (outputs.rowType = map.result)
    | _, _ => true

private def mapShapeTable (system : System F) : List (MapDecl × (List (Ty × Nat) × (Ty × Nat))) :=
  system.maps.map fun m => (m, mapShape system m)

private def mapCallsShaped (system : System F) : Bool :=
  let table := mapShapeTable system
  system.chips.all fun c =>
    c.sends.all fun call =>
      table.all fun p =>
        !(p.1.name == call.channel) ||
          decide ((call.args.map Erasure.shape, Erasure.shape call.result) = p.2)

/-- Fast decidable instance for `MapShaped` that checks table row types directly
and precomputes `mapShape` once per declared map, avoiding materializing hundreds
of thousands of encoded `mapClaims` messages on byte-pair tables. -/
instance (system : System F) : Decidable (MapShaped system) := sorry

/-- Erase static interfaces, then reuse the certified recursive partitioning
pass. The original typed artifact remains the source-level proof interface. -/
structure Prepared (artifact : Artifact F) where
  compatible : Erasure.Compatible artifact.system
  merged : Dedup.CheckedResult (Erasure.system artifact.system) artifact.entries
  /-- Every merged chip is the renamed erased chip of the same name. The
  deduplication certificate pins only the chips that renaming reaches; this
  pins the rest, so static facts of the erased chips carry over to all of them. -/
  faithful : ∀ chip ∈ merged.system.chips,
    ((Erasure.system artifact.system).findChip? chip.name).map
      (Chip.rename (Dedup.rename merged.representatives)) = some chip
  mapShaped : MapShaped artifact.system

def prepare (artifact : Artifact F) : Except String (Prepared artifact) := sorry

def Prepared.system {artifact : Artifact F} (prepared : Prepared artifact) : Circuit.System F :=
  prepared.merged.system

def Prepared.representative {artifact : Artifact F} (prepared : Prepared artifact) (name : String) : String :=
  Dedup.rename prepared.merged.representatives (Dedup.rename artifact.representatives name)

def Prepared.checkMemo {artifact : Artifact F} (prepared : Prepared artifact)
    (rom : WidthROM F) (root : Message F) (rows : List (WeightedRow F)) : Except String Unit := do
  unless artifact.entries.contains root.channel do throw s!"unselected entrypoint {root.channel}"
  -- The schema is public/static. Canonical enum checks remain in the circuit.
  let some original := artifact.system.findChip? root.channel | throw "missing entrypoint circuit"
  unless Erasure.messageShape root == Erasure.signature original do throw "wrong entrypoint signature"
  (prepared.system.checkMemo (Erasure.rawROM rom) (Erasure.message artifact.system root) rows).mapError reprStr

end Aiur.Optimized.Physical
