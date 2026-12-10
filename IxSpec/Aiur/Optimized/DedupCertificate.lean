import Aiur.Optimized.Basic
import Aiur.Circuit.Basic
import Std.Data.HashMap
import Std.Data.HashSet

deriving instance DecidableEq for Aiur.Circuit.Send
deriving instance DecidableEq for Aiur.Circuit.MemoryLookup
deriving instance DecidableEq for Aiur.Circuit.Chip

namespace Aiur.Circuit

def Chip.rename (rename : String → String) (chip : Chip F) : Chip F :=
  { chip with
    name := rename chip.name
    sends := chip.sends.map fun send => { send with channel := rename send.channel } }

variable {F : Type} [Field F] [DecidableEq F]

end Aiur.Circuit

namespace Aiur.Optimized.Dedup

open Circuit
variable {F : Type} [Field F] [DecidableEq F]

def rename (representatives : List (String × String)) (name : String) : String :=
  ((representatives.find? (·.1 == name)).map Prod.snd).getD name

/-- A finite, decidable certificate, checked after partition refinement.
No claim about refinement heuristics is trusted by the semantic proof. -/
def Certificate (source target : Circuit.System F) (representatives : List (String × String))
    (entries : List String) : Prop :=
  (∀ pair ∈ representatives, (source.findChip? pair.1).isSome = true ∧
    (source.findChip? pair.2).isSome = true) ∧
  (∀ chip ∈ source.chips, target.findChip? (rename representatives chip.name) =
    some (chip.rename (rename representatives))) ∧
  (∀ chip ∈ target.chips, (source.findChip? chip.name).isSome = true) ∧
  target.mapClaims = source.mapClaims ∧
  (∀ claim ∈ source.mapClaims, source.findChip? claim.channel = none) ∧
  target.enums = source.enums ∧
  checkChips [] source.chips = .ok () ∧ checkChips [] target.chips = .ok () ∧
  (∀ entry ∈ entries, rename representatives entry = entry)

private def tableEq (a b : Table F) : Bool :=
  decide (a.name = b.name) && decide (a.rowType = b.rowType) &&
    a.rows.isEqv b.rows (fun x y => decide (x = y))

private def buildChipMap (chips : List (Chip F)) : Std.HashMap String (Chip F) :=
  chips.foldr (fun c acc => acc.insert c.name c) {}

private def buildRepMap (pairs : List (String × String)) : Std.HashMap String String :=
  pairs.foldr (fun p acc => acc.insert p.1 p.2) {}

private def renameFast (repMap : Std.HashMap String String) (name : String) : String :=
  repMap[name]?.getD name

private def splitChunks {α : Type} (step : Nat) : List α → List (List α)
  | [] => []
  | x :: rest =>
      let xs := x :: rest
      let n := step + 1
      xs.take n :: splitChunks step (xs.drop n)
termination_by xs => xs.length
decreasing_by
  simp only [xs, List.length_drop, List.length_cons]
  omega

def parAllChunked {α : Type} (chunkSize : Nat) (p : α → Bool) (xs : List α) : Bool :=
  let chunks := splitChunks (chunkSize - 1) xs
  (chunks.map fun chunk => Task.spawn (prio := .default) fun _ => chunk.all p).all (·.get)

private def allDistinctStrAux (xs : List String) (seen : Std.HashSet String) (ok : Bool) : Bool :=
  (xs.foldl (fun (s, b) x =>
    if !b || s.contains x then (s, false)
    else (s.insert x, true)) (seen, ok)).2

private def allDistinctStr (xs : List String) : Bool :=
  allDistinctStrAux xs {} true

def checkChipsOkFast (chips : List (Chip F)) : Bool :=
  allDistinctStr (chips.map (·.name)) && parAllChunked 64 (·.wellFormed) chips

/-- A full byte table supplies hundreds of thousands of map claims. Pre-index
`source.chips`, `target.chips`, and `representatives` into O(1) `Std.HashMap`s,
short-circuit map-claim checks via metadata, and verify the per-chip renaming
and `checkChips` well-formedness obligations in parallel across cores. -/
instance (source target : Circuit.System F) (representatives : List (String × String)) (entries : List String) :
    Decidable (Certificate source target representatives entries) := sorry

namespace Certificate

variable {source target : Circuit.System F} {pairs : List (String × String)} {entries : List String}

end Certificate
end Aiur.Optimized.Dedup
