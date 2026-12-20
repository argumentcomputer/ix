module

public import IxCK.Kernel.Frontend.Prepare
public import IxCK.Kernel.Inductives.Gate.Pins
public import Std.Data.HashMap.Lemmas

/-! # Preparing declarations with their stored inductive records

A stream may supply its own copy of a prelude block. Its declaration must travel with
its own records even when decoding those records failed. Only a declaration synthesized
from the prelude may use the prelude's records. -/

@[expose] public section

namespace Ix.Kernel.Frontend

abbrev StoredIndex (md : Mode) := Std.HashMap (Key md) (BlockRecords md)
abbrev WithStored (md : Mode) := Declaration md × Option (BlockRecords md)

/-- A repeated first member would make a lookup by name ambiguous. -/
def indexStored (acc : StoredIndex md) :
    List (Key md × BlockRecords md) → Except (Key md) (StoredIndex md)
  | [] => .ok acc
  | (key, records) :: rest =>
    if acc.contains key then .error key else indexStored (acc.insert key records) rest

def attachStored (idx : StoredIndex md) (d : Declaration md) : WithStored md :=
  (d, match d with
    | .indDecl (.indInfo cv _ :: _) _ => idx[cv.name]?
    | _ => none)

/-- Select the source of the records at the same step that selects the declaration. -/
def frontStored (pinned input : StoredIndex md) (acc : Array (WithStored md)) :
    List (Declaration md) → Array (Declaration md) → Array (WithStored md) × Array (Declaration md)
  | [], ds => (acc, ds)
  | p :: ps, ds =>
    let (m, ds') := pick (preludeKey p) ds
    let entry := match m with
      | some d => attachStored input d
      | none => attachStored pinned p
    frontStored pinned input (acc.push entry) ps ds'

def prepareIndexed (pre : PreludeIx md) (pinned : StoredIndex md)
    (ds : Array (Declaration md)) (input : StoredIndex md) : Array (WithStored md) :=
  let (front, rest) := frontStored pinned input #[] pre.decls.toList ds
  front ++ (hoistNatOpGround rest).1.map (attachStored input)

def preparePreludeWithStored (pre : PreludeIx md) (pinned : List (Key md × BlockRecords md))
    (ds : Array (Declaration md)) (input : List (Key md × BlockRecords md)) :
    Except (Key md) (Array (WithStored md)) := do
  let p ← indexStored {} pinned
  let i ← indexStored {} input
  pure (prepareIndexed pre p ds i)

end Ix.Kernel.Frontend
