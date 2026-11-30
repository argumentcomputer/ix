/-! # Polyvariant Container Reference Program (`PolyContainerPure`)

Pure Lean 4 reference program instantiating **three** polymorphic standard containers at
**two distinct types each**:

1. **`Option`**: `Option UInt32` (tag probe) and `Option (Prod Nat Nat)` (quality-metrics output)
2. **`Prod`**: `Prod (Option UInt32) Nat` (tagged sample) and `Prod Nat Nat` (quality metrics)
3. **`List`**: `List Nat` (scalar observations) and `List (Prod Nat Nat)` (metric pairs)

Plus **two polymorphic helper functions** (`optIsSome` and `listLen`) each invoked at both
instantiations of `Option` and `List` respectively.

The certified `IxCC.Fir.PolyShape` specialization and `IxCCAiur.TypedWorld` end-to-end
verification against this reference lives in `IxCCAiur.PolyContainer`. -/

set_option autoImplicit false

namespace PolyContainerPure

/-- Polymorphic helper measuring presence of any `Option α` (`0` for `none`, `1` for `some`). -/
def optIsSome {α : Type} : Option α → Nat
  | none => 0
  | some _ => 1

/-- Polymorphic helper computing length of any `List α`. -/
def listLen {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => 1 + listLen xs

/-- Pure Lean 4 quality-metrics evaluator using two distinct instantiations each of
`Option` (`Option UInt32` & `Option (Prod Nat Nat)`), `Prod` (`Prod (Option UInt32) Nat` &
`Prod Nat Nat`), and `List` (`List Nat` & `List (Prod Nat Nat)`), returning an
`Option (Prod Nat Nat)` quality-metrics pair `(score, penalty)`. -/
def evalPolyQuality (x y : Nat) : Option (Prod Nat Nat) :=
  -- Instantiation 1 of `Option`: `Option UInt32`
  let optWord : Option UInt32 :=
    if x == 0 then none else some (UInt32.ofNat (x + 1))
  -- Instantiation 1 of `Prod`: `Prod (Option UInt32) Nat`
  let tagged : Prod (Option UInt32) Nat := (optWord, y)
  -- Instantiation 1 of `List`: `List Nat`
  let scalars : List Nat := [x, y]
  -- Instantiation 2 of `Prod`: `Prod Nat Nat`
  let basePair : Prod Nat Nat := (x + y, y + 1)
  -- Instantiation 2 of `List`: `List (Prod Nat Nat)`
  let pairs : List (Prod Nat Nat) := [basePair]
  -- Polymorphic calls on both `Option` and `List` instantiations
  let hasWord : Nat := optIsSome optWord
  let lenScalars : Nat := listLen scalars
  let lenPairs : Nat := listLen pairs
  -- Instantiation 2 of `Option`: `Option (Prod Nat Nat)`
  let res : Option (Prod Nat Nat) :=
    match tagged.fst with
    | none => none
    | some w =>
      let score : Nat := w.toNat + lenScalars + lenPairs + hasWord
      let penalty : Nat := tagged.snd + basePair.fst
      some (score, penalty)
  -- Call polymorphic `optIsSome` at the second `Option` instantiation too
  let _hasRes : Nat := optIsSome res
  res

-- Pure Lean self-checks (both `none` and `some (score, penalty)` cases)
#guard evalPolyQuality 0 7 == none
#guard evalPolyQuality 5 7 == some (10, 19)
#guard evalPolyQuality 10 3 == some (15, 16)

end PolyContainerPure
