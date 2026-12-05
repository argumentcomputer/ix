import Ix.Cert.MultiStarkSource.Lookup

/-! # The aggregator's functions by Aiur module

`roots ms` lists the functions of the prepared aggregator that belong to the Aiur modules
`ms` (the part of a function's name before `::`), in the program's order, and
`rootsPart ms i n` the `i`-th of `n` consecutive slices of them: the roots each mirror
module derives (`#multistark_mirrors`). A mirror module takes the functions the modules it
imports derived as defined, so a root is a function every function of whose closure gets a

set_option autoImplicit false
mirror (`derivable`); the others get none from the deriver in any case.

A function that reaches `Blake3::take_block` or `Blake3::bytes_to_block` is left out too.
Those two cut a 64-byte block out of a byte stream one byte at a time, so their mirrors and
lemmas are larger than all the others' together. -/

namespace MultiStarkSource
open Lean Elab Term

/-- The Aiur module a function name belongs to. -/
def moduleOf (name : String) : String := (name.splitOn "::").headD ""

/-- The functions whose closures are left out of the derivation. -/
def heavy : List String := ["Blake3::take_block", "Blake3::bytes_to_block"]

/-- A function's closure: the functions and maps it reaches, itself included. -/
def closureOf (name : String) : List String :=
  letI := Derive.aggregateTarget
  (Aiur.Generic.Derive.closure Aggregate.program [name]).1

/-- The functions whose closures avoid `heavy`. -/
def lightFunctions : List String :=
  (Aggregate.program.functions.map (·.name)).filter fun n => !((closureOf n).any heavy.contains)

/-- The functions of `lightFunctions` the deriver gives a mirror when it derives all of them
in one pass, as its report states them. -/
def mirrored : List String :=
  letI := Derive.aggregateTarget
  let (_, report) := Aiur.Generic.Derive.mirrors Aggregate.source [] lightFunctions
  report.filterMap fun line =>
    match line.splitOn ": " with
    | [name, status] => if status.startsWith "mirror" then some name else none
    | _ => none

/-- `multistark_derivable%` is the list of the functions of `lightFunctions` every function
of whose closure is `mirrored`, computed once where it is elaborated. -/
elab "multistark_derivable%" : term => do
  let ok := mirrored
  let names := lightFunctions.filter fun n => (closureOf n).all ok.contains
  return toExpr names

/-- The functions whose mirrors the mirror modules derive. -/
def derivable : List String := multistark_derivable%

/-- The derivable functions of the Aiur modules `ms`. -/
def roots (ms : List String) : List String :=
  derivable.filter fun n => ms.contains (moduleOf n)

/-- The `i`-th (from 1) of `n` consecutive slices of `roots ms`. -/
def rootsPart (ms : List String) (i n : Nat) : List String :=
  let rs := roots ms
  (rs.zipIdx.filter fun p => p.2 * n / rs.length + 1 == i).map (·.1)

end MultiStarkSource
