import IxCC.Ground.PipelineT

/-! # The trap-free gate refuses each trap origin by name

`trapFreeGate` is the part of `groundShapeCheckSrcAT` (run by the grounded level on the array
route) that decides the root's closure cannot trap. Each hostile program plants one trap origin
and is refused by the name of the part that catches it:

* **partial let**: a relevant dead `let` whose value is a call (`getElem! a 99`, which may call
  `Array.getInternal` out of range) against its stored ζ-reduct `0` → `trapFree.lets`;
* **unproved index**: an `Array.getInternal` entry with no in-range theorem → `trapFree.arrayLt`;
* **empty case split**: a `casesOn` entry of an empty kind whose stored shape is not the empty
  eliminator's (here: not stored at all) → `trapFree.emptyCases`.

Controls: the same closures without the planted origin are accepted. -/

namespace IxCCTests.Fences.TrapFree

open IxCC.Src (Term Program Table ConstEntry)
open IxCC.Grounding
open IxCC.Correct

def κ : IxCC.Src.CId → KKey := fun _ => default

def ak : ArrayKeys := arrayAuxDummy.ak
def lo : ListOpsKeys := arrayAuxDummy.lo

def refusal (r : Except String Unit) : String :=
  match r with
  | .ok () => "accepted"
  | .error e => (e.splitOn ":").headD e

/-- `getElem! a 99`, with `getElem!` some constant and `a` the enclosing binder. -/
def oobRead : Term :=
  .app (.app (.const 3 []) (.var 0) .strict .rel) (.natLit 99) .strict .rel

def letProgram (v : Term) : Program :=
  { consts := IxCC.Src.NatMap.insert .leaf 0
      { ref := default, addr := default,
        decl := .defn .defn .safe 0 (.natLit 0) (.letE false default .rel (.natLit 0) v (.natLit 0)) }
    size := 1 }

def letEnv : KEnv :=
  ⟨[.defnInfo { name := κ 0, levelParams := [], type := .lit (.natVal 0) } (.lit (.natVal 0))
      .opaque]⟩

def arrayProgram : Program :=
  { table := { resolve := IxCC.Src.NatMap.insert .leaf 0 (.array .getInternal 1) } }

def caseProgram : Program :=
  { table := { resolve := IxCC.Src.NatMap.insert .leaf 0 (.case 1),
               recKind := IxCC.Src.NatMap.insert .leaf 1 .empty } }

/-! ## Hostile -/

#guard refusal (trapFreeGate (letProgram oobRead) letEnv κ ak lo (fun _ => none) [0]) ==
  "trapFree.lets"
#guard refusal (trapFreeGate arrayProgram default κ ak lo (fun _ => none) [0]) ==
  "trapFree.arrayLt"
#guard refusal (trapFreeGate caseProgram default κ ak lo (fun _ => none) [0]) ==
  "trapFree.emptyCases"

-- The refused constants are named.
#guard (match trapFreeGate arrayProgram default κ ak lo (fun _ => none) [0] with
  | .error e => (e.splitOn "[0]").length == 2
  | .ok () => false)

/-! ## Controls -/

#guard refusal (trapFreeGate (letProgram (.natLit 7)) letEnv κ ak lo (fun _ => none) [0]) ==
  "accepted"
#guard refusal (trapFreeGate arrayProgram default κ ak lo (fun _ => none) []) == "accepted"
#guard refusal (trapFreeGate caseProgram default κ ak lo (fun _ => none) []) == "accepted"

end IxCCTests.Fences.TrapFree
