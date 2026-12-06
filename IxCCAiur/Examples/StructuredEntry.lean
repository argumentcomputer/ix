import IxCCAiur.StructuredEntryProof
import Aiur.Modules.Link
import Aiur.Library.U32.Goldilocks
import Aiur.Optimized.Program

/-! # A typed FIR root with a byte list and a scalar

The root returns zero on the empty list and the scalar on a cons. Its two
field-only callers construct those arguments inside the Aiur heap.
-/

namespace IxCC.AiurBackend.Examples.StructuredEntry

open IxCC.Fir (Program)
open IxCC.AiurBackend.StructuredEntry
open Aiur

private def sourceSig (first : Src.CId) (binder : Src.Binder := {}) : Src.Term :=
  .pi binder (.const first []) (.pi {} (.const 1 []) (.const 1 []))

#guard matchesSignature 1 [2, 1] (sourceSig 2)
#guard !matchesSignature 1 [2, 1] (sourceSig 3)
#guard !matchesSignature 1 [2, 1] (sourceSig 2 { rel := .prf })
#guard !matchesSignature 2 [2, 1] (sourceSig 2)

private def layout : ByteListLayout := ⟨0, 0, 1, "C0", "C1"⟩

private def root : Fir.Fun := {
  key := .const 3 []
  params := [(0, .tobj), (1, .tobj)]
  vars := 2
  body := .case 0 [
    .mk (.src 1) (.ret (.lit (.nat 0))),
    .mk (.src 2) (.ret (.var 1))] none }

private def listCaller (withHead : Bool) : Fir.Fun := {
  key := .const (if withHead then 5 else 4) []
  params := [(0, .tobj)]
  vars := 3
  body := .bind 1 (.ctor ⟨.src 1, 0, 0, 0, []⟩ [])
    (if withHead then
      .bind 2 (.ctor ⟨.src 2, 1, 2, 0, [.shared, .shared]⟩ [.lit (.nat 42), .var 1])
        (.tcall 0 [.var 2, .var 0])
     else .tcall 0 [.var 1, .var 0]) }

private def program : Program := {
  funs := Src.NatMap.ofDense [root, listCaller false, listCaller true]
  size := 3
  exports := [0]
  ctors := [⟨.src 1, 0, 0⟩, ⟨.src 2, 1, 2⟩]
  known := {} }

private def callerShapes : Fir.Shape.FunShapes := {
  params := [.natLt 256]
  ret := .natLt 256
  vars := Src.NatMap.ofDense [.natLt 256, .data 0, .data 0] }

private def shapes : Fir.Shape.ShapeCert := {
  funs := Src.NatMap.ofDense [
    { params := [.data 0, .natLt 256]
      ret := .natLt 256
      vars := Src.NatMap.ofDense [.data 0, .natLt 256] }, callerShapes, callerShapes]
  datas := [⟨0, [], [(.src 1, []), (.src 2, [.natLt 256, .data 0])], false, []⟩] }

private def input (bs : List UInt8) (n : Nat) : List Input := [.bytes layout bs, .scalar 256 n]

private def checked := checkInputs (functionsOnly program) shapes

#guard checked 0 (input [] 0)
#guard checked 0 (input [0, 255] 255)
#guard !checked 0 (input [] 256)
#guard !checked 1 (input [] 0)
#guard !checked 0 [.scalar 256 0, .bytes layout []]
#guard !checked 0 [.bytes { layout with consCtor := "C0" } [], .scalar 256 0]

private abbrev F := Library.U32.Goldilocks.F

private def nilValue : SourceValue F := .construct (TypedRep.dataQName 0) "C0" []
private def consValue (b addr : Nat) : SourceValue F :=
  .construct (TypedRep.dataQName 0) "C1" [.field (b : F), .ptr (.enum (TypedRep.dataQName 0)) addr]

#guard matchesValues ZMod.val [nilValue] (input [42] 7) [consValue 42 0, .field 7]
#guard !matchesValues ZMod.val [nilValue] (input [41] 7) [consValue 42 0, .field 7]
#guard !matchesValues ZMod.val [nilValue] (input [42] 7) [consValue 42 1, .field 7]
#guard !matchesValues ZMod.val [nilValue] (input [0] 7) [consValue 256 0, .field 7]

private def runFir (bs : List UInt8) (n : Nat) : Option Nat :=
  match Fir.run program 3 0 ((input bs n).map (Input.encode program)) with
  | .ok (.lit (.nat r)) => some r
  | _ => none

#guard runFir [] 7 == some 0
#guard runFir [42] 7 == some 7

private def compiled : Except String (Bool × List Nat × List (String × Nat)) := do
  let (_, lp) ← lowerRoot program shapes 0 { autoInline := false }
  let entries := [Lower.qualified (Lower.funName 1), Lower.qualified (Lower.funName 2)]
  let prepared ← Modules.prepare (TypedLower.linkedProgram Library.U32.Goldilocks.F lp) entries
  let values ← entries.mapM fun e => do
    let (r, _) ← prepared.run e [.field 7]
    match r with
    | .field n => return n.val
    | _ => throw "expected a field scalar"
  let artifact ← prepared.compileOptimized
  let chips := artifact.circuit.artifact.system.chips.map fun chip => (chip.name, chip.numVars)
  pure (TypedWorld.checkTypedWorld prepared.environment.source lp, values, chips)

#guard TypedBackward.coreProgram (functionsOnly program) shapes
#guard (lowerRoot program shapes 1).toOption.isNone
#guard match compiled with
  | .ok (true, [0, 7], chips) =>
    [0, 1, 2].all fun id => chips.any fun (name, width) =>
      name == Lower.qualified (Lower.funName id) && decide (0 < width)
  | _ => false

end IxCC.AiurBackend.Examples.StructuredEntry
