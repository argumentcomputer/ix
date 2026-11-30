import IxCCTests.Src.Steps
import IxCCTests.Fixtures.SrcArrays
import IxCC.Lam.Erase

/-! F6a, the array rule of SrcEval (lane `src-prims`), on Lean 4.34.1's own `Array` and
`ByteArray` code (`fixtures/ixon-v4/src-arrays`, `IxCCTests/Fixtures/SrcArrays.lean`, compiled
with `ix compile --equations --array-equations`).

* **The table**: with arrays enabled (`Table.Config.arrays`), the front end makes every bound
  constant the roots reach an `arr` entry (the sidecar's `theorems` list names each stored
  equation, kind `arr`, and `checkArr` accepts it), and SrcEval's δ dispatches each to the special
  head `Head.arr c b` (`specialHead?`); with arrays off, none. The certified front end accepts the
  program either way: the kernel's acceptance, the table's revalidation, the relevance check.
* **Runs**: every root on every input returns the same literal with arrays on and off, and that
  literal is the root's own value computed natively by Lean (the definitions compiled into this
  test). With arrays on SrcEval makes fewer charged steps than with the reference bodies.
* **F6a directly**: on a tower, `get` and `set` out of range trap (decision D2); a marker among
  the forced values is stuck; the tower F6a builds reads back as the list it was built from.
* **F1 at `Array.mk`**: stuck unless its field is a `List` value; `Array.toList` (a projection)
  and case selection at `Array` are stuck off an `Array.mk` value.
* **Wrong theorems are refused**: `checkArr` refuses another constant's theorem, the right theorem
  at another constant, and any proposal with arrays off.
* **Erasure** declines an `arr` head (`erase-arr`) until lane `erase-prims` lands, and accepts the
  program without array entries. -/

namespace IxCCTests.Src.ArrayRules

open IxCC IxCC.Src IxCCTests.Src
open IxCC.Sem (Result)

def dir : System.FilePath := fixtures / "src-arrays"

/-- The roots, each with its native definition. -/
def roots : List (String × (Nat → Nat)) :=
  [("SrcArrays.arrayRoot", SrcArrays.arrayRoot), ("SrcArrays.arrayMisc", SrcArrays.arrayMisc),
   ("SrcArrays.bytesRoot", SrcArrays.bytesRoot), ("SrcArrays.wordsRoot", SrcArrays.wordsRoot),
   ("SrcArrays.bytesGetSet", SrcArrays.bytesGetSet)]

def inputs : List Nat := [0, 1, 2, 3, 5, 9, 17, 40]

/-- The program's `arr` entries. -/
def arrEntries (p : Program) : List (CId × ArrConst × CId) :=
  (List.range p.size).filterMap fun c =>
    match p.table.resolveOf c with
    | some (.arr b thm) => some (c, b, thm)
    | _ => none

/-- The bound constants the roots reach (every one, each family). -/
def expected : List ArrConst := ArrConst.all

def load (arrays : Bool) : IO Loaded :=
  loadPack (dir / "arrays.ixe") (dir / "arrays.equations.json") { table := { arrays } }

/-- F6a on hand-built towers of the program's constructors. -/
def direct (a : Assert) (p : Program) : IO Unit := do
  let some M := p.arrModel? .array [0] (Slot.irrNone [0])
    | expect a false "the Array family's model: List.nil, List.cons and Array.mk are present"
  let xs : List Value := [.lit 10, .lit 11, .lit 12]
  let t := M.arr xs
  expect a ((M.asArr t).map List.length == some 3) "a tower F6a builds reads back as its list"
  let args := [Slot.irrNone [0], .val t, .val (.lit 1), Slot.irrNone [0]]
  let get := fun (i : Nat) => p.arrValue .arrayGetInternal [0] args [t, .lit i]
  expect a (match get 1 with | .ok (.lit 11) => true | _ => false) "F6a get in range"
  expect a (match get 3 with | .trap => true | _ => false) "F6a get out of range traps"
  let set := fun (i : Nat) => p.arrValue .arraySet [0] args [t, .lit i, .lit 99]
  expect a (match set 2 with
    | .ok v => (M.asArr v).map (fun ys => ys.map Value.shape) == some ["lit 10", "lit 11", "lit 99"]
    | _ => false) "F6a set in range rebuilds the tower"
  expect a (match set 3 with | .trap => true | _ => false) "F6a set out of range traps"
  expect a (match p.arrValue .arrayPush [0] args [t, .irr none [] []] with
    | .stuck => true | _ => false) "F6a refuses a marker among the forced values"
  expect a (match p.arrValue .arraySize [0] args [t] with
    | .ok (.lit 3) => true | _ => false) "F6a size"
  expect a (match p.arrValue .arraySize [0] args [.lit 3] with
    | .stuck => true | _ => false) "F6a size of a non-array is stuck"
  match p.arrModel? .byteArray [] (Slot.irrNone []) with
  | some B =>
    let bt := B.arr [.lit 1, .lit 2]
    expect a (match p.arrValue .byteArrayAppend [] [.val bt, .val bt] [bt, bt] with
      | .ok v => ((B.asArr v).map List.length) == some 4 | _ => false) "F6a ByteArray append"
    expect a (match p.arrValue .arraySize [0] args [bt] with
      | .stuck => true | _ => false) "an Array primitive does not read a ByteArray tower"
  | none => expect a false "the ByteArray family's model"

/-- F1 at the pinned `Array.mk`: stuck unless its field is a `List` value; a projection and case
selection at `Array` are stuck off an `Array.mk` value (what erasure's eager conversion uses). -/
def arrayMk (a : Assert) (p : Program) : IO Unit := do
  let (some amk, some nl, some cs) := (p.known.arrayMk, p.known.listNil, p.known.listCons)
    | expect a false "Array.mk, List.nil and List.cons are pinned in the program"
  let α := Slot.irrNone [0]
  let mk := fun (f : Value) => fire p 10 (.ctor amk) [0] [α, .val f]
  let l := mkListOf nl cs [0] α [.lit 1, .irr none [] [0]]
  expect a (match mk l with | .ok (.con c _ _ [_]) => c == amk | _ => false)
    "F1: Array.mk on a List value (a marker element included)"
  expect a (match mk (.lit 3) with | .stuck => true | _ => false)
    "F1: Array.mk on a literal is stuck"
  expect a (match mk (.con cs [0] [α] [.lit 1, .lit 2]) with | .stuck => true | _ => false)
    "F1: Array.mk on a cons whose tail is not a List value is stuck"
  expect a (match mk (.con amk [0] [α] [mkListOf nl cs [0] α []]) with
    | .stuck => true | _ => false) "F1: Array.mk on an array is stuck"
  match p.decl? amk with
  | some (.ctor _ _ arrTy _ np _ _) =>
    expect a (match p.projectField arrTy 0 (.lit 3) with | .stuck => true | _ => false)
      "Array.toList (a projection) of a non-array is stuck"
    expect a (match mk l with
      | .ok v => (match p.projectField arrTy 0 v with | .ok w => isListOf nl cs w | _ => false)
      | _ => false) "Array.toList of an Array.mk value is its List"
    expect a (p.selectRule arrTy np (.lit 3)).isNone "Array.casesOn of a non-array is stuck"
  | _ => expect a false "Array.mk is a constructor"

def run (a : Assert) : IO (List String) := do
  let mut lines : List String := []
  let off ← load false
  let on ← load true
  -- the table
  expect a (arrEntries off.program).isEmpty "arrays off: no arr entry"
  let entries := arrEntries on.program
  for b in expected do
    expect a (entries.any (·.2.1 == b)) s!"arrays on: {b.leanName} is an arr entry"
  for (c, b, _) in entries do
    expect a (Relevance.Check.Canonical.specialHead? on.program c == some (Head.arr c b))
      s!"{b.leanName}: SrcEval's δ makes the special head arr"
    expect a (some (Pinned.addrNat (on.program.addr c)) == on.program.known.pins.arr.const? b)
      s!"{b.leanName}: at its pinned address"
  expect a (on.tableDiags.all fun d => !(d.message.startsWith "arr:"))
    s!"no arr proposal refused: {on.tableDiags.toList.map toString}"
  expectEq a on.tableStats.arrAccepted.size expected.length "every bound constant accepted"
  -- runs
  let mut stepsOn := 0
  let mut stepsOff := 0
  for (root, native) in roots do
    let rOn ← rootNamed on root
    let rOff ← rootNamed off root
    for n in inputs do
      let want := native n
      expectEq a (natOf (← runRoot on.program 1000000 rOn [n])) (some want) s!"{root} {n}, arrays on"
      expectEq a (natOf (← runRoot off.program 1000000 rOff [n])) (some want) s!"{root} {n}, arrays off"
    let (_, tOn) := Steps.run on.program 1000000 rOn [.lit 17]
    let (_, tOff) := Steps.run off.program 1000000 rOff [.lit 17]
    stepsOn := stepsOn + tOn.charged
    stepsOff := stepsOff + tOff.charged
    lines := lines ++ [s!"{root} 17: {tOn.charged} charged steps with arrays, {tOff.charged} without"]
  expect a (stepsOn < stepsOff) s!"fewer steps with arrays ({stepsOn} < {stepsOff})"
  -- F6a directly
  direct a on.program
  arrayMk a on.program
  -- wrong theorems
  let cfgOn : Table.Config := { arrays := true }
  let byB := fun (b : ArrConst) => entries.find? (·.2.1 == b)
  match byB .arrayPush, byB .arrayPop with
  | some (push, _, pushThm), some (pop, _, popThm) =>
    expect a (Table.checkArr cfgOn on.program push .arrayPush pushThm matches .ok ())
      "checkArr accepts push's own theorem"
    expect a (Table.checkArr cfgOn on.program push .arrayPush popThm matches .error _)
      "checkArr refuses pop's theorem for push"
    expect a (Table.checkArr cfgOn on.program pop .arrayPush pushThm matches .error _)
      "checkArr refuses push's theorem at pop's address"
    expect a (Table.checkArr {} on.program push .arrayPush pushThm matches .error _)
      "checkArr refuses with arrays off"
  | _, _ => expect a false "push and pop entries"
  -- erasure: declines an arr head until erase-prims, accepts the program without
  match IxCC.Lam.erase on.program on.checked with
  | .ok _ => expect a false "erasure declines an arr head (lane erase-prims)"
  | .error e => expect a (e.code == "erase-arr") s!"erasure declines with erase-arr, not {e.code}"
  expect a (IxCC.Lam.erase off.program off.checked).toOption.isSome
    "erasure accepts the program without array entries"
  return lines

end IxCCTests.Src.ArrayRules
