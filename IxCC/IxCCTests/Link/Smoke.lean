import IxCC.Link.Fir
import IxCC.Link.UnitId

/-! # `linkFir` on a small program and unit (`IxCCTests.Link.Smoke`)

Non-vacuity of `FirLinked`'s hypotheses on a concrete case: a program `P` and a unit `U` that both
pin `Bool` under different source constants (the program's at 7 and 8, the unit's at 0 and 1).
`linkFir` accepts them; the unit's function, run at `P.size` in the linked program, returns the
program's `Bool.true`; the program's own function is unchanged; and a unit that pins `Bool` linked
into a program that does not is refused. Evaluated at elaboration (`#guard`). -/

namespace IxCCTests.Link.Smoke

open IxCC IxCC.Fir IxCC.Link

/-- The unit: function 0 is `fun a => a == 5`. -/
def unitProg : Program :=
  { funs := Src.NatMap.ofList [(0,
      { key := .const 0 [], params := [(0, .tobj)]
        body := .bind 1 (.prim .natBeq [.var 0, .lit (.nat 5)]) (.ret (.var 1)), vars := 2 })]
    size := 1
    exports := [0]
    ctors := [{ key := .src 0, tag := 0, arity := 0 }, { key := .src 1, tag := 1, arity := 0 },
      { key := .src 2, tag := 0, arity := 1 }]
    known := { boolFalse := some (.src 0), boolTrue := some (.src 1) } }

/-- The program: function 0 is `fun a => a + 1`. -/
def progP : Program :=
  { funs := Src.NatMap.ofList [(0,
      { key := .const 3 [], params := [(0, .tobj)]
        body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)), vars := 2 })]
    size := 1
    exports := [0]
    ctors := [{ key := .src 7, tag := 0, arity := 0 }, { key := .src 8, tag := 1, arity := 0 }]
    known := { boolFalse := some (.src 7), boolTrue := some (.src 8) } }

/-- A program that pins no `Bool`. -/
def progNoBool : Program := { progP with ctors := [], known := {} }

def linkedOk : Bool :=
  match linkFir progP unitProg with
  | .ok r =>
    r.prog.size == 2 && r.prog.exports == [0] &&
    (match run r.prog 10 1 [.lit (.nat 5)] with
     | .ok (.ctor c []) => c.key == .src 8 && c.tag == 1
     | _ => false) &&
    (match run r.prog 10 0 [.lit (.nat 41)] with
     | .ok (.lit (.nat 42)) => true
     | _ => false) &&
    -- the unit's own constructor (constant 2) moved above every constant of the program
    (r.prog.ctors.any fun row => row.key == r.key (.src 2) && row.key != .src 2)
  | .error _ => false

#guard linkedOk

#guard match linkFir progNoBool unitProg with
  | .ok _ => false
  | .error _ => true

/-- The digest of an image is BLAKE3 of its canonical bytes, and an identity binds exactly that. -/
def imageU : UnitImage := { prog := unitProg, entries := [(.natBeq, 0)] }

def idU : UnitId :=
  { env := imageU.digest, entries := [], compiler := imageU.digest, image := imageU.digest }

def idOther : UnitId :=
  { idU with image := UnitImage.digest { prog := unitProg, entries := [] } }

#guard idU.check imageU.bytes

#guard !(idOther.check imageU.bytes)

end IxCCTests.Link.Smoke
