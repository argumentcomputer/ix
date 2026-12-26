import IxCC.Ground.ExtRead
import IxCC.Shape.Src.CheckCore

/-!
# The result shape of a data root, against its grounded result type (`IxCC.Ground.ExtShape`)

The shape certificate types SrcEval's result of a root at the result shape of the root's
instance (`ValOk`). `resShapeB` decides that every value of that shape has a source-side kernel
reading at the grounded result type (`foValExtRPB`): `IxCCCorrect.ExtShape.foValExtRPB_exists`.

The check runs over a set `S` of `(shape, result type)` pairs, each of which passes a local
check (`resLocalB`) whose children are again in `S`. A list's tail field points back at the
list's own data entry, so `S` is a closed set rather than a walk. `resShapeSetOf` proposes `S`
(the pairs reachable from the root pair, pruned to those whose local check passes); nothing
about the proposal is trusted.

Result types that pass: `Nat`, enumerations, words, `ByteArray`, pairs and lists of them. A word
is read at its word shape (F6w reads it, whatever its proof field); a `ByteArray` is its
`ByteArray.mk` data entry over either an array shape or an `Array.mk` data entry over a list of
`UInt8`. An `Option` has no local check.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (CId Program)
open IxCC.Shape (Shape arrows)
open IxCC.Grounding (enumCtors)

/-- One pair of `S`: what a value of shape `σ` must look like for `foValExtRPB` at `res`, with
the shapes of its fields again paired in `S`. -/
def resLocalB (src : Program) (sc : SrcShape.Cert) (sch : ExtSchemaP)
    (S : List (Shape × FoTyExtP)) : Shape × FoTyExtP → Bool
  | (.inter a b, r) => decide ((a, r) ∈ S) || decide ((b, r) ∈ S)
  | (.nat, .nat) => true
  | (.natLt _, .nat) => true
  | (.enum I, .enum D) =>
    match SrcShape.lookupEnum sc.enums I, enumCtors src D with
    | some cs, some cs' => cs.all fun c => decide (c ∈ cs')
    | _, _ => false
  | (.data d, .enum D) =>
    match sc.datas[d]?, enumCtors src D with
    | some E, some cs' =>
      E.params.isEmpty && E.ctors.all fun e => e.2.isEmpty && decide (e.1 ∈ cs')
    | _, _ => false
  | (.data d, .pair a b) =>
    match sc.datas[d]? with
    | some E =>
      E.ls == [0, 0] && E.params.length == 2 && E.ctors.all fun e =>
        e.1 == sch.pair.mkCtor &&
        match e.2 with
        | [x, y] => decide ((x, a) ∈ S) && decide ((y, b) ∈ S)
        | _ => false
    | none => false
  | (.data d, .list t) =>
    match sc.datas[d]? with
    | some E =>
      E.ls == [0] && E.params.length == 1 && E.ctors.all fun e =>
        (e.1 == sch.list.nilCtor && e.2.isEmpty) ||
        (e.1 == sch.list.consCtor &&
          match e.2 with
          | [x, y] => decide ((x, t) ∈ S) && decide ((y, .list t) ∈ S)
          | _ => false)
    | none => false
  | (.word w', .word w) => w' == w
  | (.data d, .byteArray) =>
    match sc.datas[d]? with
    | some E =>
      E.ls.isEmpty && E.params.isEmpty && E.ctors.all fun e =>
        e.1 == sch.byteArray.mkCtor &&
        match e.2 with
        | [.arr x _] =>
          decide ((x, .word .w8) ∈ S) &&
            src.known.arrayMk == some sch.byteArray.arrayMkCtor &&
            src.known.listNil == some sch.list.nilCtor &&
            src.known.listCons == some sch.list.consCtor
        | [.data d'] =>
          match sc.datas[d']? with
          | some E' =>
            E'.ls == [0] && E'.params.length == 1 && E'.ctors.all fun e' =>
              e'.1 == sch.byteArray.arrayMkCtor &&
              match e'.2 with
              | [y] => decide ((y, .list (.word .w8)) ∈ S)
              | _ => false
          | none => false
        | _ => false
    | none => false
  | (.arr x _, .array t) =>
    decide ((x, t) ∈ S) &&
      src.known.arrayMk == some sch.byteArray.arrayMkCtor &&
      src.known.listNil == some sch.list.nilCtor &&
      src.known.listCons == some sch.list.consCtor
  | (.data d, .array t) =>
    match sc.datas[d]? with
    | some E =>
      E.ls == [0] && E.params.length == 1 && E.ctors.all fun e =>
        e.1 == sch.byteArray.arrayMkCtor &&
        match e.2 with
        | [y] => decide ((y, .list t) ∈ S)
        | _ => false
    | none => false
  | _ => false

/-- The pairs one local check of `(σ, res)` may ask about. -/
def resKids (sc : SrcShape.Cert) : Shape × FoTyExtP → List (Shape × FoTyExtP)
  | (.inter a b, r) => [(a, r), (b, r)]
  | (.data d, .pair a b) =>
    match sc.datas[d]? with
    | some E => E.ctors.flatMap fun e =>
      match e.2 with
      | [x, y] => [(x, a), (y, b)]
      | _ => []
    | none => []
  | (.data d, .list t) =>
    match sc.datas[d]? with
    | some E => E.ctors.flatMap fun e =>
      match e.2 with
      | [x, y] => [(x, t), (y, .list t)]
      | _ => []
    | none => []
  | (.data d, .byteArray) =>
    match sc.datas[d]? with
    | some E => E.ctors.flatMap fun e =>
      match e.2 with
      | [.arr x _] => [(x, .word .w8)]
      | [.data d'] =>
        match sc.datas[d']? with
        | some E' => E'.ctors.flatMap fun e' =>
          match e'.2 with
          | [y] => [(y, .list (.word .w8))]
          | _ => []
        | none => []
      | _ => []
    | none => []
  | (.arr x _, .array t) => [(x, t)]
  | (.data d, .array t) =>
    match sc.datas[d]? with
    | some E => E.ctors.flatMap fun e =>
      match e.2 with
      | [y] => [(y, .list t)]
      | _ => []
    | none => []
  | _ => []

/-- `fuel` rounds of adding every pair's children. -/
def resClose (sc : SrcShape.Cert) : Nat → List (Shape × FoTyExtP) → List (Shape × FoTyExtP)
  | 0, S => S
  | fuel + 1, S =>
    let S' := (S ++ S.flatMap (resKids sc)).eraseDups
    if S'.length == S.length then S else resClose sc fuel S'

/-- `fuel` rounds of dropping the pairs whose local check fails. -/
def resPrune (src : Program) (sc : SrcShape.Cert) (sch : ExtSchemaP) :
    Nat → List (Shape × FoTyExtP) → List (Shape × FoTyExtP)
  | 0, S => S
  | fuel + 1, S =>
    let S' := S.filter (resLocalB src sc sch S)
    if S'.length == S.length then S else resPrune src sc sch fuel S'

/-- The proposed set for `(σ, res)`. -/
def resShapeSetOf (src : Program) (sc : SrcShape.Cert) (sch : ExtSchemaP) (res : FoTyExtP)
    (σ : Shape) : List (Shape × FoTyExtP) :=
  let S := resClose sc (16 * (sc.datas.length + 1)) [(σ, res)]
  resPrune src sc sch (S.length + 1) S

/-- **Every value of shape `σ` reads at `res`**, decided: `(σ, res)` is in the proposed set and
every pair of the set passes its local check. -/
def resShapeB (src : Program) (sc : SrcShape.Cert) (sch : ExtSchemaP) (res : FoTyExtP)
    (σ : Shape) : Bool :=
  let S := resShapeSetOf src sc sch res σ
  decide ((σ, res) ∈ S) && S.all (resLocalB src sc sch S)

/-- **Root 0's result reads at `res`**, decided on the shape certificate `sc`: an instance of
root 0 at no levels and `n` `Nat` parameters whose result shape passes `resShapeB` at root 0's
schema. -/
def dataResShapeB (src : Program) (sc : SrcShape.Cert) (res : FoTyExtP) (n : Nat) : Bool :=
  match src.roots.head? with
  | some (_, root) =>
    match extSchemaOf? src (resTermOf src root) with
    | some sch =>
      sc.insts.any fun e =>
        decide (e.1 = root) && decide (e.2.1 = ([] : Src.Levels)) &&
        decide (e.2.2 = arrows (List.replicate n .nat) (SrcShape.resAfter n e.2.2)) &&
        resShapeB src sc sch res (SrcShape.resAfter n e.2.2)
    | none => false
  | none => false

end IxCC.Correct
