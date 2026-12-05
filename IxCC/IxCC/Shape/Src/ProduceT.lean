import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.CheckT

/-!
# An untrusted shape producer with arrays (`IxCC.Shape.Src.ProduceT`)

`produceAllT p roots` proposes a certificate for `certOkT` (`IxCC.Shape.Src.CheckT`). **Nothing
here is proved and nothing needs to be**: `certOkT` decides what it proposes.

It is `Produce.produceAllWith` unchanged, without its pruning, followed by two steps:

* `arrayifyCert`: the producer reads `Array α` as a data entry (`Array.mk` with a `List α` field).
  Every entry whose one constructor is the pinned `Array.mk` with one field of a `List` entry (the
  pinned `List.nil`, then `List.cons` with fields `e` and the entry itself) is renamed to the array
  shape `.arr e none`, in every instance, field and `let` shape;
* `pruneT`: the instances `entryOkT` refuses are dropped, repeatedly, so the decision sees only
  instances that check (a root whose body needs a refused instance is dropped too).

`Produce.lean` is not changed: the old producer and `certOk` see exactly what they saw before.
-/

set_option autoImplicit false

namespace IxCC.SrcShape.Produce

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-- The element shape of entry `d` if it is `Array` over a `List` entry. -/
def arrayEntryElem (p : Program) (datas : List DataDecl) (d : Nat) : Option Shape :=
  match datas[d]? with
  | some D =>
    match D.ctors with
    | [(k, [.data dl])] =>
      if some k == p.known.arrayMk then
        match datas[dl]? with
        | some L =>
          match L.ctors with
          | [(nil, []), (cons, [e, .data dl'])] =>
            if some nil == p.known.listNil && some cons == p.known.listCons && dl' == dl then
              some e
            else none
          | _ => none
        | none => none
      else none
    | _ => none
  | none => none

/-- A shape with the array entries of `m` renamed to array shapes. -/
def renameArr (m : List (Nat × Shape)) : Shape → Shape
  | .data d =>
    match m.lookup d with
    | some e => .arr e none
    | none => .data d
  | .fn a b => .fn (renameArr m a) (renameArr m b)
  | .inter a b => .inter (renameArr m a) (renameArr m b)
  | .arr e n => .arr (renameArr m e) n
  | σ => σ

/-- **The certificate with arrays as array shapes** (see the module note). An array of arrays is
renamed one level deep. -/
def arrayifyCert (p : Program) (c : Cert) : Cert :=
  let m0 := (List.range c.datas.length).filterMap fun d =>
    (arrayEntryElem p c.datas d).map fun e => (d, e)
  let m := m0.map fun x => (x.1, renameArr m0 x.2)
  { c with
    insts := (c.insts.map fun e => (e.1, e.2.1, renameArr m e.2.2)).eraseDups
    datas := c.datas.map fun D =>
      { D with ctors := D.ctors.map fun k => (k.1, k.2.map (renameArr m)) }
    lets := c.lets.map (renameArr m) }

/-- Keep the instances `entryOkT` accepts, until none is dropped (at most `n` rounds). -/
def pruneT (p : Program) : Nat → Cert → Cert
  | 0, c => c
  | n + 1, c =>
    let keep := c.insts.filter fun e => entryOkT p c e.1 e.2.1 e.2.2
    if keep.length == c.insts.length then c else pruneT p n { c with insts := keep }

/-- **The proposed certificate for `certOkT`** for the root constants `roots` of `p`. -/
def produceAllT (p : Program) (roots : List CId) (fuel : Nat := 400) (steps : Nat := 40000)
    (rounds : Nat := 64) : Cert :=
  pruneT p rounds (arrayifyCert p (produceAllWith p roots fuel steps (doPrune := false)).1)

end IxCC.SrcShape.Produce
