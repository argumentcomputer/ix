import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.CheckTCore

/-!
# An untrusted shape producer with arrays (`IxCC.Shape.Src.ProduceT`)

`produceAllT p roots` proposes a certificate for `certOkT` (`IxCC.Shape.Src.CheckT`). **Nothing
here is proved and nothing needs to be**: `certOkT` decides what it proposes.

It is `Produce.produceAllWith` unchanged, without its pruning, followed by three steps:

* `arrayifyCert`: the producer reads `Array α` as a data entry (`Array.mk` with a `List α` field).
  Every entry whose one constructor is the pinned `Array.mk` with one field of a `List` entry (the
  pinned `List.nil`, then `List.cons` with fields `e` and the entry itself) is renamed to the array
  shape `.arr e none`, in every instance, field and `let` shape, and its `List` entry is recorded as
  the array's list (`Cert.arrLists`: field 0 of `Array` read from such an array);
* `mergeEntries`: data entries with the same content are merged. The producer keys an entry by
  its parameters' type-level values, and a closure argument (`GetElem`'s `valid` predicate) has a
  different environment at each use, so `a[i]` would otherwise read the class's projection at one
  entry and the instance `Array.instGetElemNatLtSize` at another;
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
    lets := (c.lets.map (renameArr m)).eraseDups
    arrLists := c.arrLists ++ m0.filterMap fun x =>
      match c.datas[x.1]? with
      | some D =>
        match D.ctors with
        | [(_, [.data dl])] => some (D.ind, renameArr m x.2, dl)
        | _ => none
      | none => none }

/-- A shape with data entries renamed by `m` (an entry not in `m` is kept). -/
def renameData (m : List (Nat × Nat)) : Shape → Shape
  | .data d =>
    match m.lookup d with
    | some d' => .data d'
    | none => .data d
  | .fn a b => .fn (renameData m a) (renameData m b)
  | .inter a b => .inter (renameData m a) (renameData m b)
  | .arr e n => .arr (renameData m e) n
  | σ => σ

/-- Two data entries with the same content. -/
def sameEntry (D D' : DataDecl) : Bool :=
  D.ind == D'.ind && D.ls == D'.ls && D.struct == D'.struct && D.params == D'.params &&
    D.ctors == D'.ctors

/-- One round of merging: every entry is renamed to the first entry with the same content. -/
def mergeRound (c : Cert) : Option Cert :=
  let ds := c.datas.zipIdx
  let m : List (Nat × Nat) := ds.filterMap fun (D, d) =>
    match ds.find? (fun (D', _) => sameEntry D D') with
    | some (_, d') => if d' < d then some (d, d') else none
    | none => none
  if m.isEmpty then none
  else
    some { c with
      insts := (c.insts.map fun e => (e.1, e.2.1, renameData m e.2.2)).eraseDups
      datas := c.datas.map fun D =>
        { D with ctors := D.ctors.map fun k => (k.1, k.2.map (renameData m)) }
      lets := (c.lets.map (renameData m)).eraseDups
      words := c.words.map fun e =>
        (e.1, (m.lookup e.2.1).getD e.2.1, (m.lookup e.2.2.1).getD e.2.2.1,
          (m.lookup e.2.2.2).getD e.2.2.2)
      str := c.str.map fun d => (m.lookup d).getD d
      arrLists := (c.arrLists.map fun a =>
        (a.1, renameData m a.2.1, (m.lookup a.2.2).getD a.2.2)).eraseDups }

/-- **Entries with the same content merged**, round by round (an entry that mentions itself merges
once its duplicates' fields agree). The producer makes one entry per use of a class at a closure
argument (`GetElem` at its `valid` predicate, whose environment differs from use to use), so the
instance of the class and the uses of its projection would otherwise name different entries. -/
def mergeEntries : Nat → Cert → Cert
  | 0, c => c
  | n + 1, c =>
    match mergeRound c with
    | some c' => mergeEntries n c'
    | none => c

/-- Keep the instances `entryOkT` accepts (read through the index, `entryOkTIdx_eq`), until none
is dropped (at most `n` rounds). -/
def pruneT (p : Program) : Nat → Cert → Cert
  | 0, c => c
  | n + 1, c =>
    let idx := instIndex c.insts
    let keep := c.insts.filter fun e =>
      entryOkL (instsAt idx) p c e.1 e.2.1 e.2.2 || entryExtOk p c e.1 e.2.1 e.2.2
    if keep.length == c.insts.length then c else pruneT p n { c with insts := keep }

/-- **The proposed certificate for `certOkT`** for the root constants `roots` of `p`. -/
def produceAllT (p : Program) (roots : List CId) (fuel : Nat := 400) (steps : Nat := 40000)
    (rounds : Nat := 64) : Cert :=
  pruneT p rounds
    (mergeEntries 8 (arrayifyCert p (produceAllWith p roots fuel steps (doPrune := false)).1))

end IxCC.SrcShape.Produce
