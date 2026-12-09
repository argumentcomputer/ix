import IxCC.Lam.Syntax

/-! # Ownership signatures of primitives

What a primitive does with its arguments and its result, as the ownership checker sees it
(`Own.Plain.primStep`, `Owned.lean`). Each argument is an immediate once the primitive has
returned (`imm`), read (`read`) or consumed (`consume`); the result is an immediate (`imm`), a
value the caller owns (`fresh`) or a field of an argument not yet incremented (`borrowed`); and
`release` says whether the primitive may free a cell.

A signature replaces the rule "every argument and the result of a primitive is an immediate",
which is true of the primitives of today (`Lam.Prim`: `Nat` and fixed-width word operations, read
as `Nat` literals) and of no primitive over a heap value. Today's rule is the signature
`PrimSig.scalar`, which `lamSig` gives every primitive: the checker's step under it is the old
step (`primStep_conservative`, `Proof/Owned/PrimStep.lean`), and the semantic contract a
signature has to meet is `PrimSig.PureSound` (`Proof/Owned/Rhs.lean`), met by `lamSig`
(`lamSig_pureSound`). Design: `plans/ONE-PIPELINE.md`, section 3.2. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

/-- How a primitive uses one argument. -/
inductive ArgUse where
  /-- An immediate by construction once the primitive has returned (it read a `Nat` literal
  below `2^63`, a word held raw, `□`): today's rule for every argument. -/
  | imm
  /-- Read for the duration of the primitive: the caller's tokens stay, and it must still hold
  the value after the consumed arguments are taken. -/
  | read
  /-- One token taken: the value moves into the result, or the primitive releases it. -/
  | consume
  deriving DecidableEq, Repr, Inhabited

def ArgUse.isImm : ArgUse → Bool
  | .imm => true
  | _ => false

/-- What a primitive's result is to the ownership checker. -/
inductive ResUse where
  /-- An immediate: no token. -/
  | imm
  /-- A value the caller owns one token of; `unique`: a cell just made, with one reference. It
  may be an immediate at run time (a small `Nat`): its token is then vacuous, as for any
  field-less constructor today. -/
  | fresh (unique : Bool)
  /-- A field of argument `ofArg`, not yet incremented: usable until the next release, as a
  projection's result is (`Ctx.setBorrow`). -/
  | borrowed (ofArg : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- When a primitive's fresh, statically unique result is also deeply unique (`Ctx.freshDun`):
`always` (an array of no elements), `consumed` (every consumed argument is deeply unique: the
result holds those values, or reuses a consumed array's cell), `immFill` (the second of two
arguments is a deeply unique immediate, and every element is that immediate). -/
inductive FreshDun where
  | never
  | always
  | consumed
  | immFill
  deriving DecidableEq, Repr, Inhabited

/-- **A primitive's ownership signature.** `release`: the primitive may free a cell (it drops an
overwritten element, or the last reference of a consumed array), which ends every epoch borrow.
`shareRead`: the result may share cells reachable from a read argument (it retains the elements
of a read array or list), so a cell of a deeply unique value may gain a reference. `freshDun`:
when a `.fresh true` result is also deeply unique. -/
structure PrimSig where
  args : List ArgUse
  result : ResUse
  release : Bool
  shareRead : Bool := false
  freshDun : FreshDun := .never
  deriving Repr, Inhabited

/-- The signature of every primitive today: literals in, an immediate out. -/
def PrimSig.scalar (arity : Nat) : PrimSig :=
  { args := List.replicate arity .imm, result := .imm, release := false }

/-- A scalar primitive once `Nat` is arbitrary precision (`Own.Plain.evalPrim`): an operand may be
a natural's leaf cell, so it is read; a `Nat`-valued result may be a fresh cell, so it is owned,
and statically unique (a cell just made has one reference; a literal is a valid unique
immediate). `immResult`: the result is never a cell (a `Bool`, or a word, which is a literal), so
it is an immediate. -/
def PrimSig.bigNat (arity : Nat) (immResult : Bool) : PrimSig :=
  { args := List.replicate arity .read
    result := if immResult then .imm else .fresh true
    release := false }

/-- Whether a scalar primitive's result is never a natural's leaf cell: a `Bool` (`natBeq`,
`natBle`, `natBlt`) or a word (a literal below `2^64`). Every other scalar primitive is
`Nat`-valued. -/
def scalarImmResult : Lam.Prim → Bool
  | .natBeq | .natBle | .natBlt => true
  | .word .. => true
  | _ => false

/-- **The signature of a scalar primitive.** In the default mode (`natCells = false`: `Nat` below
`2^63` at run time, words tagged) every primitive has `PrimSig.scalar`: operands are literals and
the result is an immediate. In the big-`Nat` mode (`natCells = true`, `Own.Heap true`) an operand
may be a natural's leaf cell and a `Nat`-valued result may be a fresh one (`Own.Plain.evalPrim`),
so every primitive has `PrimSig.bigNat`: operands read, a `Nat`-valued result owned and
statically unique, a `Bool` or a word an immediate. -/
def lamSig (op : Lam.Prim) (arity : Nat) (natCells : Bool := false) : PrimSig :=
  match natCells with
  | false => PrimSig.scalar arity
  | true => PrimSig.bigNat arity (scalarImmResult op)

/-- **The signatures of the array primitives** (design `Ownership.lean`, `arrSig`). An index, a
count, an offset or a capacity is read (a `Nat`). An array is read by the operations that only
look at it, and consumed by those that build their result from it; a value stored as an element
is consumed (its token moves into the cell). The result of `get` is the element itself, borrowed
from the array as a projection's field is; every array a primitive builds is a fresh cell with
one reference, or the empty array, the immediate `ctor0 (Fir.arrInfo 0)`.

| Operation | Arguments | Result | Release |
| --- | --- | --- | --- |
| `empty` | read | fresh, unique | no |
| `replicate` | read, consume | fresh, unique | yes (`replicate 0 v` drops `v`) |
| `size` | read | immediate | no |
| `get` | read, read | borrowed element of the array | no |
| `set` | consume, read, consume | fresh, unique | yes |
| `push` | consume, consume | fresh, unique | yes |
| `pop` | consume | fresh, unique | yes |
| `append` | consume, read | fresh, unique | yes |
| `extract` | read, read, read | fresh, unique | no |
| `copySlice` | read, read, consume, read, read | fresh, unique | yes |
| `ofList` | read | fresh, unique | no |
| `toList` | read | fresh | no |
| `toLimbs` | read | fresh, unique (of word immediates) | no |
| `ofLimbs` | read | immediate (a `Nat`, while `Nat` is one) | no |

A primitive that consumes may release (its last token of an array or of a stored value goes), so
every consuming signature releases; the design's table gives `replicate` no release, which is
wrong when the count is `0`. The meaning these signatures are checked against is
`Own.Plain.evalArr` (`Semantics.lean`): `set`, `push` and `pop` of an array with one reference
update it in place, every other array result is a copy whose elements are retained. -/
def arrSig : Src.ArrOp → PrimSig
  | .empty => { args := [.read], result := .fresh true, release := false, freshDun := .always }
  | .replicate =>
    { args := [.read, .consume], result := .fresh true, release := true, freshDun := .immFill }
  | .size => { args := [.read], result := .imm, release := false }
  | .get => { args := [.read, .read], result := .borrowed 0, release := false }
  | .set =>
    { args := [.consume, .read, .consume], result := .fresh true, release := true,
      freshDun := .consumed }
  | .push =>
    { args := [.consume, .consume], result := .fresh true, release := true, freshDun := .consumed }
  | .pop => { args := [.consume], result := .fresh true, release := true, freshDun := .consumed }
  | .append =>
    { args := [.consume, .read], result := .fresh true, release := true, shareRead := true }
  | .extract =>
    { args := [.read, .read, .read], result := .fresh true, release := false, shareRead := true }
  | .copySlice =>
    { args := [.read, .read, .consume, .read, .read], result := .fresh true, release := true,
      shareRead := true }
  | .ofList => { args := [.read], result := .fresh true, release := false, shareRead := true }
  | .toList => { args := [.read], result := .fresh false, release := false, shareRead := true }
  | .toLimbs => { args := [.read], result := .fresh true, release := false }
  | .ofLimbs => { args := [.read], result := .imm, release := false }

/-- A signature lists one use per argument of the operation. -/
theorem arrSig_arity (op : Src.ArrOp) : (arrSig op).args.length = op.arity := by
  cases op <;> rfl

/-- An array signature marks no argument an immediate: an array is a heap value, and a `Nat` it
reads stays the caller's. -/
theorem arrSig_no_imm (op : Src.ArrOp) : ArgUse.imm ∉ (arrSig op).args := by
  cases op <;> simp [arrSig]

/-- A signature whose primitive consumes an argument releases. -/
theorem arrSig_consume_release (op : Src.ArrOp) (h : ArgUse.consume ∈ (arrSig op).args) :
    (arrSig op).release = true := by
  cases op <;> simp_all [arrSig]

/-- The signature with its unique-result claim kept only when `ok`: the empty array is the
immediate `ctor0 (Fir.arrInfo 0)`, statically unique only when no constructor-table row gives the
reserved key fields (`Own.Plain.primSig`). -/
def PrimSig.uniqueIf (ok : Bool) (s : PrimSig) : PrimSig :=
  { s with result := match s.result with
                     | .fresh u => .fresh (u && ok)
                     | r => r }

/-- The signature of array primitive `a` in the big-`Nat` mode (`natCells`): `ofLimbs`'s result
is a natural, which may be a fresh leaf cell (`Own.Plain.evalArrN`), so it is owned and statically
unique, as `PrimSig.bigNat`'s `Nat`-valued result is. Arguments and release are `s`'s. -/
def PrimSig.natResultIf (s : PrimSig) (a : Src.ArrOp) (natCells : Bool) : PrimSig :=
  { s with result := match a, natCells with
                     | .ofLimbs, true => .fresh true
                     | _, _ => s.result }

theorem PrimSig.natResultIf_base (s : PrimSig) {a : Src.ArrOp} {natCells : Bool}
    (hbase : natCells = false ∨ a ≠ .ofLimbs) : s.natResultIf a natCells = s := by
  cases natCells <;> cases a <;> first | rfl | exact absurd rfl (hbase.resolve_left (by decide))

end IxCC.Own.Plain
